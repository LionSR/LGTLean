/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ProductInput
import LGTLean.Examples.Z2Square.LinearDepth
import LGTLean.Examples.AbelianFlow.MatchingBounds

/-!
# From circuits of matrices to circuits with commuting layers on squares

In the general theory of circuits on the links of the `L × L` torus
(`QuantumCircuit.UnitaryCircuit`), gates act on sets of links of diameter at most `t`, and
operators on single links and phases are free of cost. We convert such a circuit, applied to a
product vector, into a circuit with layers of commuting gates on squares of side `s > 2t`
(`LGT.Z2.UsesGates`), applied to a product state: the depth and the number of gates do not
increase, and the output is the same. The free operators on single links are absorbed in the
product state.

It follows that a state that can be prepared to accuracy `ε` with depth `d` and `n` gates in the
general theory can be prepared so by a circuit of the second kind.

## Main results

* `LGT.Z2.circuit_to_squares`, `LGT.Z2.prepare_squares`.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ} {t d n s : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)
local notation "𝓜" => Matrix (TorusLink L L → ℤˣ) (TorusLink L L → ℤˣ) ℂ

/-- Let `2t < s`. A vector of norm one that is the output of a unitary circuit with gates on sets
of diameter at most `t`, applied to a product vector, equals `U Ω` for a product state `Ω` and a
circuit `U` with commuting gates on squares of side `s`, whose depth and number of gates are at
most those of the given circuit. -/
theorem circuit_to_squares (hs : 2 * t < s)
    (c : QuantumCircuit.UnitaryCircuit (linkBlocks L t) (fun _ ↦ ℤˣ)) (p : ℰ → ℤˣ → ℂ)
    {y : 𝓚} (hy : y.ofLp = c.op *ᵥ fun x ↦ ∏ e, p e (x e)) (hn : ‖y‖ = 1) :
    ∃ (D : ℕ) (U : 𝓗 ≃ₗ[ℂ] 𝓗) (Ω : 𝓗), D ≤ c.depth ∧ UsesGates s D c.gateCount U ∧
      IsProductState Ω ∧ linkFun (U Ω) = y.ofLp := by
  obtain ⟨ls, u, hl, hd, hg, -, he⟩ := c.commuting_layers (fun _ ↦ Nat.zero_lt_one)
  obtain ⟨U, ⟨rs, hr, hr', hu, rfl⟩, hU⟩ := lift_layers hs ls hl
  let V := (rs.map List.prod).prod
  have hc : UsesGates s ls.length c.gateCount V := ⟨rs, hr, hr'.trans hg, hu, rfl⟩
  obtain ⟨Ω, hΩ⟩ := (linkEquiv L).surjective
    (c.phase • (piKronecker u *ᵥ fun x ↦ ∏ e, p e (x e)))
  have hw : linkFun (V Ω) = y.ofLp := by
    rw [linkFun_matrix (show coordinateMatrix (linkEquiv L) V.toLinearMap =
      (ls.map List.prod).prod from hU), ← linkEquiv_apply Ω, hΩ, hy, he, smul_mulVec,
      ← mulVec_mulVec, mulVec_smul]
  refine ⟨_, V, Ω, hd, hc, product_of_onsite p hΩ ?_, hw⟩
  have hz := hc.isCircuit.spreads.1 Ω Ω
  rw [stateInner_eq_inner, stateInner_eq_inner, hw, WithLp.toLp_ofLp,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn] at hz
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by exact_mod_cast hz.symm)

/-- Let `2t < s`, and let the unit vector `x` be prepared to accuracy `ε` with depth `d` and `n`
gates on sets of diameter at most `t` (`PreparedWithin`). Then there are a product state `Ω` and a
circuit `U` of depth at most `d` with at most `n` commuting gates on squares of side `s` such that
`‖x - U Ω‖ ≤ ε`. -/
theorem prepare_squares {x : 𝓚} {ε : ℝ} (hx : ‖x‖ = 1)
    (hp : PreparedWithin x t d n ε) (hs : 2 * t < s) :
    ∃ (D : ℕ) (U : 𝓗 ≃ₗ[ℂ] 𝓗) (Ω : 𝓗), D ≤ d ∧ UsesGates s D n U ∧
      IsProductState Ω ∧ ‖x - WithLp.toLp 2 (linkFun (U Ω))‖ ≤ ε := by
  obtain ⟨y, hy, he, c, hd, hg, p, hp⟩ := hp.state
  obtain ⟨D, U, Ω, hd', ⟨rs, hr, hr', hu⟩, hΩ, hU⟩ :=
    circuit_to_squares hs c p hp (hy.trans hx)
  refine ⟨D, U, Ω, hd'.trans hd, ⟨rs, hr, hr'.trans hg, hu⟩, hΩ, ?_⟩
  rw [hU, WithLp.toLp_ofLp]
  simpa only [hx, mul_one] using he

end LGT.Z2

end
