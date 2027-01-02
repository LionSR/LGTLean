/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.CircuitConversion
import LGTLean.Examples.Z2Square.GateProduct

/-!
# Bounds for the number of gates and the depth needed to prepare low states

Consider the toric code in two fields on the `L × L` torus and four low states whose span
satisfies the estimates `LGT.AbelianFields.HasDressedCode`, on local indistinguishability and on
the preparation by circuits, with the gap `g` and the bound `M` for the couplings. Circuits
consist of layers of commuting gates on squares of side `s` and act on product states of the
links. Two statements are proved for a unit vector `χ` of the span.

* Lower bound: a circuit with `n` gates, of any depth, with `8 n (1 + r + 2s)² ≤ L²`, where `r` is
  a constant depending on `g` and `M`, has squared overlap with `χ` at most
  `gateLoss 2 (g/4) M r L`, which tends to zero almost exponentially in `L`.
* Upper bound: if `s ≤ L` is larger than a threshold of order at most `log L · log log L`, which
  depends on `ε`, there is one circuit with depth `D ≤ 68 L/s` and number of gates
  `N ≤ 848 (L/s)²` whose output differs from `χ` by at most `ε` in norm.

## Main results

* `LGT.Z2.UsesGates.fidelity`: the lower bound.
* `LGT.Z2.prepare_band`: the circuit.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields ManyBody.SpectralFlow.Regional

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ} {t d n s : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)
local notation "𝓜" => Matrix (TorusLink L L → ℤˣ) (TorusLink L L → ℤˣ) ℂ

variable {ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
  {χ Ω : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
  {ε F : ℝ}

/-- Let the span of four low states satisfy `HasDressedCode`. If a circuit with at most `n` gates
on squares of side `s` satisfies `8 n (1 + r + 2s)² ≤ L²` for some `r ≥ testRadius (g/4) M`, then
its output on any product state has squared overlap at most `gateLoss 2 (g/4) M r L` with every
unit vector of the span. The depth is not restricted. -/
theorem UsesGates.fidelity
    (H : HasDressedCode (linkCode ψ) (2 * κ) (2 * b) (2 * J) (2 * h) g M)
    {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hu : UsesGates s d n U) (hs : 0 < s) (hΩ : IsProductState Ω)
    (hχ : χ ∈ Submodule.span ℂ (Set.range ψ)) (hn : ∑ u, ‖linkFun χ u‖ ^ 2 = 1)
    {r : ℕ} (hr : testRadius (g / 4) M ≤ r) (hk : n * (8 * (1 + (r + 2 * s)) ^ 2) ≤ L ^ 2) :
    ‖stateInner L (U Ω) χ‖ ^ 2 ≤ gateLoss 2 (g / 4) M r L := by
  let : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  have hw := output_norm hu.isCircuit.spreads hΩ
  obtain ⟨p, -, hp⟩ := hΩ
  obtain ⟨c, hc, he⟩ := hu.gate_product hs
  have hv : linkFun (U Ω) = c.op *ᵥ fun y ↦ ∏ e, p e (y e) := by
    rw [he, ← funext hp]
    exact linkFun_matrix rfl _
  rw [stateInner_eq_inner]
  exact H.gate_fidelity hr (fun _ ↦ Nat.zero_lt_one) (blocks_diameter _ (2 * s)) c
    ((Nat.mul_le_mul_right _ hc).trans hk) p hv hw (mem_linkCode hχ) (link_norm hn)

/-- For every unit vector `χ` in the span of four low states with `HasDressedCode`, every `ε > 0`
and every `s ≤ L` greater than `88 dressingRadius (g/4) M ε L` there are a product state `Ω` and a
circuit `U` with gates on squares of side `s`, of depth `D` with `D s ≤ 68 L` and with `N` gates,
`N s² ≤ 848 L²`, such that `‖χ - U Ω‖ ≤ ε`. -/
theorem prepare_band
    (H : HasDressedCode (linkCode ψ) (2 * κ) (2 * b) (2 * J) (2 * h) g M)
    (hχ : χ ∈ Submodule.span ℂ (Set.range ψ)) (hn : ∑ u, ‖linkFun χ u‖ ^ 2 = 1)
    (hε : 0 < ε) (hs : 88 * dressingRadius (g / 4) M ε L < s) (hL : s ≤ L) :
    ∃ (D N : ℕ) (U : 𝓗 ≃ₗ[ℂ] 𝓗) (Ω : 𝓗), IsCircuit s D U ∧ UsesGates s D N U ∧
      IsProductState Ω ∧ D * s ≤ 68 * L ∧ N * s ^ 2 ≤ 848 * L ^ 2 ∧
        ‖(WithLp.toLp 2 (linkFun χ) : 𝓚) - WithLp.toLp 2 (linkFun (U Ω))‖ ≤ ε := by
  let r := (s - 1) / 88
  have hr : dressingRadius (g / 4) M ε L ≤ r := by unfold r; omega
  have hi : 1 ≤ r := (dressingRadius_pos ..).trans hr
  have ht : 88 * r < s := by unfold r; omega
  have ht' : s ≤ 4 * (44 * r) := by unfold r at *; omega
  obtain ⟨d, n, hp, hd, hg⟩ := H.preparation_cost (mem_linkCode hχ) hε hr
  rw [min_eq_right (show 44 * r ≤ L by omega)] at hp hd hg
  obtain ⟨D, U, Ω, hd', hu, hΩ, he⟩ := prepare_squares (link_norm hn) hp (s := s) (by omega)
  refine ⟨D, n, U, Ω, hu.isCircuit, hu, hΩ, ?_, ?_, he⟩
  · linarith only [hd, Nat.mul_le_mul hd' ht']
  · linarith only [hg, Nat.mul_le_mul_left n (Nat.pow_le_pow_left ht' 2)]

end LGT.Z2

end
