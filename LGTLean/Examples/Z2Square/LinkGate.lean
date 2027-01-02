/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.LinkGeneration
import LGTLean.Examples.AbelianFlow.CircuitCover

/-!
# Unitary matrices on small sets of links as gates on squares

A unitary matrix `U` on the configurations of the links of the `L × L` torus defines a unitary
operator `linkGate U` on the space of states of the links. If `U` is supported on a set of links
whose starting points have pairwise distance at most `t`, in the `ℓ¹` distance of the torus, and
`2t < s`, then these links lie in a square of side `s`, and `linkGate U` is a gate of side `s` in
the sense of `LGT.Z2.IsGate`. The square may meet the seams of the torus.

## Main definitions

* `LGT.Z2.linkGate`.

## Main results

* `LGT.Z2.linkGate_isGate`.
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

omit [NeZero L] in
private theorem centered {x y : ZMod L} (h : cycleDist x y ≤ t) (hs : 2 * t < s) :
    ∃ i : ℕ, i < s ∧ x = y - (t : ZMod L) + i := by
  unfold cycleDist at h
  let n := (x - y).valMinAbs + (t : ℤ)
  have hn : 0 ≤ n := by unfold n; omega
  refine ⟨n.toNat, by unfold n; omega, ?_⟩
  rw [← Int.cast_natCast n.toNat, Int.toNat_of_nonneg hn]
  unfold n
  rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
  abel

/-- A nonempty set of links of diameter at most `t` lies in a square of side `s` if `2t < s`. -/
theorem inSquare_of_block (hs : 2 * t < s) (b : (linkBlocks L t).Cell) :
    ∃ v, ∀ e ∈ (linkBlocks L t).cell b, InSquare v s e := by
  obtain ⟨o, ho⟩ := b.property.1
  refine ⟨(o.1.1 - t, o.1.2 - t), fun e he ↦ ?_⟩
  have h : cycleDist e.1.1 o.1.1 + cycleDist e.1.2 o.1.2 ≤ t := b.property.2 _ he _ ho
  obtain ⟨i, hi, hx⟩ := centered (Nat.le_of_add_right_le h) hs
  obtain ⟨j, hj, hy⟩ := centered (Nat.le_of_add_left_le h) hs
  exact ⟨i, j, hi, hj, Prod.ext hx hy⟩

/-- The unitary operator on the states of the links with the unitary matrix `U`. -/
def linkGate (U : 𝓜) (hU : U ∈ unitaryGroup _ ℂ) : 𝓗 ≃ₗ[ℂ] 𝓗 :=
  LinearEquiv.ofLinearMap ((coordinateMatrix (linkEquiv L)).symm U)
    ((coordinateMatrix (linkEquiv L)).symm (star U))
    (by change _ * _ = (1 : Module.End ℂ 𝓗)
        rw [← map_mul, hU.2, map_one])
    (by change _ * _ = (1 : Module.End ℂ 𝓗)
        rw [← map_mul, hU.1, map_one])

/-- The matrix of `linkGate U` is `U`. -/
theorem linkGate_matrix {U : 𝓜} (hU : U ∈ unitaryGroup _ ℂ) :
    coordinateMatrix (linkEquiv L) (linkGate U hU).toLinearMap = U :=
  AlgEquiv.apply_symm_apply _ U

/-- An operator with the matrix `U` acts on the wave functions by `U`. -/
theorem linkFun_matrix {V : 𝓗 ≃ₗ[ℂ] 𝓗} {U : 𝓜}
    (h : coordinateMatrix (linkEquiv L) V.toLinearMap = U) (x : 𝓗) :
    linkFun (V x) = U *ᵥ linkFun x := by
  rw [← linkEquiv_apply, ← linkEquiv_apply x, ← h, coordinateMatrix_mulVec]
  rfl

/-- If `2t < s` and the unitary matrix `U` is supported on a set of links of diameter at most `t`,
then `linkGate U` is a gate on a square of side `s`. -/
theorem linkGate_isGate (hs : 2 * t < s) {U : 𝓜} (hU : U ∈ unitaryGroup _ ℂ)
    (hb : ∃ b, U ∈ supportedOperators (fun _ : ℰ ↦ ℤˣ) ((linkBlocks L t).cell b)) :
    IsGate s (linkGate U hU) := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨v, hv⟩ := inSquare_of_block hs b
  refine ⟨fun φ φ' ↦ ?_, v,
    linkAlgebra_of_supported (S := {e | InSquare v s e}) hv hb,
    linkAlgebra_of_supported (S := {e | InSquare v s e}) hv (star_mem hb)⟩
  have h1 := linkFun_matrix (linkGate_matrix hU)
  rw [stateInner_eq_dot, stateInner_eq_dot, h1, h1, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, ← star_eq_conjTranspose, hU.1, one_mulVec]

end LGT.Z2

end
