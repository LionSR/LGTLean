/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.BandKernel
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# One normalized kernel vector from a small linear system

Augment the residual by a single row, the value of a linear
functional on the extended seeds. If that functional distinguishes
kernel vectors, the normal matrix is invertible at *every* shift
where the hypothesis holds, including eigenvalues. Only the
`w × w` system is inverted.

This can move to QICLean with the band solver once its interface settles.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.Band

variable {K : Type*} [Field K] {n m w : ℕ} (h : n = m + w)
  (M : Matrix (Fin n) (Fin n) K) (d : Fin n → Fin n → K)
  (f : (Fin n → K) →ₗ[K] K)

/-- The last row fixes the normalization, not an extra boundary condition. -/
def augmented : Matrix (Fin w ⊕ Unit) (Fin w) K := LinearMap.toMatrix' {
  toFun := fun z ↦ Sum.elim (shoot h M d *ᵥ z) (fun _ ↦ f (extendLin h M d z))
  map_add' := by
    intro x y
    ext i
    cases i <;> simp [mulVec_add]
  map_smul' := by
    intro c x
    ext i
    cases i <;> simp [mulVec_smul]
}

theorem augmented_apply (z : Fin w → K) :
    augmented h M d f *ᵥ z = Sum.elim (shoot h M d *ᵥ z) (fun _ ↦ f (extend h M d z)) := by
  rw [augmented, LinearMap.toMatrix'_mulVec]
  rfl

/-- Target of the augmented equations. -/
def target (K : Type*) [Field K] (w : ℕ) : Fin w ⊕ Unit → K :=
  Sum.elim (0 : Fin w → K) fun _ ↦ 1

variable [StarRing K]

/-- Unconditional formula, used at parameters with a nonzero kernel. -/
def normalized : Fin n → K :=
  let A := augmented h M d f
  extend h M d ((Aᴴ * A)⁻¹ *ᵥ Aᴴ *ᵥ target K w)

variable {M d f} [PartialOrder K] [StarOrderedRing K] [IsProperStar K]

namespace IsBand

variable (hM : IsBand w M d) (hf : ∀ v, M *ᵥ v = 0 → f v = 0 → v = 0)
include hM hf

theorem normal_unit :
    IsUnit ((augmented h M d f)ᴴ * augmented h M d f).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  have ht : augmented h M d f *ᵥ (x - y) = 0 := by
    rw [← Matrix.conjTranspose_mul_self_mulVec_eq_zero, mulVec_sub, he, sub_self]
  rw [augmented_apply] at ht
  have hx := hf (extend h M d (x - y)) ((hM.extend_zero_iff h _).mpr
    (funext fun i ↦ congrFun ht (.inl i))) (congrFun ht (.inr ()))
  apply sub_eq_zero.mp
  rw [← seed_extend h M d (x - y), hx]
  rfl

/-- Every solution is recovered from the same vector by multiplying
by the observed scalar. -/
theorem normalize {v : Fin n → K} (hv : M *ᵥ v = 0) :
    f v • normalized h M d f = v := by
  let A := augmented h M d f
  have he : A *ᵥ seed h v = f v • target K w := by
    have ht := (hM.extend_zero_iff h (seed h v)).mp (by rwa [hM.recover h hv])
    rw [augmented_apply, ht, hM.recover h hv]
    ext i
    cases i <;> simp [target]
  have hu := hM.normal_unit h hf
  change f v • extendLin h M d ((Aᴴ * A)⁻¹ *ᵥ Aᴴ *ᵥ target K w) = v
  rw [← map_smul, ← mulVec_smul, ← mulVec_smul, ← he, mulVec_mulVec _ Aᴴ A,
    mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
  exact hM.recover h hv

theorem normalized_spec (hk : ∃ v, v ≠ 0 ∧ M *ᵥ v = 0) :
    M *ᵥ normalized h M d f = 0 ∧ f (normalized h M d f) = 1 := by
  obtain ⟨v, hn, hv⟩ := hk
  have hn' : f v ≠ 0 := fun hl ↦ hn (hf v hv hl)
  have he := hM.normalize h hf hv
  constructor
  · apply (smul_right_injective _ hn')
    dsimp only
    rw [← mulVec_smul, he, hv, smul_zero]
  · apply mul_left_cancel₀ hn'
    rw [mul_one, ← smul_eq_mul, ← map_smul, he]

end IsBand

end ManyBody.Band

end
