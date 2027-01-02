/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.UniformEven

/-!
# A single numerical constant for all positive transverse fields

The multiplier in the even-gap bound can be taken linear in b, with
no further dependence on either coupling. This follows by scaling
the matrix. We include the elementary check that the choice of
eigenbasis in the definition of the gap does not affect the argument.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open FieldResponse

variable {L : ℕ} [NeZero L] {a b d u : ℝ}

private theorem form_rescale (a b u : ℝ)
    (f : ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ) :
    form (periodicMatrix L (u * a) (u * b)) f = u * form (periodicMatrix L a b) f := by
  rw [periodicMatrix, ← smul_twistedMatrix, form, form, smul_mulVec, mul_sum]
  exact sum_congr rfl fun x _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem even_rescale (h : HasEvenGap L a b d) (hb : 0 < b) (hu : 0 < u) :
    HasEvenGap L (u * a) (u * b) (u * d) := by
  intro j hj f hf ho
  let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
  let N := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) (u * a) (u * b)
  obtain ⟨i, hi⟩ := Finite.exists_max M.eigenvalues
  have h₁ := M.energy_eigenfunction i
  have h₂ := N.energy_eigenfunction j
  change form (periodicMatrix L a b) (M.eigenfunction i) = _ at h₁
  change form (periodicMatrix L (u * a) (u * b)) (N.eigenfunction j) = _ at h₂
  have h₃ := form_le_top (l := L) (a := a) (b := b)
    ⟨⟨i, rfl⟩, fun _ ⟨k, hk⟩ ↦ hk ▸ hi k⟩ (N.eigenfunction j)
  have h₄ := form_le_top (l := L) (a := u * a) (b := u * b)
    ⟨⟨j, rfl⟩, fun _ ⟨k, hk⟩ ↦ hk ▸ hj k⟩ (M.eigenfunction i)
  rw [form_rescale, sum_eigenfunction_sq, mul_one] at h₂
  rw [sum_eigenfunction_sq, mul_one] at h₃
  have hmax : N.eigenvalues j ≤ u * M.eigenvalues i := h₂.symm.trans_le
    (mul_le_mul_of_nonneg_left h₃ hu.le)
  have hlow : u * M.eigenvalues i ≤ N.eigenvalues j := by
    rw [form_rescale, h₁, sum_eigenfunction_sq, mul_one, mul_one] at h₄
    exact h₄
  have hv : N.eigenvalues j * ∑ x, M.eigenfunction i x ^ 2 ≤
      form (periodicMatrix L (u * a) (u * b)) (M.eigenfunction i) := by
    rw [form_rescale, h₁, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmax (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hx := N.eq_of_le_energy (twistedMatrix_top _ _ (mul_pos hu hb) hj).1 hv
  have hf' : M.realCoefficient f i = 0 := by
    change ∑ x, M.eigenfunction i x * f x = 0
    simp only [hx, mul_assoc, ← mul_sum]
    exact mul_eq_zero_of_right _ ho
  rw [form_rescale, le_antisymm hmax hlow, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hi f hf hf') hu.le

/-- One positive constant works for every nonnegative electric
coupling, every positive transverse field and every positive width. -/
theorem uniform_even : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
    ∀ a b : ℝ, 0 ≤ a → 0 < b → HasEvenGap L a b (c * b / (L : ℝ) ^ 38) := by
  obtain ⟨c, hc, h⟩ := uniform_even_beta (by norm_num : -(1 / 2:ℝ) < 0)
  norm_num at h
  refine ⟨c, hc, fun L _ a b ha hb ↦ ?_⟩
  have hg := even_rescale (h L (a / b) (by positivity)) one_pos hb
  rwa [mul_one, mul_div_cancel₀ _ hb.ne', ← mul_div_assoc, mul_comm b c] at hg

end LGT.Ising.Boundary
