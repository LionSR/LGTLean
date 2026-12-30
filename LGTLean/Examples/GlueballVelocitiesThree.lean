/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballDiagonalThree
import LGTLean.Net.CosineSlope

/-!
# Group velocities and within-parity splitting

On the momentum diagonal the model energies are affine in `1 - cos t`.
The secant estimate fixes the sign of every nonzero model slope.
Using the exact degeneracies, it also controls each within-parity
splitting *relative to the size of that splitting*.
-/

open Matrix ManyBody ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β g δ η : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
  {E : (Fin D → ℝ) → ℝ} {F : PairMode → ℝ → ℝ}

namespace IsDiagonalThree

variable {m : ℝ} (h : IsDiagonalThree a β m δ η M F)

include h

theorem slope {j : PairMode} (hj : 0 < PairMode.multiplicity D j) :
    HasCosineSlope (F j) (diagonalSlope D j * weightThree a β)
      (4 * η * D * weightThree a β) := by
  intro x y
  exact (h.difference j hj x y).trans_eq (by ring)

/-- **Group velocities** with error vanishing at both endpoints. -/
theorem velocity {j : PairMode} (hj : 0 < PairMode.multiplicity D j) (t : ℝ) :
    |deriv (F j) t - diagonalSlope D j * weightThree a β * Real.sin t| ≤
      4 * η * D * weightThree a β * |Real.sin t| :=
  (h.slope hj).deriv_bound (h.analytic _ _).differentiableAt

theorem weight_pos : 0 < weightThree a β := weightThree_pos h.weak.1 h.weak.2.1.ne

private theorem scaled_error : 4 * η * D ≤ (D : ℝ) / 8 := by
  linarith [mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg (α := ℝ) D)]

theorem nonflat {j : PairMode} (hj : 0 < PairMode.multiplicity D j)
    (h₁ : j ≠ .evenResidual) (h₂ : j ≠ .oddResidual) : 4 * η * D < diagonalSlope D j := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast h.dim
  have he := h.scaled_error
  cases j with
  | evenStandard =>
    have hd' : 3 ≤ D := by
      by_contra! hlt
      have heq : D = 2 := by have := h.dim; omega
      rw [heq] at hj
      exact (by decide : ¬0 < PairMode.multiplicity 2 .evenStandard) hj
    have hd'' : 3 ≤ (D : ℝ) := by exact_mod_cast hd'
    rw [diagonalSlope]
    linarith
  | evenResidual => exact (h₁ rfl).elim
  | oddResidual => exact (h₂ rfl).elim
  | _ => rw [diagonalSlope]; linarith

/-- The three moving labels increase strictly from rest to the corner. -/
theorem increasing {j : PairMode} (hj : 0 < PairMode.multiplicity D j)
    (h₁ : j ≠ .evenResidual) (h₂ : j ≠ .oddResidual) :
    StrictMonoOn (F j) (Set.Icc 0 Real.pi) :=
  (h.slope hj).strictMonoOn (mul_lt_mul_of_pos_right (h.nonflat hj h₁ h₂) h.weight_pos)

/-- All active labels are even, including the stationary model labels. -/
theorem even {j : PairMode} (hj : 0 < PairMode.multiplicity D j) (t : ℝ) :
    F j (-t) = F j t := (h.slope hj).eq (Real.cos_neg t)

/-- The exact odd splitting has a factor of `1 - cos t`. -/
theorem odd_splitting (h₁ : 0 < PairMode.multiplicity D .oddResidual) (t : ℝ) :
    |F .oddStandard t - F .oddResidual t -
      5 / 11 * D * weightThree a β * (1 - Real.cos t)| ≤
    8 * η * D * weightThree a β * (1 - Real.cos t) := by
  have h₂ : 0 < PairMode.multiplicity D .oddStandard := by
    rw [PairMode.multiplicity]
    have := h.dim
    omega
  have h₃ := (h.slope h₂).sub (h.slope h₁) t 0
  dsimp only at h₃
  rw [h.odd_rest, sub_self, sub_zero, Real.cos_zero, abs_sub_comm (Real.cos t),
    abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))] at h₃
  simp only [diagonalSlope, zero_mul, sub_zero] at h₃
  exact h₃.trans_eq (by ring)

/-- Any two even labels have an exact factor of `1 + cos t` in
their splitting. The error has the same factor. -/
theorem even_splitting {i j : PairMode}
    (hi : 0 < PairMode.multiplicity D i) (hj : 0 < PairMode.multiplicity D j)
    (he : F i Real.pi = F j Real.pi) (t : ℝ) :
    |F j t - F i t - (diagonalSlope D i - diagonalSlope D j) * weightThree a β *
      (1 + Real.cos t)| ≤ 8 * η * D * weightThree a β * (1 + Real.cos t) := by
  have h₁ := (h.slope hi).sub (h.slope hj) Real.pi t
  have h₂ : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  dsimp only at h₁
  rw [he, sub_self, Real.cos_pi, abs_sub_comm (-1 : ℝ), sub_neg_eq_add, add_comm (Real.cos t),
    abs_of_nonneg h₂] at h₁
  refine le_trans (le_of_eq (congrArg abs ?_)) (h₁.trans_eq (by ring))
  ring

end IsDiagonalThree

end LGT.YangMills

end
