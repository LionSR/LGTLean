/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballVelocitiesThree

/-!
# Complete ordering on the momentum diagonal

Opposite parities are separated on the first-order scale, uniformly
in the common momentum. The even and odd splittings are second order
with opposite endpoint zeros. Consequently only symmetry-forced
coincidences are possible for the active levels on the diagonal.
-/

open Matrix ManyBody ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β g δ η : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
  {E : (Fin D → ℝ) → ℝ} {F : PairMode → ℝ → ℝ}

/-- The three even symmetry types. -/
def evenLabel : PairMode → Prop
  | .evenUniform | .evenStandard | .evenResidual => True
  | .oddStandard | .oddResidual => False

namespace IsDiagonalThree

variable {m : ℝ} (h : IsDiagonalThree a β m δ η M F)

include h

theorem uniform_rest : F .evenUniform 0 = m := by
  have he := (h.compare .evenUniform (by simp [PairMode.multiplicity]) 0).2
  rw [diagonalModelThree_rest h.dim] at he
  simpa [sub_eq_zero] using he

private theorem scale_le : 612 * (D * weightThree a β) ≤ 11 * |β| := by
  have hβ := h.weak.2.2
  have ha := h.weak.1
  have h1 : scaleThree a β * D ≤ |β| := by
    rw [scaleThree, div_mul_eq_mul_div, div_le_iff₀ ha, ← sq_abs, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hβ (abs_nonneg _)
  rw [weightThree]
  linarith

theorem even_upper {j : PairMode} (hj : 0 < PairMode.multiplicity D j) (he : evenLabel j)
    (x : ℝ) : F j x - m ≤ |β| / 6 := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast h.dim
  have hw := h.weight_pos
  have hb : evenHopping a β = -weightThree a β := by rw [evenHopping, weightThree, neg_mul]
  have hc : 0 ≤ 2 + 2 * Real.cos x := by linarith [Real.neg_one_le_cos x]
  have h1 : energy D (diagonalModelThree D a β x) j ≤ evenCenter D a β := by
    cases j <;> simp only [evenLabel] at he
    · simp only [energy, diagonalModelThree, hb]
      linarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ (D : ℝ) by linarith))
        (mul_nonneg hw.le hc)]
    · simp only [energy, diagonalModelThree, hb]
      linarith [mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg hw.le hc)]
    · exact le_refl _
  have h2 : energy D (diagonalModelThree D a β x) j - evenThreshold D a β ≤
      8 * D * weightThree a β := by
    have hd' : 1 ≤ D := by have := h.dim; omega
    rw [evenThreshold_eq hd', Nat.cast_sub hd', Nat.cast_one, hb]
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (add_nonneg zero_le_one h.nonneg)
  have h4 := mul_le_mul_of_nonneg_right h.small (show 0 ≤ 8 * D * weightThree a β by positivity)
  linarith [(abs_le.mp (h.compare j hj x).2).2, h.scale_le, abs_nonneg β]

theorem odd_lower {j : PairMode} (hj : 0 < PairMode.multiplicity D j) (ho : ¬evenLabel j)
    (x : ℝ) : 31 / 32 * |β| ≤ F j x - m := by
  have h1 : oddCenter D a β ≤ energy D (diagonalModelThree D a β x) j := by
    cases j <;> simp only [evenLabel] at ho
    · contradiction
    · contradiction
    · contradiction
    · simp only [energy, diagonalModelThree, oddHopping, scaleThree]
      have ha := h.weak.1
      have hc : 0 ≤ 2 - 2 * Real.cos x := by linarith [Real.cos_le_one x]
      exact le_add_of_nonneg_right (by positivity)
    · exact le_refl _
  have h2 := (even_odd_separation h.dim h.weak.1 h.weak.2.1.le h.weak.2.2).2
  have h3 := mul_le_mul_of_nonneg_left ((le_sub_iff_add_le.mp h2).trans h1)
    (show 0 ≤ 1 - η by linarith [h.small])
  linarith [(abs_le.mp (h.compare j hj x).2).1,
    mul_le_mul_of_nonneg_right h.small (abs_nonneg β)]

/-- Uniform separation of the two parity clusters. -/
theorem parity_gap {i j : PairMode} (hi : 0 < PairMode.multiplicity D i)
    (hj : 0 < PairMode.multiplicity D j) (hi' : evenLabel i) (hj' : ¬evenLabel j) (x y : ℝ) :
    4 / 5 * |β| ≤ F j y - F i x := by
  linarith [h.even_upper hi hi' x, h.odd_lower hj hj' y, abs_nonneg β]

theorem odd_gap (hj : 0 < PairMode.multiplicity D .oddResidual) (t : ℝ) :
    D / 5 * weightThree a β * (1 - Real.cos t) ≤ F .oddStandard t - F .oddResidual t := by
  have hw := h.weight_pos
  have hh : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one _)
  have hp : 0 ≤ D * weightThree a β * (1 - Real.cos t) := by positivity
  linarith [(abs_le.mp (h.odd_splitting hj t)).1, mul_le_mul_of_nonneg_right h.small hp]

theorem even_gap {i j : PairMode} (hi : 0 < PairMode.multiplicity D i)
    (hj : 0 < PairMode.multiplicity D j) (he : F i Real.pi = F j Real.pi)
    (t : ℝ) :
    (diagonalSlope D i - diagonalSlope D j - D / 4) * weightThree a β * (1 + Real.cos t) ≤
      F j t - F i t := by
  have hw := h.weight_pos
  have hh : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have hp : 0 ≤ D * weightThree a β * (1 + Real.cos t) := by positivity
  linarith [(abs_le.mp (h.even_splitting hi hj he t)).1, mul_le_mul_of_nonneg_right h.small hp]

theorem residual_gap (hi : 0 < PairMode.multiplicity D .evenStandard)
    (hj : 0 < PairMode.multiplicity D .evenResidual) (t : ℝ) :
    D / 2 * weightThree a β * (1 + Real.cos t) ≤ F .evenResidual t - F .evenStandard t := by
  have hd' : 4 ≤ D := by
    have hd := h.dim
    by_contra! hlt
    interval_cases D <;> norm_num [PairMode.multiplicity, Nat.choose] at hj
  have hd : 4 ≤ (D : ℝ) := by exact_mod_cast hd'
  have hh : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (D : ℝ) / 2 ≤ diagonalSlope D .evenStandard - diagonalSlope D .evenResidual - D / 4 by
      rw [diagonalSlope, diagonalSlope]; linarith) h.weight_pos.le) hh)
    (h.even_gap hi hj h.even_corner.2 t)

end IsDiagonalThree

end LGT.YangMills

end
