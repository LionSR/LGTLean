/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballVelocitiesThree

/-!
# The order of the five branches of the `SU(3)` band on the momentum diagonal

For pure `SU(3)` gauge theory on `ℤ^D` with Hamiltonian `a ∑_e E_e² + β ∑_p (tr U_p + h.c.)`,
`β < 0` and `|β| D ≤ a`, let `M(k)` be the matrix of the first band of energies at momentum `k`,
whose indices are the coordinate planes with an orientation. At the diagonal momenta
`k = (t, …, t)` the lattice symmetries split its characteristic polynomial into five factors,
`∏_j (X - F_j(t))^{d_j}`. The labels `j : PairMode` are `evenUniform`, `evenStandard`,
`evenResidual`, `oddStandard` and `oddResidual`, where even and odd refer to charge conjugation,
and `d_j = PairMode.multiplicity D j`. The structure `IsDiagonalThree a β m δ η M F` (in
`LGTLean/Examples/GlueballDiagonalThree.lean`) compares the `F_j` with the second-order model,
with relative error `η ≤ 1/32`. Write `w = (11 / 612) β² / a` (`weightThree`). The number `m` is
the energy at rest.

For the labels with `d_j > 0`, and all `s`, `t`:

* every odd branch is above every even one, `F_odd(t) - F_even(s) ≥ (4 / 5) |β|`;
* `F_oddStandard(t) - F_oddResidual(t) ≥ (D / 5) w (1 - cos t)`, with equality at `t = 0`;
* `F_evenResidual(t) - F_evenStandard(t) ≥ (D / 2) w (1 + cos t)`, with equality at `t = π`.

So two branches with the same parity, standard and residual, coincide only at `t = 0` or `t = π`.
The remaining pairs are compared by `even_gap`, for any two branches that agree at `t = π`.

## Main results

* `LGT.YangMills.IsDiagonalThree.parity_gap`, `LGT.YangMills.IsDiagonalThree.odd_gap`,
  `LGT.YangMills.IsDiagonalThree.even_gap`, `LGT.YangMills.IsDiagonalThree.residual_gap`.
-/

open Matrix ManyBody ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β g δ η : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}
  {E : (Fin D → ℝ) → ℝ} {F : PairMode → ℝ → ℝ}

/-- The label is one of the three labels that are even under charge conjugation. -/
def evenLabel : PairMode → Prop
  | .evenUniform | .evenStandard | .evenResidual => True
  | .oddStandard | .oddResidual => False

namespace IsDiagonalThree

variable {m : ℝ} (h : IsDiagonalThree a β m δ η M F)

include h

/-- The energy at rest `m` is the value of the branch `evenUniform` at `t = 0`. -/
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

/-- Every even branch of positive multiplicity satisfies `F_j(x) ≤ m + |β| / 6`. -/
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

/-- Every odd branch of positive multiplicity satisfies `F_j(x) ≥ m + (31 / 32) |β|`. -/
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

/-- Every odd branch is above every even branch by at least `(4 / 5) |β|`, even at different
momenta. -/
theorem parity_gap {i j : PairMode} (hi : 0 < PairMode.multiplicity D i)
    (hj : 0 < PairMode.multiplicity D j) (hi' : evenLabel i) (hj' : ¬evenLabel j) (x y : ℝ) :
    4 / 5 * |β| ≤ F j y - F i x := by
  linarith [h.even_upper hi hi' x, h.odd_lower hj hj' y, abs_nonneg β]

/-- `F_oddStandard(t) - F_oddResidual(t) ≥ (D / 5) w (1 - cos t)`, if `oddResidual` has positive
multiplicity. -/
theorem odd_gap (hj : 0 < PairMode.multiplicity D .oddResidual) (t : ℝ) :
    D / 5 * weightThree a β * (1 - Real.cos t) ≤ F .oddStandard t - F .oddResidual t := by
  have hw := h.weight_pos
  have hh : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one _)
  have hp : 0 ≤ D * weightThree a β * (1 - Real.cos t) := by positivity
  linarith [(abs_le.mp (h.odd_splitting hj t)).1, mul_le_mul_of_nonneg_right h.small hp]

/-- For two branches `i`, `j` of positive multiplicity which agree at `t = π`,
`F_j(t) - F_i(t) ≥ (s_i - s_j - D / 4) w (1 + cos t)`, with the slopes `s = diagonalSlope D`. -/
theorem even_gap {i j : PairMode} (hi : 0 < PairMode.multiplicity D i)
    (hj : 0 < PairMode.multiplicity D j) (he : F i Real.pi = F j Real.pi)
    (t : ℝ) :
    (diagonalSlope D i - diagonalSlope D j - D / 4) * weightThree a β * (1 + Real.cos t) ≤
      F j t - F i t := by
  have hw := h.weight_pos
  have hh : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have hp : 0 ≤ D * weightThree a β * (1 + Real.cos t) := by positivity
  linarith [(abs_le.mp (h.even_splitting hi hj he t)).1, mul_le_mul_of_nonneg_right h.small hp]

/-- `F_evenResidual(t) - F_evenStandard(t) ≥ (D / 2) w (1 + cos t)`, if both have positive
multiplicity. -/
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
