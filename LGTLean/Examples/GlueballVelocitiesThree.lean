/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballDiagonalThree
import LGTLean.Net.CosineSlope

/-!
# Group velocities and splittings of the `SU(3)` band on the momentum diagonal

For pure `SU(3)` gauge theory on `ℤ^D` with Hamiltonian `a ∑_e E_e² + β ∑_p (tr U_p + h.c.)`,
`β < 0` and `|β| D ≤ a`, let `M(k)` be the matrix of the first band of energies at momentum `k`,
whose indices are the coordinate planes with an orientation. At the diagonal momenta
`k = (t, …, t)` the lattice symmetries split its characteristic polynomial into five factors,
`∏_j (X - F_j(t))^{d_j}`. The labels `j : PairMode` are `evenUniform`, `evenStandard`,
`evenResidual`, `oddStandard` and `oddResidual`, where even and odd refer to charge conjugation,
and `d_j = PairMode.multiplicity D j`. The structure `IsDiagonalThree a β m δ η M F` (in
`LGTLean/Examples/GlueballDiagonalThree.lean`) compares the `F_j` with the second-order model,
with relative error `η ≤ 1/32`. Write `w = (11 / 612) β² / a` (`weightThree`).

In the second-order model each branch is an affine function of `1 - cos t` with the slope `s_j w`,
where `s_j = diagonalSlope D j`. The branches `F_j` themselves satisfy, for `d_j > 0`,

    |F_j'(t) - s_j w sin t| ≤ 4 η D w |sin t|.

The errors of the differences of two branches of the same parity contain the same factor as the
differences: `1 - cos t` for the odd branches, which meet at `t = 0`, and `1 + cos t` for the even
ones, which meet at `t = π`.

## Main results

* `LGT.YangMills.IsDiagonalThree.velocity`: the group velocity.
* `LGT.YangMills.IsDiagonalThree.increasing`: the branches `evenUniform`, `evenStandard` and
  `oddStandard` are strictly increasing on `[0, π]`.
* `LGT.YangMills.IsDiagonalThree.odd_splitting`, `LGT.YangMills.IsDiagonalThree.even_splitting`:
  the differences of branches.
-/

open Matrix ManyBody ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β g δ η : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}
  {E : (Fin D → ℝ) → ℝ} {F : PairMode → ℝ → ℝ}

namespace IsDiagonalThree

variable {m : ℝ} (h : IsDiagonalThree a β m δ η M F)

include h

/-- For `d_j > 0`, all `s`, `t` satisfy
`|F_j(s) - F_j(t) - s_j w (cos t - cos s)| ≤ 4 η D w |cos s - cos t|`. -/
theorem slope {j : PairMode} (hj : 0 < PairMode.multiplicity D j) :
    HasCosineSlope (F j) (diagonalSlope D j * weightThree a β)
      (4 * η * D * weightThree a β) := by
  intro x y
  exact (h.difference j hj x y).trans_eq (by ring)

/-- The derivative of a branch of positive multiplicity satisfies
`|F_j'(t) - s_j w sin t| ≤ 4 η D w |sin t|`. -/
theorem velocity {j : PairMode} (hj : 0 < PairMode.multiplicity D j) (t : ℝ) :
    |deriv (F j) t - diagonalSlope D j * weightThree a β * Real.sin t| ≤
      4 * η * D * weightThree a β * |Real.sin t| :=
  (h.slope hj).deriv_bound (h.analytic _ _).differentiableAt

/-- The energy scale `w` is positive. -/
theorem weight_pos : 0 < weightThree a β := weightThree_pos h.weak.1 h.weak.2.1.ne

private theorem scaled_error : 4 * η * D ≤ (D : ℝ) / 8 := by
  linarith [mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg (α := ℝ) D)]

/-- For the branches other than `evenResidual` and `oddResidual`, of positive multiplicity, the
slope `s_j` exceeds the error `4 η D`. -/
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

/-- The branches of positive multiplicity other than `evenResidual` and `oddResidual` are strictly
increasing on `[0, π]`. -/
theorem increasing {j : PairMode} (hj : 0 < PairMode.multiplicity D j)
    (h₁ : j ≠ .evenResidual) (h₂ : j ≠ .oddResidual) :
    StrictMonoOn (F j) (Set.Icc 0 Real.pi) :=
  (h.slope hj).strictMonoOn (mul_lt_mul_of_pos_right (h.nonflat hj h₁ h₂) h.weight_pos)

/-- The branches of positive multiplicity are even functions of `t`. -/
theorem even {j : PairMode} (hj : 0 < PairMode.multiplicity D j) (t : ℝ) :
    F j (-t) = F j t := (h.slope hj).eq (Real.cos_neg t)

/-- If `oddResidual` has positive multiplicity, `F_oddStandard(t) - F_oddResidual(t)` differs from
`(5 / 11) D w (1 - cos t)` by at most `8 η D w (1 - cos t)`. -/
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

/-- For two branches `i`, `j` of positive multiplicity which agree at `t = π`, `F_j(t) - F_i(t)`
differs from `(s_i - s_j) w (1 + cos t)` by at most `8 η D w (1 + cos t)`. -/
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
