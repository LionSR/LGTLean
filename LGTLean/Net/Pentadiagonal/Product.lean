/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Interval
import Mathlib.Analysis.Real.Sqrt

/-!
# Simplicity on the full positive axis

A common positive comparison vector bounds the positive spectrum of a product
of two matrices. This gives a criterion on the coefficients alone for all the
positive eigenspaces, over the reals or over the complex numbers.

This is a matrix criterion motivated by arXiv:2407.19181v2, lines 883–885.
It makes no claim that the matrices of a given physical model satisfy its hypotheses.
-/

open Module Matrix

noncomputable section

namespace ManyBody.Pentadiagonal

variable {n : ℕ} {X : Rows} {P : Bool → Rows} {w : Seq n} {B : Bool → ℝ} {M u : ℝ}

/-- Weighted absolute row sums of a matrix. -/
def RowBound (A : End ℝ (Seq n)) (w : Seq n) (B : ℝ) : Prop :=
  ∀ i, ∑ j, |LinearMap.toMatrix' A i j| * w j ≤ B * w i

theorem RowBound.apply {A : End ℝ (Seq n)} (h : RowBound A w M) {x : Seq n}
    (hu : 0 ≤ u) (hx : ∀ i, |x i| ≤ u * w i) (i : Fin (n + 1)) :
    |A x i| ≤ u * M * w i := by
  let a := LinearMap.toMatrix' A
  have he : a.mulVecLin = A := LinearMap.mulVecLin_toMatrix' _
  rw [← he, mulVecLin_apply, mulVec, dotProduct]
  calc
    _ ≤ ∑ j, |a i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, u * (|a i j| * w j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, mul_left_comm u]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h i) hu

theorem eigenvalue_le (hw : ∀ i, 0 < w i) (hb : ∀ b, 0 ≤ B b)
    (hrow : ∀ b, RowBound (operator n (P b)) w (B b))
    {x : Seq n} (hx : x ≠ 0)
    (he : operator n (P true) (operator n (P false) x) = u • x) :
    |u| ≤ B false * B true := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ |x j| / w j) Finset.univ_nonempty
  let r := |x i| / w i
  have hr : 0 ≤ r := div_nonneg (abs_nonneg _) (hw i).le
  have h (j : Fin (n + 1)) : |x j| ≤ r * w j :=
    (div_le_iff₀ (hw j)).mp (hi _ (Finset.mem_univ _))
  have hi' : 0 < |x i| := by
    by_contra! hle
    have hz : r = 0 := by simp [r, le_antisymm hle (abs_nonneg _)]
    apply hx
    funext j
    exact abs_eq_zero.mp (le_antisymm (by simpa [hz] using h j) (abs_nonneg _))
  have H := (hrow true).apply (mul_nonneg hr (hb false)) ((hrow false).apply hr h) i
  rw [he, Pi.smul_apply, smul_eq_mul, abs_mul] at H
  refine le_of_mul_le_mul_right (H.trans_eq ?_) hi'
  calc
    _ = B false * B true * (r * w i) := by ring
    _ = _ := by rw [show r * w i = |x i| from div_mul_cancel₀ _ (hw i).ne']

/-- A sufficient condition involving only the rows of the two operators and
a single comparison vector. -/
structure ProductBounds (n : ℕ) (P : Bool → Rows) (w : Seq n) (B : Bool → ℝ)
    (M : ℝ) : Prop where
  /-- The comparison vector is strictly positive in every component. -/
  pos : ∀ i, 0 < w i
  /-- Both row bounds are nonnegative. -/
  nonneg : ∀ b, 0 ≤ B b
  /-- Absolute row sums with the indicated weights. -/
  row : ∀ b, RowBound (operator n (P b)) w (B b)
  /-- The end of the interval is nonnegative. -/
  upper : 0 ≤ M
  /-- The bounds cover the whole positive spectrum. -/
  sq : B false * B true ≤ M ^ 2
  /-- The local inequalities and the alternatives for each interior position. -/
  interval : IntervalBounds n M P

namespace ProductBounds

variable (h : ProductBounds n P w B M)
include h

/-- All positive real eigenvalues of the product have geometric multiplicity one. -/
theorem finrank_eigenspace_le_one (hu : 0 < u) :
    finrank ℝ (End.eigenspace (operator n (P true) * operator n (P false)) u) ≤ 1 := by
  by_cases hz : End.eigenspace (operator n (P true) * operator n (P false)) u = ⊥
  · rw [hz, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp hz
  have hub := (le_abs_self u).trans ((eigenvalue_le h.pos h.nonneg h.row hn
    (End.mem_eigenspace_iff.mp hx)).trans h.sq)
  have he := h.interval.finrank_eigenspace_le_one (Real.sqrt_pos.mpr hu)
    ((Real.sqrt_le_iff).mpr ⟨h.upper, hub⟩)
  rwa [Real.sq_sqrt hu.le] at he

/-- The same multiplicity bound for the transpose acting on complex columns. -/
theorem finrank_complex_transpose_le_one (hu : 0 < u) :
    finrank ℂ (End.eigenspace
      ((LinearMap.toMatrix' (operator n (P true) * operator n (P false))).map (↑))ᵀ.mulVecLin
        (u : ℂ)) ≤ 1 := by
  rw [finrank_eigenspace_transpose]
  refine (finrank_eigenspace_ofReal_le _ _).trans ?_
  rw [LinearMap.mulVecLin_toMatrix']
  exact h.finrank_eigenspace_le_one hu

end ProductBounds

end ManyBody.Pentadiagonal
