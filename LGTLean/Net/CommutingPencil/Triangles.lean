/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sums over triangles for a pair of commuting matrix pencils

Write `X` and `F` for diagonal matrices. The relation `[X,T²] = [F,T]` gives
a pair of commuting pencils `T - a X` and `T² - a F`. We will apply the same
summation over triangles twice. First it gives a diagonal change of basis
making `T` symmetric. Next it puts the reciprocals of the positive
eigenvectors of `T - a X` in a common plane.

The motivation is the strict total positivity question in
`docs/conjectures/seventh_casimir.md` for the problem of arXiv:2407.19181v2,
lines 883–885. The statements here concern real matrices alone.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.CommutingPencil

variable {ι : Type*} [Fintype ι]

/-- Entrywise form of `[X,T²] = [F,T]`, where `x` and `f` are the diagonals. -/
def IsQuadratic (T : Matrix ι ι ℝ) (x f : ι → ℝ) : Prop :=
  ∀ i j, (x i - x j) * (T * T) i j = (f i - f j) * T i j

/-- At parameter `a` the vector `z` is a strictly positive eigenvector with
eigenvalue `b`. The diagonal of `T` can have either sign. -/
def IsPositiveMode (T : Matrix ι ι ℝ) (x : ι → ℝ) (a b : ℝ) (z : ι → ℝ) : Prop :=
  (∀ i, 0 < z i) ∧ ∀ i, ∑ k, T i k * z k = (a * x i + b) * z i

/-- The circulation around an oriented triangle. -/
def cycleSum (D : ι → ι → ℝ) (i j k : ι) : ℝ := D i j + D j k + D k i

private theorem sum_rotate (g : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, g j k i = ∑ i, ∑ j, ∑ k, g i j k := by
  rw [Finset.sum_comm (f := fun i j => ∑ k, g j k i)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- If the sum of `C` over the triangles on each edge vanishes, and `C` has
the same weak sign as the circulation, their product vanishes on each triangle. -/
theorem triangle_mul_eq_zero {C : ι → ι → ι → ℝ} {D : ι → ι → ℝ}
    (hcyc : ∀ i j k, C i j k = C j k i)
    (hs : ∀ i j, ∑ k, C i j k = 0)
    (hpos : ∀ i j k, 0 ≤ C i j k * cycleSum D i j k) (i j k : ι) :
    C i j k * cycleSum D i j k = 0 := by
  have h₁ : ∑ i, ∑ j, ∑ k, C i j k * D i j = 0 := by
    simp_rw [← sum_mul, hs, zero_mul, sum_const_zero]
  have h₂ : ∑ i, ∑ j, ∑ k, C i j k * D j k = 0 := by
    refine Eq.trans ?_ ((sum_rotate fun i j k => C i j k * D i j).trans h₁)
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hcyc i j k]
  have h₃ : ∑ i, ∑ j, ∑ k, C i j k * D k i = 0 := by
    refine Eq.trans ?_ ((sum_rotate fun i j k => C i j k * D j k).trans h₂)
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hcyc i j k]
  have h : ∑ i, ∑ j, ∑ k, C i j k * cycleSum D i j k = 0 := by
    simp only [cycleSum, mul_add, sum_add_distrib, h₁, h₂, h₃, add_zero]
  have hj (i j : ι) := sum_nonneg (s := univ) (fun k _ => hpos i j k)
  have hi (i : ι) := sum_nonneg (s := univ) (fun j _ => hj i j)
  have e := (sum_eq_zero_iff_of_nonneg fun i _ => hi i).mp h i (mem_univ i)
  have d := (sum_eq_zero_iff_of_nonneg fun j _ => hj i j).mp e j (mem_univ j)
  exact (sum_eq_zero_iff_of_nonneg fun k _ => hpos i j k).mp d k (mem_univ k)

/-- A positive multiple of a difference cannot be the sum of an alternating
function over triangles on the edge, unless the difference vanishes. -/
theorem edge_sum_eq_zero {C : ι → ι → ι → ℝ} {R : ι → ℝ} {w : ι → ι → ℝ}
    (ha : ∀ i j k, C i j k = -C i k j) (hw : ∀ i j, i ≠ j → 0 < w i j)
    (he : ∀ i j, ∑ k, C i j k = w i j * (R i - R j)) (i j : ι) :
    ∑ k, C i j k = 0 := by
  obtain ⟨m, _, hm⟩ := exists_max_image univ R ⟨i, mem_univ i⟩
  have h0 : ∑ j, ∑ k, C m j k = 0 := by
    have h : ∑ j, ∑ k, C m j k = -(∑ j, ∑ k, C m j k) := by
      conv_rhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => ha m j k
    linarith
  simp_rw [he] at h0
  have hp (k : ι) (_ : k ∈ univ) : 0 ≤ w m k * (R m - R k) := by
    by_cases h : m = k
    · simp [h]
    exact mul_nonneg (hw m k h).le (sub_nonneg.mpr (hm k (mem_univ k)))
  have eq (k : ι) : R m = R k := by
    by_cases h : m = k
    · rw [h]
    have hz := (sum_eq_zero_iff_of_nonneg hp).mp h0 k (mem_univ k)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hw m k h).ne')
  rw [he, ← eq i, ← eq j, sub_self, mul_zero]

end ManyBody.CommutingPencil
