/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.PositiveSection

/-!
# Comparing a solution on an interval with a solution on the whole chain

Let `A` be a five-diagonal Z-matrix with positive column sums (`ColumnZ A`) and `σ > 0`. Let `x, y`
satisfy `A x + σ y = 0` at all sites, and let `u, v ≥ 0` vanish after the site `k` and satisfy the
two coupled equations at the sites before `k`, with boundary values of which one is positive
(`Section A k σ a u v`, `Section B k σ b v u`). Then

  `σ ∑ i > k, |(y - v) i| < σ |(y - v) k| + ∑ j, beyond A k j * |(x - u) j|`,

where `beyond A k j = ∑ i ≥ k, |A i j|`. The inequality results from adding the equations for `u`
at the sites before `k` and the absolute values of the equations for `x - u` at the other sites;
the column sums of `A` are positive, and `u`, `v` are nonnegative. Only column sums over the rows
from `k` on occur.

## Main definitions

* `ManyBody.InversePositive.tail`, `ManyBody.InversePositive.beyond`.

## Main results

* `ManyBody.InversePositive.ColumnZ.balance`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)} {a b : ℝ}
variable {u v : Fin (n + 1) → ℝ}

/-- The sum of `|x i|` over the sites `i > k`. -/
def tail (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, if k < i then |x i| else 0

theorem tail_nonneg : 0 ≤ tail k x := sum_nonneg fun _ _ ↦ ite_nonneg (abs_nonneg _) le_rfl

/-- Each value after the site `k` is at most the sum of all of them. -/
theorem le_tail {i : Fin (n + 1)} (hi : k < i) : |x i| ≤ tail k x := by
  have h := single_le_sum (f := fun j ↦ if k < j then |x j| else 0)
    (fun _ _ ↦ ite_nonneg (abs_nonneg _) le_rfl) (mem_univ i)
  rwa [ite_eq_left hi] at h

/-- The sum of the absolute values of the entries of column `j` in the rows `i ≥ k`. -/
def beyond (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k j : Fin (n + 1)) :=
  ∑ i, if k ≤ i then |A i j| else 0

private theorem tail_abs (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :
    (∑ i, if k ≤ i then |(A *ᵥ z) i| else 0) ≤ ∑ j, beyond A k j * |z j| := by
  simp only [beyond, sum_mul]
  rw [sum_comm (f := fun j i ↦ (if k ≤ i then |A i j| else 0) * |z j|)]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases h : k ≤ i
  · simp only [ite_eq_left h, ← abs_mul]
    exact abs_sum_le_sum_abs (fun j ↦ A i j * z j) univ
  · simp [h]

private theorem tail_row (ha : ColumnZ A) (hs : 0 ≤ σ) (hu : Section A k σ a u v)
    (hv : Section B k σ b v u) (hn : 0 ≤ u)
    (he : ∀ i, (A *ᵥ x) i + σ * y i = 0) (i : Fin (n + 1)) :
    (A *ᵥ u) i + σ * v i + σ * (if k < i then |(y - v) i| else 0) ≤
      σ * (if k = i then |(y - v) k| else 0) +
      if k ≤ i then |(A *ᵥ (x - u)) i| else 0 := by
  rcases lt_trichotomy i k with hi | rfl | hi
  · simp [hu.equation _ hi, hi.not_gt, hi.ne', hi.not_ge]
  · simp only [lt_self_iff_false, ite_false, ite_true, le_refl, mul_zero, add_zero, mulVec_sub,
      Pi.sub_apply]
    linarith only [he i, neg_le_abs ((A *ᵥ x) i - (A *ᵥ u) i),
      mul_le_mul_of_nonneg_left (neg_le_abs (y i - v i)) hs]
  · simp only [ite_eq_left hi, ite_eq_right hi.ne, ite_eq_left hi.le, mul_zero, zero_add,
      mulVec_sub, Pi.sub_apply, hv.after i hi, sub_zero]
    have hn' : (A *ᵥ u) i ≤ 0 :=
      sum_nonpos (s := univ) fun j _ ↦ ha.connected.term_nonpos hn (hu.after _ hi) j
    have ht : σ * |y i| = |(A *ᵥ x) i| := by
      rw [← abs_of_nonneg hs, ← abs_mul, show σ * y i = -(A *ᵥ x) i by linarith only [he i],
        abs_neg]
    rw [ht]
    cases le_total ((A *ᵥ x) i) 0 with
    | inl hl =>
      rw [abs_of_nonpos hl]
      linarith only [neg_le_abs ((A *ᵥ x) i - (A *ᵥ u) i)]
    | inr hr =>
      rw [abs_of_nonneg hr]
      linarith only [le_abs_self ((A *ᵥ x) i - (A *ᵥ u) i), hn']

/-- The sum of `|y - v|` after the site `k` is bounded by its value at `k` and by the differences
`|x - u|`, weighted with the column sums of `A` over the rows from `k` on. The inequality is strict
if one of the boundary values of `u`, `v` is positive. -/
theorem ColumnZ.balance (ha : ColumnZ A) (hs : 0 < σ) (hu : Section A k σ a u v)
    (hv : Section B k σ b v u) (hn : 0 ≤ u) (hn' : 0 ≤ v) (hd : 0 < a ∨ 0 < b)
    (he : ∀ i, (A *ᵥ x) i + σ * y i = 0) :
    σ * tail k (y - v) < σ * |(y - v) k| + ∑ j, beyond A k j * |(x - u) j| := by
  have hp : 0 < (∑ i, (A *ᵥ u) i) + σ * ∑ i, v i := by
    simp only [mulVec, dotProduct]
    rw [sum_comm, mul_sum, ← sum_add_distrib]
    simp_rw [← sum_mul]
    apply sum_pos' (fun j _ ↦ add_nonneg (mul_nonneg (ha.excess j).le (hn j))
      (mul_nonneg hs.le (hn' j)))
    refine ⟨0, mem_univ _, ?_⟩
    rcases hd with ha₀ | hb₀
    · exact add_pos_of_pos_of_nonneg (mul_pos (ha.excess _) (hu.initial ▸ ha₀))
        (mul_nonneg hs.le (hn' _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (ha.excess _).le (hn _))
        (mul_pos hs (hv.initial ▸ hb₀))
  have hm := sum_le_sum (s := univ) fun i _ ↦ tail_row ha hs.le hu hv hn he i
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true] at hm
  unfold tail
  linarith only [hp, hm, tail_abs A k (x - u)]

end ManyBody.InversePositive

end
