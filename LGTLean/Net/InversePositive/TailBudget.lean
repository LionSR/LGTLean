/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.TailBalance

/-!
# Excluding a solution on the whole chain

Let `A`, `B` be five-diagonal Z-matrices with positive column sums and `σ > 0`. Suppose that
`u, v ≥ 0` solve the coupled equations `A u + σ v = 0`, `B v + σ u = 0` at the sites before `k` and
vanish after `k`, with a positive boundary value. Then there is no solution `x, y` of the equations
at all sites such that

* the sums of the absolute values of the entries of `A` and `B` in the rows from `k` on are at most
  `9 σ / 20` in each column from `k` on, and half of this in the two columns before `k`
  (`TailBudget`), and
* the values of `|x - u| + |y - v|` at the sites `k`, `k - 1`, `k - 2` are at most `1/3`, `1/9`,
  `1/9` of its sum over the sites after `k` (`Fades`).

Indeed, adding the two balance inequalities for these differences gives a contradiction.

## Main definitions

* `ManyBody.InversePositive.TailBudget`, `ManyBody.InversePositive.Fades`.

## Main results

* `ManyBody.InversePositive.impossible_tail`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)} {a b : ℝ}
variable {u v : Fin (n + 1) → ℝ} {C : ℝ}

/-- The site `k - d`, or `0` if `k < d`. -/
def earlier (k : Fin (n + 1)) (d : ℕ) : Fin (n + 1) := ⟨k.val - d, by omega⟩

/-- The sums of the absolute values of the entries in the rows from `k` on are at most `C` in the
columns from `k` on, and at most `C / 2` in the two columns before `k`. -/
structure TailBudget (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin (n + 1)) (C : ℝ) : Prop where
  /-- The bound is nonnegative. -/
  cost : 0 ≤ C
  /-- The bound for the columns from `k` on. -/
  past : ∀ j, k ≤ j → beyond A k j ≤ C
  /-- The bound for the two columns before `k`. -/
  edge : ∀ j, j.val + 1 = k.val ∨ j.val + 2 = k.val → beyond A k j ≤ C / 2

/-- For a five-diagonal matrix with `TailBudget A k C`, the sum of `|x j|` weighted with the column
sums over the rows from `k` on is bounded by the values of `x` at `k - 2`, `k - 1`, `k` and by
their sum after `k`. -/
theorem TailBudget.bound (h : TailBudget A k C) (ha : FiveZ A)
    (x : Fin (n + 1) → ℝ) :
    (∑ j, beyond A k j * |x j|) ≤ C * (tail k x + |x k|) +
      C / 2 * (|x (earlier k 1)| + |x (earlier k 2)|) := by
  have hc := h.cost
  let b (i j : Fin (n + 1)) := if i = j then |x i| else 0
  have hb (i j) : 0 ≤ b i j := ite_nonneg (abs_nonneg _) le_rfl
  have he (i) : ∑ j, b i j = |x i| := by simp [b]
  conv_rhs =>
    rw [← he k, ← he (earlier k 1), ← he (earlier k 2)]
  simp only [tail, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases hj : k ≤ j
  · have hf : (if k < j then |x j| else 0) + b k j = |x j| := by
      rcases hj.eq_or_lt with rfl | hj'
      · simp [b]
      · simp [b, hj', hj'.ne]
    rw [hf]
    exact (mul_le_mul_of_nonneg_right (h.past j hj) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg (hb _ _) (hb _ _))))
  have hz : 0 ≤ C * ((if k < j then |x j| else 0) + b k j) :=
    mul_nonneg hc (add_nonneg (ite_nonneg (abs_nonneg _) le_rfl) (hb _ _))
  refine le_add_of_nonneg_of_le hz ?_
  by_cases hr : j.val + 1 = k.val ∨ j.val + 2 = k.val
  · refine (mul_le_mul_of_nonneg_right (h.edge j hr) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases hr with hr | hr
    · apply le_add_of_le_of_nonneg _ (hb _ _)
      simp [b, show earlier k 1 = j by ext; simp [earlier]; omega]
    · apply le_add_of_nonneg_of_le (hb _ _)
      simp [b, show earlier k 2 = j by ext; simp [earlier]; omega]
  have h₀ : beyond A k j = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    split_ifs
    · rw [ha.far i j (Or.inr (by omega)), abs_zero]
    · rfl
  rw [h₀, zero_mul]
  exact mul_nonneg (by positivity) (add_nonneg (hb _ _) (hb _ _))

/-- The number `|x i| + |y i|`. -/
def pairSize (x y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := |x i| + |y i|

/-- The values of `|x| + |y|` at `k`, `k - 1` and `k - 2` are at most `1/3`, `1/9` and `1/9` of the
sum of `|x| + |y|` over the sites after `k`. -/
def Fades (k : Fin (n + 1)) (x y : Fin (n + 1) → ℝ) :=
  let m := tail k x + tail k y
  3 * pairSize x y k ≤ m ∧
  9 * pairSize x y (earlier k 1) ≤ m ∧
  9 * pairSize x y (earlier k 2) ≤ m

/-- If `u, v ≥ 0` solve the equations on the sites up to `k` with a positive boundary value, and
the column sums from `k` on are at most `9 σ / 20` in the sense of `TailBudget`, there is no
solution `x, y` on all sites whose difference to `u, v` satisfies `Fades`. -/
theorem impossible_tail (ha : ColumnZ A) (hb : ColumnZ B) (hs : 0 < σ)
    (hu : Section A k σ a u v) (hv : Section B k σ b v u)
    (hn : 0 ≤ u) (hn' : 0 ≤ v) (hpos : 0 < a ∨ 0 < b)
    (he : ∀ i, (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, (B *ᵥ y) i + σ * x i = 0)
    (hc : TailBudget A k (9 * σ / 20)) (hc' : TailBudget B k (9 * σ / 20))
    (hd : Fades k (x - u) (y - v)) : False := by
  obtain ⟨h₀, h₁, h₂⟩ := hd
  unfold pairSize at h₀ h₁ h₂
  have hx := (ha.balance hs hu hv hn hn' hpos he).trans_le
    (add_le_add le_rfl (hc.bound ha.toFiveZ (x - u)))
  have hy := (hb.balance hs hv hu hn' hn hpos.symm he').trans_le
    (add_le_add le_rfl (hc'.bound hb.toFiveZ (y - v)))
  have hm : 0 ≤ tail k (x - u) + tail k (y - v) := add_nonneg tail_nonneg tail_nonneg
  linarith only [hx, hy, mul_nonneg hs.le hm, mul_le_mul_of_nonneg_left h₀ hs.le,
    mul_le_mul_of_nonneg_left h₁ hs.le, mul_le_mul_of_nonneg_left h₂ hs.le]

end ManyBody.InversePositive

end
