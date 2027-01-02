/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.FifthPower

/-!
# A Dirichlet estimate on a line

The one-dimensional fundamental theorem applied to `f ^ 4` is the
input for the box Sobolev inequality. Both endpoints outside the
interval carry height zero. No constant depends on the interval length.
-/

open Finset
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {n : ℕ}

/-- Extension by zero, with the first site at 1. -/
def pad (f : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if h : k < n then f ⟨k, h⟩ else 0

@[simp] theorem pad_val (f : Fin n → ℝ) (i : Fin n) : pad f (i.val + 1) = f i := by
  simp [pad]

@[simp] theorem pad_end (f : Fin n → ℝ) : pad f (n + 1) = 0 := by
  simp [pad]

@[simp] theorem pad_pow (f : Fin n → ℝ) {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    pad (fun j ↦ f j ^ k) i = pad f i ^ k := by
  cases i
  · simp [pad, hk]
  · simp only [pad]
    split <;> simp [hk]

/-- Bilinear form of the line with two zero endpoints. -/
def line (f g : Fin n → ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), (pad f (i + 1) - pad f i) * (pad g (i + 1) - pad g i)

theorem line_nonneg (f : Fin n → ℝ) : 0 ≤ line f f :=
  sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem pad_sum (f : Fin n → ℝ) :
    (∑ i ∈ range (n + 1), pad f i ^ 6) = ∑ i, f i ^ 6 := by
  rw [sum_range_succ', ← Fin.sum_univ_eq_sum_range]
  simp [pad]

theorem pad_sum' (f : Fin n → ℝ) :
    (∑ i ∈ range (n + 1), pad f (i + 1) ^ 6) = ∑ i, f i ^ 6 := by
  rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  simp

private theorem abs_fourth (x y : ℝ) :
    |x ^ 4 - y ^ 4| ≤ |x - y| * (4 * (|x|^3 + |y|^3)) := by
  rw [show x ^ 4 - y ^ 4 = (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) by ring, abs_mul, abs_mul,
    abs_of_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (abs_add_le x y)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_) (abs_nonneg _)
  rw [← sq_abs x, ← sq_abs y]
  nlinarith [mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))
    (sq_nonneg (|x|-|y|)), pow_nonneg (abs_nonneg x) 3, pow_nonneg (abs_nonneg y) 3]

private theorem sixth_le (x y : ℝ) :
    (4 * (|x|^3+|y|^3)) ^ 2 ≤ 32 * (x ^ 6 + y ^ 6) := by
  rw [← Even.pow_abs (show Even 6 from ⟨3, rfl⟩) x,
    ← Even.pow_abs (show Even 6 from ⟨3, rfl⟩) y]
  nlinarith [sq_nonneg (|x|^3 - |y|^3)]

theorem fourth_le_line (f : Fin n → ℝ) (k : Fin n) :
    f k ^ 4 ≤ 8 * √(line f f) * √(∑ i, f i ^ 6) := by
  let h (i : ℕ) := pad f i
  have ht : ∑ i ∈ range (k.val + 1), (h (i + 1) ^ 4 - h i ^ 4) = f k ^ 4 := by
    rw [sum_range_sub (fun i ↦ h i ^ 4)]
    simp [h, pad]
  have hs : ∑ i ∈ range (n + 1), (4 * (|h (i + 1)|^3 + |h i|^3)) ^ 2 ≤
      64 * ∑ i, f i ^ 6 := by
    refine (sum_le_sum (s := range (n + 1))
      (fun i _ ↦ sixth_le (h (i + 1)) (h i))).trans_eq ?_
    rw [← mul_sum, sum_add_distrib, pad_sum', pad_sum]
    ring
  calc
    _ ≤ ∑ i ∈ range (k.val + 1), |h (i + 1) ^ 4 - h i ^ 4| :=
      ht ▸ sum_le_sum (fun _ _ ↦ le_abs_self _)
    _ ≤ ∑ i ∈ range (n + 1), |h (i + 1) ^ 4 - h i ^ 4| :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ ∑ i ∈ range (n + 1), |h (i + 1) - h i| * (4 * (|h (i + 1)|^3+|h i|^3)) :=
      sum_le_sum fun i _ ↦ abs_fourth _ _
    _ ≤ _ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun i ↦ |h (i + 1) - h i|)
        (fun i ↦ 4 * (|h (i + 1)|^3+|h i|^3))).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs)
        (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64),
        show √(64 : ℝ) = 8 by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      simp only [sq_abs]
      simp only [sq, h, line]
      ring

end ManyBody.IntegerGaussian.Box
