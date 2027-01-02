/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.TailBalance

/-!
# Excluding an eigenvector using only the last two retained sites

If absolute column sums past a cut are small, the balance of
a positive section forces a large discrepancy near that cut.
A decay estimate for the discrepancy then rules out the eigenvector.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)} {a b : ℝ}
variable {u v : Fin (n + 1) → ℝ} {C : ℝ}

def earlier (k : Fin (n + 1)) (d : ℕ) : Fin (n + 1) := ⟨k.val - d, by omega⟩

/-- Column bounds relevant for a discrepancy in the retained equations. -/
structure TailBudget (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin (n + 1)) (C : ℝ) : Prop where
  cost : 0 ≤ C
  past : ∀ j, k ≤ j → beyond A k j ≤ C
  edge : ∀ j, j.val + 1 = k.val ∨ j.val + 2 = k.val → beyond A k j ≤ C / 2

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

def pairSize (x y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := |x i| + |y i|

/-- Attenuation conditions at the last three retained sites. -/
def Fades (k : Fin (n + 1)) (x y : Fin (n + 1) → ℝ) :=
  let m := tail k x + tail k y
  3 * pairSize x y k ≤ m ∧
  9 * pairSize x y (earlier k 1) ≤ m ∧
  9 * pairSize x y (earlier k 2) ≤ m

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
