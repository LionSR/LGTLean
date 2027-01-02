/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Rescaling

/-!
# An energy estimate for two coupled equations on an interval

Let `A` and `B` be real matrices of order `n + 1` whose blocks `M` without the last row and the
first column satisfy `2 (r + M i i) + ∑ j ≠ i, |M i j + M j i| < 0` for every `i`
(`NegativeEnergy M r`), and let `0 ≤ σ ≤ r`. Let `x` and `y` vanish at site `0` and after a site
`k`. Multiplying `A x + σ y` and `B y + σ x` at the site `i` by `x (i+1)` and `y (i+1)` and summing
over `i < n` gives

  `2 ∑ i, (A x + σ y) i * x (i+1) + 2 ∑ i, (B y + σ x) i * y (i+1) + r (x k² + y k²) ≤ 0`.

The terms with `σ` connect neighbouring sites of `x` and `y`. In the estimate the squares at the
last site `k` are used only once, which leaves the term with `x k² + y k²`, even for `σ = r`. If the
equations hold except near `k`, this bounds the values at `k`.

## Main results

* `ManyBody.InversePositive.coupled_energy`: the estimate above.
* `ManyBody.InversePositive.sum_abs_of_sq`: the passage from squares to absolute values.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}

/-- If `shifted A` satisfies `NegativeEnergy` with the constant `r` and `x 0 = 0`, then
`∑ i < n, (A x) i * x (i+1) ≤ -r ∑ i, x i²`. -/
theorem NegativeEnergy.pairing (h : NegativeEnergy (shifted A) r)
    (hx : x 0 = 0) :
    (∑ i : Fin n, (A *ᵥ x) i.castSucc * x i.succ) ≤ -(r * ∑ i, x i ^ 2) := by
  by_cases hn : (fun i : Fin n ↦ x i.succ) = 0
  · have he : x = 0 := by
      ext i
      cases i using Fin.cases with
      | zero => exact hx
      | succ j => exact congrFun hn j
    simp [he]
  have he := h.bound hn
  simp only [shifted_apply A hx] at he
  rw [Fin.sum_univ_succ (n := n) (fun i ↦ x i ^ 2), hx, zero_pow (by decide), zero_add]
  exact he.le

/-- A single link, with the cost of the two sites shared equally. -/
private theorem link_energy {a b t r : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) :
    2 * t * a * b ≤ r * (a ^ 2 + b ^ 2) := by
  linarith only [mul_nonneg ht (sq_nonneg (a - b)),
    mul_le_mul_of_nonneg_right hr (add_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- If `0 ≤ σ ≤ r` and `x` vanishes at `0` and after `k`, then
`2 ∑ i, σ y i * x (i+1) + r y k² ≤ r ∑ i, x i² + r ∑ i, y i²`. -/
theorem coupled_cost (hs : 0 ≤ σ) (hr : σ ≤ r) (hx : x 0 = 0)
    (k : Fin (n + 1)) (ht : ∀ j, k < j → x j = 0) :
    2 * (∑ i : Fin n, σ * y i.castSucc * x i.succ) + r * y k ^ 2 ≤
      r * (∑ i, x i ^ 2) + r * (∑ i, y i ^ 2) := by
  have hl (i : Fin n) :
      2 * (σ * y i.castSucc * x i.succ) ≤
      r * x i.succ ^ 2 + r * (if i.castSucc = k then 0 else y i.castSucc ^ 2) := by
    by_cases hi : i.castSucc = k
    · rw [ite_eq_left hi, mul_zero, add_zero]
      by_cases h : x i.succ = 0
      · simp [h]
      · exact False.elim (h (ht _ (by rw [← hi]; exact Fin.castSucc_lt_succ)))
    rw [ite_eq_right hi, ← mul_add, add_comm]
    linarith only [link_energy (a := y i.castSucc) (b := x i.succ) hs hr]
  have hu := sum_le_sum (s := univ) fun i _ ↦ hl i
  simp only [← mul_sum, sum_add_distrib] at hu
  have he : (∑ i : Fin n, x i.succ ^ 2) = ∑ i, x i ^ 2 := by
    rw [Fin.sum_univ_succ (n := n) (fun i ↦ x i ^ 2), hx, zero_pow (by decide), zero_add]
  have hm : (∑ i : Fin n, if i.castSucc = k then 0 else y i.castSucc ^ 2) + y k ^ 2 ≤
      ∑ i, y i ^ 2 := by
    have ho (i : Fin (n + 1)) :
        y i ^ 2 = (if i = k then 0 else y i ^ 2) + (if i = k then y k ^ 2 else 0) := by
      split_ifs with h <;> simp [*]
    conv_rhs => enter [2, i]; rw [ho i]
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    gcongr
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (ite_nonneg le_rfl (sq_nonneg _))
  rw [he] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hm (hs.trans hr)]

/-- If `shifted A` and `shifted B` satisfy `NegativeEnergy` with the constant `r`, `0 ≤ σ ≤ r`, and
`x`, `y` vanish at `0` and after `k`, then twice the sum of `(A x + σ y) i * x (i+1)` and
`(B y + σ x) i * y (i+1)` over `i < n`, plus `r (x k² + y k²)`, is at most zero. -/
theorem coupled_energy (hA : NegativeEnergy (shifted A) r)
    (hB : NegativeEnergy (shifted B) r) (hs : 0 ≤ σ) (hr : σ ≤ r)
    (k : Fin (n + 1)) (hx : x 0 = 0) (hy : y 0 = 0)
    (ht : ∀ j, k < j → x j = 0) (hu : ∀ j, k < j → y j = 0) :
    2 * ((∑ i : Fin n, ((A *ᵥ x) i.castSucc + σ * y i.castSucc) * x i.succ) +
      (∑ i : Fin n, ((B *ᵥ y) i.castSucc + σ * x i.castSucc) * y i.succ)) +
      r * (x k ^ 2 + y k ^ 2) ≤ 0 := by
  simp only [add_mul, sum_add_distrib]
  linarith only [hA.pairing hx, hB.pairing hy, coupled_cost (y := y) hs hr hx k ht,
    coupled_cost (y := x) hs hr hy k hu]

private theorem taxicab (a b : ℝ) :
    4 * |a| * (|a| + |b|) ≤ 5 * (a ^ 2 + b ^ 2) := by
  linarith only [sq_nonneg (|a| - 2 * |b|), sq_abs a, sq_abs b, sq_nonneg b]

/-- If `T (a² + b²) ≤ -2 u (a c + b d)` with `u ≥ 0`, then `2 T (|a| + |b|) ≤ 5 u (|c| + |d|)`. -/
theorem sum_abs_of_sq {a b c d T u : ℝ} (hu : 0 ≤ u)
    (he : T * (a ^ 2 + b ^ 2) ≤ -(2 * u * (a * c + b * d))) :
    2 * T * (|a| + |b|) ≤ 5 * u * (|c| + |d|) := by
  by_cases h : a = 0 ∧ b = 0
  · simp only [h.1, h.2, abs_zero, add_zero, mul_zero]
    positivity
  have hp : 0 < a ^ 2 + b ^ 2 :=
    (add_nonneg (sq_nonneg a) (sq_nonneg b)).lt_of_ne fun he ↦ by
      have h₁ := sq_nonneg a
      have h₂ := sq_nonneg b
      exact h ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
  have hk : -(a * c + b * d) ≤ |a| * |c| + |b| * |d| := by
    rw [← abs_mul, ← abs_mul]
    exact (neg_le_abs _).trans (abs_add_le _ _)
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right he (add_nonneg (abs_nonneg a) (abs_nonneg b)),
    mul_le_mul_of_nonneg_left hk (mul_nonneg hu (add_nonneg (abs_nonneg a) (abs_nonneg b))),
    mul_le_mul_of_nonneg_right (taxicab a b) (mul_nonneg hu (abs_nonneg c)),
    mul_le_mul_of_nonneg_right (taxicab b a) (mul_nonneg hu (abs_nonneg d))]

end ManyBody.InversePositive

end
