/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Rates

/-!
# Increasing solutions of a five-diagonal difference equation

`Rising n k x` says that the sequence `x` has `x k ≥ 0`, that `2 |x i| ≤ x k` for all `i < k`, and
that `x` does not decrease from `k` to `n`. For such sequences and coefficients `X` with the sign
conditions `IsRegular n X`, this file estimates the terms of the equation

  `a (x (i+1) - x i) + θ b (x (i+2) - x (i+1))`
  `  = c (x i - x (i-1)) + d (x (i-1) - x (i-2)) + s x i + μ y i`

(`Holds X μ θ x y i`) for `i ≥ k`. The backward terms, those with `c` and `d`, have a nonnegative
sum, and together with `s x i` they are at most `(s + 2 c) x i`. Only for `i` equal to `k` or
`k + 1` do they involve values before `k`, which may have either sign. For `θ ≥ 0` and `i < n` it
follows that `a (x (i+1) - x i) ≤ (s + 2 c) x i + μ y i`.

## Main definitions

* `ManyBody.Pentadiagonal.Rising`.

## Main results

* `ManyBody.Pentadiagonal.Rising.back_nonneg`, `ManyBody.Pentadiagonal.Rising.back_upper`: the
  backward terms.
* `ManyBody.Pentadiagonal.Rising.step_upper`: a bound on the next difference.
-/

namespace ManyBody.Pentadiagonal

/-- The sequence has `x k ≥ 0`, its values before `k` are at most half as large as `x k`, and it
does not decrease from `k` to `n`. -/
structure Rising (n : ℕ) (k : ℤ) (x : ℤ → ℝ) : Prop where
  /-- The coordinate determining the sign of the sequence. -/
  nonneg : 0 ≤ x k
  /-- Earlier values, including the zero extension, are small. -/
  before : ∀ i, i < k → 2 * |x i| ≤ x k
  /-- The sequence does not decrease after the prescribed coordinate. -/
  step : ∀ i : ℤ, k < i → i ≤ n → 0 ≤ diff x i

variable {n : ℕ} {k i : ℤ} {x y : ℤ → ℝ} {X Y : Rows} {μ θ : ℝ}

@[simp] theorem diff_next (x : ℤ → ℝ) (i : ℤ) : diff x (i + 1) = x (i + 1) - x i := by
  simp [diff]

theorem diff_two (x : ℤ → ℝ) (i : ℤ) : diff x (i + 2) = x (i + 2) - x (i + 1) := by
  unfold diff
  rw [show i + 2 - 1 = i + 1 by omega]

/-- Row equation in ordinary coordinates. -/
theorem Holds.values (e : Holds X μ θ x y i) :
    ((X i).a - θ * (X i).b) * x (i + 1) + θ * (X i).b * x (i + 2) =
      (X i).diag * x i + μ * y i - ((X i).c - (X i).d) * x (i - 1) -
        (X i).d * x (i - 2) := by
  unfold Holds at e
  rw [diff_next, diff_two] at e
  unfold diff at e
  rw [show i - 1 - 1 = i - 2 by omega] at e
  unfold Row.diag
  linarith only [e]

namespace Rising

variable (p : Rising n k x)
include p

/-- The values from `k` on are at least `x k`. -/
theorem le (hi : k ≤ i) (hin : i ≤ n) : x k ≤ x i := by
  induction i using Int.inductionOn' (b := k) with
  | zero => exact le_rfl
  | succ j hj ih =>
    apply le_trans (ih hj (by omega))
    exact sub_nonneg.mp (by simpa using p.step (j + 1) (by omega) hin)
  | pred => omega

/-- The values before `k` lie in the interval `[-x k / 2, x k / 2]`. -/
theorem earlier (hi : i < k) : -x k / 2 ≤ x i ∧ x i ≤ x k / 2 := by
  have ha := p.before i hi
  constructor
  · linarith only [ha, neg_le_abs (x i)]
  · linarith only [ha, le_abs_self (x i)]

/-- The differences `x i - x (i-1)`, `k ≤ i ≤ n`, are nonnegative, including the one at `k`. -/
theorem diff_nonneg (hi : k ≤ i) (hin : i ≤ n) : 0 ≤ diff x i := by
  rcases hi.eq_or_lt with rfl | h
  · unfold diff
    linarith only [p.nonneg, (p.earlier (i := k - 1) (by omega)).2]
  · exact p.step i h hin

/-- For `k ≤ i ≤ n`, twice the difference at `i` plus the one at `i - 1` is nonnegative. -/
theorem prev_diff (hi : k ≤ i) (hin : i ≤ n) :
    0 ≤ 2 * diff x i + diff x (i - 1) := by
  rcases hi.eq_or_lt with rfl | h
  · unfold diff
    linarith only [p.nonneg, (p.earlier (i := k - 1) (by omega)).2,
      (p.earlier (i := k - 1 - 1) (by omega)).2]
  · exact add_nonneg (mul_nonneg (by norm_num) (p.diff_nonneg h.le hin))
      (p.diff_nonneg (by omega) (by omega))

/-- The backward part of the equation is at least `(c - 2 d) (x i - x (i-1))`. -/
theorem back_lower (hX : IsRegular n X) (hi : k ≤ i) (hi₀ : 0 ≤ i) (hin : i ≤ n) :
    ((X i).c - 2 * (X i).d) * diff x i ≤
      (X i).c * diff x i + (X i).d * diff x (i - 1) := by
  linarith only [mul_nonneg (hX.d i hi₀ hin) (p.prev_diff hi hin)]

/-- The backward part of the equation is nonnegative. -/
theorem back_nonneg (hX : IsRegular n X) (hi : k ≤ i) (hi₀ : 0 ≤ i) (hin : i ≤ n) :
    0 ≤ (X i).c * diff x i + (X i).d * diff x (i - 1) :=
  (mul_nonneg (sub_nonneg.mpr (hX.backward i hi₀ hin)) (p.diff_nonneg hi hin)).trans
    (p.back_lower hX hi hi₀ hin)

/-- For `j ≤ i` and `k ≤ i ≤ n`, `x j ≥ -x i`. -/
theorem earlier_lower (hi : k ≤ i) (hin : i ≤ n) {j : ℤ} (hj : j ≤ i) :
    -x i ≤ x j := by
  have hki := p.le hi hin
  rcases lt_or_ge j k with h | h
  · linarith only [p.nonneg, hki, (p.earlier h).1]
  · linarith only [p.nonneg, hki, p.le h (hj.trans hin)]

/-- The backward part of the equation together with `s x i` is at most `(s + 2 c) x i`. -/
theorem back_upper (hX : IsRegular n X) (hi : k ≤ i) (hi₀ : 0 ≤ i) (hin : i ≤ n) :
    (X i).c * diff x i + (X i).d * diff x (i - 1) + (X i).s * x i ≤
      Test.u X i * x i := by
  have hd := hX.d i hi₀ hin
  have hc : 0 ≤ (X i).c - (X i).d := by linarith only [hd, hX.backward i hi₀ hin]
  unfold diff Test.u
  linarith only [mul_le_mul_of_nonneg_left (p.earlier_lower hi hin
    (j := i - 1) (by omega)) hc, mul_le_mul_of_nonneg_left (p.earlier_lower hi hin
    (j := i - 1 - 1) (by omega)) hd]

/-- The term with the second forward difference is nonnegative. -/
theorem far_nonneg (hX : IsRegular n X) (ht : 0 ≤ θ)
    (hi : k ≤ i) (hi₀ : 0 ≤ i) (hin : i < n) :
    0 ≤ θ * (X i).b * diff x (i + 2) := by
  by_cases hl : i = n - 1
  · simp [hl, hX.penult]
  exact mul_nonneg (mul_nonneg ht (hX.b i (by omega) hin.le))
    (p.step _ (by omega) (by omega))

/-- For a solution of the equation in row `i`, `k ≤ i < n`,
`a (x (i+1) - x i) ≤ (s + 2 c) x i + μ y i`. -/
theorem step_upper (hX : IsRegular n X) (ht : 0 ≤ θ)
    (hi : k ≤ i) (hi₀ : 0 ≤ i) (hin : i < n) (e : Holds X μ θ x y i) :
    (X i).a * diff x (i + 1) ≤ Test.u X i * x i + μ * y i := by
  unfold Holds at e
  linarith only [e, p.far_nonneg hX ht hi hi₀ hin, p.back_upper hX hi hi₀ hin.le]

end Rising

end ManyBody.Pentadiagonal
