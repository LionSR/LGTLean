/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The scalar inequalities for fourth-order perturbation theory

In `LGTLean/Net/Feshbach/FourthOrder.lean` the low eigenvalues of `H₀ + D + V`, where `H₀` has a gap
`Δ` above its kernel, are compared with those of an effective operator of fourth order. This file
contains the polynomial inequalities that turn the errors found there into the final bound. All
quantities are nonnegative and in units of `Δ`: `w = ‖V‖ / Δ`, `δ = ‖D‖ / Δ`, `k` bounds the
commutator of `D` and `V`, `t` the third-order term, and `e₃`, `e₅` two terms of the third and the
fifth order in `V`. It is assumed that `w + δ ≤ 1/4`, `k ≤ 2 δ w` and `t ≤ w³`. The final error is

`32 w⁶ + 16 δ w⁴ + 4 w k + 16 w² t + 4 w² e₃ + 2 e₅` (`LGT.Feshbach.FourthOrder.totalError`).

## Main definitions

* `LGT.Feshbach.FourthOrder.formError`, `LGT.Feshbach.FourthOrder.residualError`,
  `LGT.Feshbach.FourthOrder.range`: bounds for the error of the energy of a trial vector, for its
  residual, and for the norm of the effective operator minus an energy.

## Main results

* `LGT.Feshbach.FourthOrder.lower_error_le`: the error in the lower bound of the eigenvalues, the
  error of the energy plus `8/3` times the square of the residual, is at most `totalError` up to a
  normalization factor.
* `LGT.Feshbach.FourthOrder.upper_error_le`: the error in the upper bound is at most `totalError`.
-/

namespace LGT

namespace Feshbach

namespace FourthOrder

section Scalar

variable {w δ k t e₃ e₅ : ℝ}

/-- The bound for the error of the energy of the trial vector, in units of the gap. -/
noncomputable def formError (w δ k t e₃ e₅ : ℝ) : ℝ :=
  (2 * δ + 11 / 8 * w ^ 2) * (25 / 16 * w ^ 2) ^ 2 / 4 + (2 * e₃ + w ^ 4) * w ^ 2 +
    25 / 16 * w ^ 2 * (t + w ^ 4) + (25 / 16 * w ^ 2) ^ 2 * (w ^ 2 + (t + w ^ 4)) / 4 +
    w ^ 2 * (25 / 16 * w ^ 2) * w ^ 2 + w ^ 2 * (25 / 16 * w ^ 2) ^ 2 * w ^ 2 / 4 +
    5 / 4 * w * (k * (1 + 2 * w)) + e₅

/-- The bound for the norm of the residual of the trial vector, in units of the gap. -/
noncomputable def residualError (w δ k t : ℝ) : ℝ :=
  w ^ 3 + k * (1 + 2 * w) + 5 / 4 * w * ((w ^ 2 + 2 * w ^ 4 + t) * (1 + 25 / 32 * w ^ 2) +
    (2 * δ + 11 / 8 * w ^ 2) * (25 / 32 * w ^ 2))

/-- The bound `2 δ + 11/8 w² + (w² + 2 w⁴ + t)` for the norm of the effective operator minus an
energy, in units of the gap. -/
noncomputable def range (w δ t : ℝ) : ℝ := 2 * δ + 11 / 8 * w ^ 2 + (w ^ 2 + 2 * w ^ 4 + t)

/-- The bound `32 w⁶ + 16 δ w⁴ + 4 w k + 16 w² t + 4 w² e₃ + 2 e₅` for the error of the eigenvalues,
in units of the gap. -/
noncomputable def totalError (w δ k t e₃ e₅ : ℝ) : ℝ :=
  32 * w ^ 6 + 16 * (δ * w ^ 4) + 4 * (w * k) + 16 * (w ^ 2 * t) + 4 * (w ^ 2 * e₃) + 2 * e₅

variable (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hwδ : w + δ ≤ 1 / 4) (hk : 0 ≤ k) (hkδ : k ≤ 2 * δ * w)
  (ht : 0 ≤ t) (htw : t ≤ w ^ 3)
include hw hδ hwδ ht

/-- `formError ≤ 57/10 w⁶ + 5/4 δ w⁴ + 11/5 w² t + 5/4 w k (1 + 2 w) + 2 w² e₃ + e₅`, for
`w + δ ≤ 1/4`. -/
theorem formError_le : formError w δ k t e₃ e₅ ≤ 57 / 10 * w ^ 6 + 5 / 4 * (δ * w ^ 4) +
    11 / 5 * (w ^ 2 * t) + 5 / 4 * (w * k * (1 + 2 * w)) + 2 * (w ^ 2 * e₃) + e₅ := by
  have h2 : w ^ 2 ≤ 1 / 16 := by nlinarith
  have a1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hw 6)
  have a2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hw 2) ht)
  have a4 : 0 ≤ δ * w ^ 4 := by positivity
  have a5 : 0 ≤ w ^ 6 := by positivity
  have a6 : 0 ≤ w ^ 2 * t := by positivity
  rw [formError]
  nlinarith only [a1, a2, a4, a5, a6]

include hk hkδ htw

/-- An upper bound for the square of `residualError` by a sum of terms of the kinds that occur in
`totalError`. -/
theorem residual_sq_le : residualError w δ k t ^ 2 ≤ 656 / 100 * w ^ 6 + 7 / 10 * (δ * w ^ 4) +
    186 / 100 * (w ^ 2 * t) + w * k * ((1 + 2 * w) * (w ^ 2 * (128 / 25 + 98 / 25 * δ)) +
      2 * δ * (1 + 2 * w) ^ 2) := by
  have h1 : w ≤ 1 / 4 := by linarith
  have h2 : w ^ 2 ≤ 1 / 16 := by nlinarith
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have ht1 : t ≤ 1 / 64 := htw.trans ((pow_le_pow_left₀ hw h1 3).trans_eq (by norm_num))
  have hw3 : 0 ≤ w ^ 3 := by positivity
  have hwt : 0 ≤ w ^ 2 * t := by positivity
  have hdw : 0 ≤ δ * w ^ 4 := by positivity
  set a := 64 / 25 * w ^ 3 + 49 / 25 * (δ * w ^ 3) + 33 / 25 * (w * t) with ha
  have hle : residualError w δ k t ≤ a + k * (1 + 2 * w) := by
    have b1 := mul_le_mul_of_nonneg_left h2 hw3
    have b2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hδ hw3)
    have b3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hw ht)
    have b5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hw3 (sq_nonneg w))
    have b6 := mul_nonneg hδ hw3
    have b7 := mul_nonneg hw ht
    rw [residualError, ha]
    linarith
  have h0 : 0 ≤ residualError w δ k t := by rw [residualError]; positivity
  refine (pow_le_pow_left₀ h0 hle 2).trans ?_
  -- the square of the terms without the commutator
  have h3 : a ^ 2 ≤ 656 / 100 * w ^ 6 + 7 / 10 * (δ * w ^ 4) + 54 / 100 * (w ^ 2 * t) := by
    have c1 := mul_le_mul_of_nonneg_left h2 hdw
    have c2 := mul_le_mul_of_nonneg_left h2 hwt
    have c4 := mul_le_mul_of_nonneg_left (mul_le_mul hδ4 h2 (sq_nonneg w) (by norm_num)) hdw
    have c5 := mul_le_mul_of_nonneg_left (mul_le_mul hδ4 h2 (sq_nonneg w) (by norm_num)) hwt
    have c7 := mul_le_mul_of_nonneg_left ht1 hwt
    have c8 : 0 ≤ w ^ 6 := by positivity
    rw [ha]
    linarith
  -- the terms linear and quadratic in the commutator
  have h4 : δ * (1 + 2 * w) ≤ 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hwδ (by linarith : 0 ≤ 1 + 2 * w), sq_nonneg w]
  have h5 : k * (1 + 2 * w) * (w * t) ≤ 1 / 2 * (w ^ 2 * t) := by
    calc k * (1 + 2 * w) * (w * t) ≤ 2 * δ * w * (1 + 2 * w) * (w * t) := by gcongr
      _ = 2 * (δ * (1 + 2 * w)) * (w ^ 2 * t) := by ring
      _ ≤ 2 * (1 / 4) * (w ^ 2 * t) := by gcongr
      _ = _ := by ring
  have h6 : k ^ 2 * (1 + 2 * w) ^ 2 ≤ k * (2 * δ * w) * (1 + 2 * w) ^ 2 := by
    rw [sq k]
    gcongr
  have e : (a + k * (1 + 2 * w)) ^ 2 = a ^ 2 + k * (1 + 2 * w) * w ^ 3 * (128 / 25 + 98 / 25 * δ) +
      66 / 25 * (k * (1 + 2 * w) * (w * t)) + k ^ 2 * (1 + 2 * w) ^ 2 := by
    rw [ha]
    ring
  rw [e]
  linarith

omit ht in
/-- `25/2 w² · range ≤ 27/200`. -/
theorem range_le : 25 / 2 * w ^ 2 * range w δ t ≤ 27 / 200 := by
  have h1 : 0 ≤ 1 / 4 - w := by linarith
  have h2 : 2 * δ ≤ 2 * (1 / 4 - w) := by linarith
  have h3 : range w δ t ≤ 2 * (1 / 4 - w) + 11 / 4 * w ^ 2 := by
    have h4 : w ^ 3 ≤ w ^ 2 * (1 / 4) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg w)
    have h5 : w ^ 4 ≤ w ^ 2 * (1 / 16) := by
      rw [show w ^ 4 = w ^ 2 * w ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg w)
    rw [range]
    linarith
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 25 / 2 * w ^ 2)
  have h7 : 0 ≤ (1 / 4 - w) * (w * (11 / 4 * w ^ 2 - 21 / 16 * w + 11 / 64) + 11 / 256) :=
    mul_nonneg h1 (add_nonneg (mul_nonneg hw (by nlinarith [sq_nonneg (w - 21 / 88)]))
      (by norm_num))
  nlinarith only [h6, h7]

/-- The error in the lower bound of the eigenvalues:
`formError + 8/3 residualError² ≤ (1 - 25/2 w² · range)² · totalError`. -/
theorem lower_error_le (he₃ : 0 ≤ e₃) (he₅ : 0 ≤ e₅) :
    formError w δ k t e₃ e₅ + 8 / 3 * residualError w δ k t ^ 2 ≤
      (1 - 25 / 2 * w ^ 2 * range w δ t) ^ 2 * totalError w δ k t e₃ e₅ := by
  have h1 := formError_le (k := k) (e₃ := e₃) (e₅ := e₅) hw hδ hwδ ht
  have h2 := residual_sq_le hw hδ hwδ hk hkδ ht htw
  have h3 := range_le hw hδ hwδ hk hkδ htw
  have h4 : 748 / 1000 ≤ (1 - 25 / 2 * w ^ 2 * range w δ t) ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 865 / 1000)
      (by linarith) 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (by rw [totalError]; positivity))
  rw [totalError]
  have p1 : 0 ≤ w ^ 6 := by positivity
  have p2 : 0 ≤ δ * w ^ 4 := by positivity
  have p3 : 0 ≤ w ^ 2 * t := by positivity
  have p5 : 0 ≤ w ^ 2 * e₃ := by positivity
  -- the terms with the commutator
  have h5 : w * k * w ^ 2 ≤ 2 * (δ * w ^ 4) := by
    calc w * k * w ^ 2 ≤ w * (2 * δ * w) * w ^ 2 := by gcongr
      _ = _ := by ring
  have h6 : 5 / 4 * (1 + 2 * w) + 8 / 3 * ((1 + 2 * w) * (w ^ 2 * (128 / 25 + 98 / 25 * δ)) +
      2 * δ * (1 + 2 * w) ^ 2) ≤ 2992 / 1000 + 43 / 10 * w ^ 2 := by
    have hδ' : δ ≤ 1 / 4 - w := by linarith
    have hw' : 0 ≤ 1 / 4 - w := by linarith
    refine le_trans (b := 5 / 4 * (1 + 2 * w) + 8 / 3 * ((1 + 2 * w) *
      (w ^ 2 * (128 / 25 + 98 / 25 * (1 / 4 - w))) + 2 * (1 / 4 - w) * (1 + 2 * w) ^ 2))
      (by gcongr) ?_
    nlinarith [sq_nonneg (w - 11 / 50), mul_nonneg hw (sq_nonneg (w - 11 / 50)),
      sq_nonneg (w ^ 2 - 1 / 20), mul_nonneg hw hw']
  have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hw hk)
  linarith

omit htw in
/-- The error in the upper bound of the eigenvalues: with `n = 25/16 w²`, the sum of `formError` and
`10/9 · range · (n² / 2 + n⁴ / 16)` is at most `totalError`. -/
theorem upper_error_le (he₃ : 0 ≤ e₃) (he₅ : 0 ≤ e₅) :
    formError w δ k t e₃ e₅ + 10 / 9 * (range w δ t * ((25 / 16 * w ^ 2) ^ 2 / 2 +
      (25 / 16 * w ^ 2) ^ 4 / 16)) ≤
      totalError w δ k t e₃ e₅ := by
  have h1 := formError_le (k := k) (e₃ := e₃) (e₅ := e₅) hw hδ hwδ ht
  have h2 : w ^ 2 ≤ 1 / 16 := by nlinarith
  have h3 : range w δ t ≤ 2 * δ + 5 / 2 * w ^ 2 + t := by
    rw [range]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg w)]
  have h4 : (25 / 16 * w ^ 2) ^ 2 / 2 + (25 / 16 * w ^ 2) ^ 4 / 16 ≤ 13 / 10 * w ^ 4 := by
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg w) h2 2) (pow_nonneg hw 4)
    nlinarith only [h5, pow_nonneg hw 4]
  have h6 := mul_le_mul h3 h4 (by positivity) (by positivity)
  have p1 : 0 ≤ w ^ 6 := by positivity
  have p2 : 0 ≤ δ * w ^ 4 := by positivity
  have p3 : 0 ≤ w ^ 2 * t := by positivity
  have p4 : 0 ≤ w * k := by positivity
  have p5 : 0 ≤ w ^ 2 * e₃ := by positivity
  have h7 := mul_le_mul_of_nonneg_left h2 p3
  have h8 := mul_le_mul_of_nonneg_left (by linarith : w ≤ 1 / 4) p4
  rw [totalError]
  nlinarith only [h1, h6, h7, h8, p1, p2, p3, p4, p5, he₅]

end Scalar

end FourthOrder

end Feshbach

end LGT
