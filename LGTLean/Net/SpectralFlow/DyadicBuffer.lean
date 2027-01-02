/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.DyadicWidth

/-!
# The separations needed in a dyadic hierarchy

Put `p = adaptiveIndex L = ⌊log (1 + L)⌋ + 1`. Suppose that correlations at distance `r` in a system
of linear size `L` are bounded by

    A L ^ 2 exp (-(a / p) r ^ (p / (p + 1))),    A ≤ e^K p ^ k,

with `a > 0` and `K ≥ 0`. At level `n` of a dyadic hierarchy of symmetries the correlation error has
to be at most `dyadicError n = exp (-2 ^ (n + 1) / 20) / 25`. We show that the distance

    joinRadius K a k L n = ⌈ℓ (K + log 25 + (k + 2) (1 + log (1 + L)) + 2 ^ n / 10)⌉,
    ℓ = (e / a) (1 + log (1 + L)),

suffices, provided that it is at most `L`. The index `p` is the same for all levels, and the term
growing like `2 ^ n` has a coefficient independent of `K`.

## Main definitions

* `ManyBody.SpectralFlow.joinScale`: the length `ℓ`.
* `ManyBody.SpectralFlow.joinLog`: the part of the second factor that does not depend on `n`.
* `ManyBody.SpectralFlow.joinRadius`: the distance at level `n`.

## Main results

* `ManyBody.SpectralFlow.joinRadius_spec`: the error bound at this distance.
-/

open SpectralFilter

noncomputable section

namespace ManyBody.SpectralFlow

variable {L k n r : ℕ} {A K a : ℝ}

/-- The length `(e / a) (1 + log (1 + L))`, the inverse decay rate at the index adapted to `L`. -/
def joinScale (a : ℝ) (L : ℕ) := Real.exp 1 / a * logScale L

theorem joinScale_pos (ha : 0 < a) (L : ℕ) : 0 < joinScale a L :=
  mul_pos (div_pos (Real.exp_pos _) ha) (logScale_pos (Nat.cast_nonneg _))

/-- The number `K + log 25 + (k + 2) (1 + log (1 + L))`. It accounts for the prefactor `e^K p ^ k`,
the factor `1 / 25` in the allowed error and the factor `L ^ 2`. -/
def joinLog (K : ℝ) (k L : ℕ) := K + Real.log 25 + (k + 2 : ℝ) * logScale L

theorem joinLog_nonneg (hK : 0 ≤ K) (k L : ℕ) : 0 ≤ joinLog K k L := by
  have := logScale_pos (Nat.cast_nonneg L)
  have := Real.log_pos (by norm_num : (1 : ℝ) < 25)
  unfold joinLog
  positivity

/-- The separation of the two halves at level `n` of the hierarchy, as defined in the module
docstring. -/
def joinRadius (K a : ℝ) (k L n : ℕ) :=
  ⌈joinScale a L * (joinLog K k L + 2 ^ n / 10)⌉₊

/-- The separation at level `n` is at most `R + S 2 ^ n` with
`R = 1 + joinScale a L * joinLog K k L` and `S = joinScale a L / 10`. -/
theorem joinRadius_le (hK : 0 ≤ K) (ha : 0 < a) (k L n : ℕ) :
    (joinRadius K a k L n : ℝ) ≤ 1 + joinScale a L * joinLog K k L +
      joinScale a L / 10 * 2 ^ n := by
  have := joinScale_pos ha L
  have := joinLog_nonneg hK k L
  unfold joinRadius
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by ring)

private theorem join_lower (hK : 0 ≤ K) (ha : 0 < a) (hr : joinRadius K a k L n ≤ r)
    (hr' : r ≤ L) :
    joinLog K k L + 2 ^ n / 10 ≤
      a / adaptiveIndex L * (r : ℝ) ^ kernelExponent (adaptiveIndex L) := by
  let p := adaptiveIndex L
  let B := joinLog K k L + 2 ^ n / 10
  have h0 := joinLog_nonneg hK k L
  have hp : 0 < (p : ℝ) := by exact_mod_cast adaptiveIndex_pos L
  have h1 : joinScale a L * B ≤ r := Nat.ceil_le.1 hr
  have h2 := rpow_adaptiveIndex_of_le (Nat.cast_nonneg r) (Nat.cast_le.2 hr')
  have h3 := adaptiveIndex_le (Nat.cast_nonneg L)
  have h4 : Real.exp 1 / a * p * B ≤ Real.exp 1 * (r : ℝ) ^ kernelExponent p := by
    refine le_trans ?_ (h1.trans h2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
      (by unfold B; positivity)
  change B ≤ a / p * (r : ℝ) ^ kernelExponent p
  field_simp at h4 ⊢
  linarith

private theorem join_log (hK : 0 ≤ K) (ha : 0 < a) (hL : 0 < L)
    (hr : joinRadius K a k L n ≤ r) (hr' : r ≤ L) :
    K + k * logScale L + 2 * Real.log L -
      a / adaptiveIndex L * (r : ℝ) ^ kernelExponent (adaptiveIndex L) ≤
    -Real.log 25 - (2 : ℝ) ^ (n + 1) / 20 := by
  have h1 := join_lower hK ha hr hr'
  have h2 : Real.log L ≤ logScale L := (Real.log_le_log (by positivity)
    (le_add_of_nonneg_left zero_le_one)).trans (le_add_of_nonneg_left zero_le_one)
  unfold joinLog at h1
  rw [pow_succ]
  linarith

/-- Let `K ≥ 0`, `a > 0`, `L > 0`, `p = adaptiveIndex L`, `A ≤ e^K p ^ k` and
`r = joinRadius K a k L n ≤ L`. Then `A L ^ 2 exp (-(a / p) r ^ (p / (p + 1))) ≤ dyadicError n`. -/
theorem joinRadius_spec (hK : 0 ≤ K) (ha : 0 < a) (hL : 0 < L)
    (hA : A ≤ Real.exp K * (adaptiveIndex L : ℝ) ^ k) (hr : joinRadius K a k L n ≤ L) :
    A * L ^ 2 * Real.exp (-(a / adaptiveIndex L *
      (joinRadius K a k L n : ℝ) ^ kernelExponent (adaptiveIndex L))) ≤ dyadicError n := by
  have h0 : (adaptiveIndex L : ℝ) ≤ Real.exp (logScale L) :=
    (adaptiveIndex_le (Nat.cast_nonneg L)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have he := hA.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h0 k) (Real.exp_pos _).le)
  rw [← Real.exp_natCast_mul, ← Real.exp_add] at he
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity)) (Real.exp_pos _).le).trans ?_
  have h1 : (L : ℝ) ^ 2 = Real.exp (2 * Real.log L) := by
    rw [two_mul, Real.exp_add, Real.exp_log (by positivity), sq]
  have h2 : (1 : ℝ) / 25 = Real.exp (-Real.log 25) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [dyadicError, h1, h2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact join_log hK ha hL le_rfl hr

end ManyBody.SpectralFlow

end
