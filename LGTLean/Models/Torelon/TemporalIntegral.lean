/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Torelon.GridAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral over the temporal momentum

For `a, b > 0` and `ρ = √(a b)`

* `∫_{-π}^{π} e^{a e^{iθ} + b e^{-iθ}} dθ = 2 π I_0(2 ρ)`  (`integral_exp_circle`),
* `∫_{-π}^{π} cos θ e^{a e^{iθ} + b e^{-iθ}} dθ = 2 π (a + b) / (2 ρ) I_1(2 ρ)`
  (`integral_cos_mul_exp_circle`).

The exponents with `a ≠ b` arise from a temporal momentum on a contour with an imaginary part. The
integrals are positive although the integrands are complex. Used for the one-loop splitting in
arXiv:2612.00849.
-/

open Finset MeasureTheory
open scoped Nat Interval

namespace LGT.Torelon

/-- The integral of a plane wave with integer frequency over a period. -/
theorem integral_exp_int_mul (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · subst hk
    simp
    ring
  · have hk' : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have h : ∀ θ : ℝ, Complex.exp ((k : ℂ) * θ * Complex.I) =
        Complex.exp ((k * Complex.I) * θ) := fun θ ↦ by congr 1; ring
    simp only [h]
    rw [integral_exp_mul_complex hk', Complex.ofReal_zero, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩

/-- The terms of the double series. -/
private theorem exp_term (a b : ℝ) (k : ℤ) (p : ℕ × ℕ) (θ : ℝ) :
    ((a ^ p.1 / p.1 ! * (b ^ p.2 / p.2 !) : ℝ) : ℂ) *
        Complex.exp (((p.1 : ℤ) - p.2 + k : ℤ) * θ * Complex.I) =
      Complex.exp (k * θ * Complex.I) *
        ((a * Complex.exp (θ * Complex.I)) ^ p.1 / p.1 ! *
          ((b * Complex.exp (-(θ * Complex.I))) ^ p.2 / p.2 !)) := by
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h : Complex.exp (((p.1 : ℤ) - p.2 + k : ℤ) * θ * Complex.I) =
      Complex.exp (k * θ * Complex.I) * (Complex.exp (p.1 * (θ * Complex.I)) *
        Complex.exp (p.2 * -(θ * Complex.I))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  push_cast
  ring

private theorem continuous_exp_term (a b : ℝ) (k : ℤ) (p : ℕ × ℕ) : Continuous fun θ : ℝ ↦
    ((a ^ p.1 / p.1 ! * (b ^ p.2 / p.2 !) : ℝ) : ℂ) *
      Complex.exp (((p.1 : ℤ) - p.2 + k : ℤ) * θ * Complex.I) := by fun_prop

/-- The integral of `e^{i k θ} e^{a e^{iθ} + b e^{-iθ}}` as a double series. -/
theorem hasSum_integral_exp_circle (a b : ℝ) (k : ℤ) :
    HasSum (fun p : ℕ × ℕ ↦ ((a ^ p.1 / p.1 ! * (b ^ p.2 / p.2 !) : ℝ) : ℂ) *
        if (p.1 : ℤ) - p.2 + k = 0 then 2 * Real.pi else 0)
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp (k * θ * Complex.I) *
        Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I)))) := by
  have hsum : Summable fun p : ℕ × ℕ ↦ |a| ^ p.1 / p.1 ! * (|b| ^ p.2 / p.2 !) :=
    (Real.summable_pow_div_factorial |a|).mul_of_nonneg (Real.summable_pow_div_factorial |b|)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -Real.pi) (b := Real.pi) (ι := ℕ × ℕ)
    (F := fun p θ ↦ ((a ^ p.1 / p.1 ! * (b ^ p.2 / p.2 !) : ℝ) : ℂ) *
      Complex.exp (((p.1 : ℤ) - p.2 + k : ℤ) * θ * Complex.I))
    (f := fun θ ↦ Complex.exp (k * θ * Complex.I) *
        Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I))))
    (fun p _ ↦ |a| ^ p.1 / p.1 ! * (|b| ^ p.2 / p.2 !))
    (fun p ↦ (continuous_exp_term a b k p).aestronglyMeasurable)
    (fun p ↦ .of_forall fun θ _ ↦ ?_) (.of_forall fun θ _ ↦ hsum)
    intervalIntegrable_const (.of_forall fun θ _ ↦ ?_)
  · refine h.congr_fun fun p ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul]
  · rw [norm_mul, Complex.norm_real, show (((p.1 : ℤ) - p.2 + k : ℤ) : ℂ) * θ * Complex.I =
      (((p.1 : ℤ) - p.2 + k : ℤ) * θ : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_div, norm_div, norm_pow, norm_pow]
    simp
  · simp only [exp_term]
    rw [Complex.exp_add]
    exact (HasSum.mul_complex (hasSum_exp_moments _).1 (hasSum_exp_moments _).1).mul_left _

/-- `∫ e^{a e^{iθ} + b e^{-iθ}} dθ = 2 π I_0(2 √(a b))`. -/
theorem integral_exp_circle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I))) =
        ((2 * Real.pi * bessel 0 (√(a * b)) : ℝ) : ℂ) := by
  have h := hasSum_integral_exp_circle a b 0
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, one_mul, add_zero] at h
  have hinj : Function.Injective fun r : ℕ ↦ (r, r) := fun r r' h ↦ (Prod.mk.inj h).1
  rw [← hinj.hasSum_iff] at h
  · refine h.unique ?_
    have h1 := (summable_besselTerm (Real.sqrt_nonneg (a * b)) 0).hasSum.mul_left (2 * Real.pi)
    refine (Complex.hasSum_ofReal.mpr h1).congr_fun fun r ↦ ?_
    simp only [Function.comp_apply, sub_self, ite_true, besselTerm, add_zero]
    rw [pow_mul, Real.sq_sqrt (mul_nonneg ha hb), mul_pow]
    push_cast
    ring
  · rintro ⟨m, n⟩ hmn
    rw [ite_eq_right, Complex.ofReal_zero, mul_zero]
    intro h0
    exact hmn ⟨m, by simp only [Prod.mk.injEq, true_and]; omega⟩

/-- `∫ e^{iθ} e^{a e^{iθ} + b e^{-iθ}} dθ = 2 π b / √(a b) I_1(2 √(a b))`. -/
theorem integral_exp_mul_exp_circle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (θ * Complex.I) *
      Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I))) =
        ((2 * Real.pi * (b / √(a * b) * bessel 1 (√(a * b))) : ℝ) : ℂ) := by
  have h := hasSum_integral_exp_circle a b 1
  simp only [Int.cast_one, one_mul] at h
  have hinj : Function.Injective fun r : ℕ ↦ (r, r + 1) := fun r r' h ↦ (Prod.mk.inj h).1
  rw [← hinj.hasSum_iff] at h
  · refine h.unique ?_
    have hab : 0 < a * b := mul_pos ha hb
    have h1 := ((summable_besselTerm (Real.sqrt_nonneg (a * b)) 1).hasSum.mul_left
      (b / √(a * b))).mul_left (2 * Real.pi)
    refine (Complex.hasSum_ofReal.mpr h1).congr_fun fun r ↦ ?_
    have hif : ((r : ℤ) - ((r + 1 : ℕ) : ℤ) + 1 = 0) := by push_cast; ring
    simp only [Function.comp_apply, hif, ite_true, besselTerm]
    rw [pow_succ (√(a * b)), pow_mul, Real.sq_sqrt hab.le, mul_pow]
    have h2 : b / √(a * b) * (a ^ r * b ^ r * √(a * b) / (r ! * (r + 1)!)) =
        a ^ r * (b ^ (r + 1)) / (r ! * (r + 1)!) := by
      have : √(a * b) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
      field_simp
      ring
    rw [h2]
    push_cast
    ring
  · rintro ⟨m, n⟩ hmn
    rw [ite_eq_right, Complex.ofReal_zero, mul_zero]
    intro h0
    exact hmn ⟨m, by simp only [Prod.mk.injEq, true_and]; omega⟩

/-- `∫ cos θ e^{a e^{iθ} + b e^{-iθ}} dθ = 2 π (a + b) / (2 √(a b)) I_1(2 √(a b))`. -/
theorem integral_cos_mul_exp_circle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ : ℂ) *
      Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I))) =
        ((2 * Real.pi * ((a + b) / (2 * √(a * b)) * bessel 1 (√(a * b))) : ℝ) : ℂ) := by
  have h1 := integral_exp_mul_exp_circle ha hb
  have h2 := integral_exp_mul_exp_circle hb ha
  have h3 : ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-(θ * Complex.I)) *
      Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I))) =
        ((2 * Real.pi * (a / √(a * b) * bessel 1 (√(a * b))) : ℝ) : ℂ) := by
    rw [mul_comm b a] at h2
    rw [← h2]
    have := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (fun θ : ℝ ↦ Complex.exp (θ * Complex.I) *
        Complex.exp (b * Complex.exp (θ * Complex.I) + a * Complex.exp (-(θ * Complex.I))))
    rw [neg_neg] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    push_cast
    simp only [neg_mul, neg_neg]
    rw [add_comm ((b : ℂ) * _)]
  have hi (c : ℝ) : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (c * (θ * Complex.I)) *
      Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I))))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hp := hi 1
  have hm := hi (-1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul] at hp hm
  have h4 (θ : ℝ) : (Real.cos θ : ℂ) *
      Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I))) =
      (1 / 2 : ℂ) * (Complex.exp (θ * Complex.I) * Complex.exp (a * Complex.exp (θ * Complex.I) +
        b * Complex.exp (-(θ * Complex.I))) + Complex.exp (-(θ * Complex.I)) *
          Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I)))) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    ring
  simp only [h4]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hp hm, h1, h3]
  push_cast
  ring

end LGT.Torelon
