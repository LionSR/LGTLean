/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.ExponentialWeight

/-!
# Leakage and cutoffs for rates that grow linearly

Let `H` have a self-adjoint closure and change a function `F ≥ 0` of the configurations at the rate
`Σ_j |H_jk| |F_j - F_k| ≤ γ F_k + β`, at most by one in each step (`ManyBody.IsLinearRate`), and let
`U(t) = e^{-itH}`. Define `s(t)` by `tanh (s(t)/2) = e^{-γ |t|} tanh (s₀/2)`
(`ManyBody.weightExponent`). This is the solution of `s' = -γ sinh s` with `s(0) = s₀`, and
`s(t) ≥ 2 e^{-γ |t|} tanh (s₀/2)`. For a state `x` in which `F ≤ ℓ`, the part of `U(t) x` with
`F ≥ Λ` has norm at most
```
exp(s₀ ℓ + β ∫₀^{|t|} sinh s(u) du - s(t) Λ) ‖x‖ ,
```
which for `γ > 0` is `exp(s₀ (ℓ + β/γ) - s(t) (Λ + β/γ)) ‖x‖`. Hence it is at most `ε ‖x‖` if
```
Λ + β/γ ≥ (13/12) e^{γ |t|} (ℓ + β/γ + log (1/ε)) .
```
The cutoff grows exponentially with the time and like the logarithm of `1/ε`. The exponential
growth cannot be avoided under these hypotheses, see `LGTLean/Net/Leakage/PairCreation.lean`. If `F`
is a sum of occupations over a region whose size depends on the time, a smaller cutoff can follow,
because `γ` then depends on the time as well.

For a bounded rate, `γ = 0`, the bound is `(e β |t| / (2 m))^m ‖x‖` for `m = Λ - ℓ > 0`, and
`Λ ≥ ℓ + sinh(1) β |t| + log (1/ε)` suffices.

*Comparison with `ManyBody.IsGeneratedBy.leakage`.* That theorem assumes `H = D + Σ_a T_a` with a
diagonal `D`, a height with values in `ℕ` that a term changes at most by one, and
`χ = Σ_a ‖T_a‖` over the terms that change it. It gives `(χ |t|)^m / m!`. If each `T_a` has at most
one matrix element up and one down in every column, of modulus at most `‖T_a‖ / 2`, then `β = χ`
is possible, and the present bound is smaller for `m ≥ 2` by about the factor
`√(2π m) / 2^m`. In general `ManyBody.IsLinearRate.of_levels` gives only `β = 2 χ`, and then the
present bound is larger by the factor `√(2π m)`, about.

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source.

## Main results

* `ManyBody.IsLinearRate.expWeight_apply_le` — the propagation of the weight
* `ManyBody.IsLinearRate.leakage`, `ManyBody.IsLinearRate.leakage_of_pos`,
  `ManyBody.IsLinearRate.leakage_le_of_cutoff`
* `ManyBody.IsLinearRate.leakage_of_zero`, `ManyBody.IsLinearRate.leakage_rpow`,
  `ManyBody.IsLinearRate.leakage_le_of_cutoff_of_zero` — bounded rates
-/

open Filter Topology LGT
open scoped lp InnerProductSpace ENNReal

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {B : Type*} {π : κ → B} {F : B → ℝ} {a : B → B → ℝ} {γ β : ℝ}
  {U : UnitaryFlow ℓ²(κ, ℂ)}

/-! ### The exponent -/

/-- **The exponent at time `t`**, the solution of `s' = -γ sinh s` with `s(0) = s₀`:
`tanh (s(t) / 2) = e^{-γ |t|} tanh (s₀ / 2)`. -/
def weightExponent (γ s₀ t : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2)) -
    Real.log (1 - Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2))

section Exponent

variable {s₀ : ℝ}

theorem tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos _).le

private theorem exp_mul_tanh_mem (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (t : ℝ) :
    Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2) ∈ Set.Ico (0 : ℝ) 1 := by
  have h1 := tanh_nonneg_of_nonneg (x := s₀ / 2) (by positivity)
  refine ⟨mul_nonneg (Real.exp_pos _).le h1, ?_⟩
  refine (mul_le_of_le_one_left h1 (Real.exp_le_one_iff.mpr ?_)).trans_lt (Real.tanh_lt_one _)
  have := mul_nonneg hγ (abs_nonneg t)
  linarith

private theorem sinh_log_sub_log {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    Real.sinh (Real.log (1 + y) - Real.log (1 - y)) = 1 / (1 - y) - 1 / (1 + y) := by
  have h1 : 0 < 1 + y := by linarith [hy.1]
  have h2 : 0 < 1 - y := by linarith [hy.2]
  rw [Real.sinh_eq, neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  field_simp
  ring

/-- `log (1 + y) - log (1 - y) ≥ 2 y`. -/
private theorem two_mul_le_log_sub_log {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    2 * y ≤ Real.log (1 + y) - Real.log (1 - y) := by
  have h1 := Real.hasSum_log_sub_log_of_abs_lt_one (x := y)
    (by rw [abs_of_nonneg hy.1]; exact hy.2)
  have h2 := h1.summable.sum_le_tsum {0} fun k _ ↦ by have := hy.1; positivity
  rw [h1.tsum_eq] at h2
  simpa using h2

theorem weightExponent_zero (γ s₀ : ℝ) : weightExponent γ s₀ 0 = s₀ := by
  have hc := Real.cosh_pos (s₀ / 2)
  have h1 : 1 + Real.tanh (s₀ / 2) = Real.exp (s₀ / 2) / Real.cosh (s₀ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
    field_simp
  have h2 : 1 - Real.tanh (s₀ / 2) = Real.exp (-(s₀ / 2)) / Real.cosh (s₀ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
    field_simp
  rw [weightExponent, abs_zero, mul_zero, neg_zero, Real.exp_zero, one_mul, h1, h2,
    Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_div (Real.exp_pos _).ne' hc.ne',
    Real.log_exp, Real.log_exp]
  ring

/-- For `γ = 0` the exponent is constant. -/
theorem weightExponent_zero_left (s₀ t : ℝ) : weightExponent 0 s₀ t = s₀ := by
  conv_rhs => rw [← weightExponent_zero 0 s₀]
  rw [weightExponent, weightExponent, zero_mul, zero_mul]

variable (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀)
include hγ hs₀

theorem two_mul_exp_mul_tanh_le_weightExponent (t : ℝ) :
    2 * (Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2)) ≤ weightExponent γ s₀ t :=
  two_mul_le_log_sub_log (exp_mul_tanh_mem hγ hs₀ t)

theorem weightExponent_nonneg (t : ℝ) : 0 ≤ weightExponent γ s₀ t :=
  (mul_nonneg zero_le_two (exp_mul_tanh_mem hγ hs₀ t).1).trans
    (two_mul_exp_mul_tanh_le_weightExponent hγ hs₀ t)

theorem weightExponent_le (t : ℝ) : weightExponent γ s₀ t ≤ s₀ := by
  conv_rhs => rw [← weightExponent_zero γ s₀]
  have h1 := exp_mul_tanh_mem hγ hs₀ t
  have h2 := exp_mul_tanh_mem hγ hs₀ 0
  have h3 : Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2) ≤
      Real.exp (-(γ * |(0 : ℝ)|)) * Real.tanh (s₀ / 2) := by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (tanh_nonneg_of_nonneg (by positivity))
    have := mul_nonneg hγ (abs_nonneg t)
    simpa using this
  exact sub_le_sub (Real.log_le_log (by linarith [h1.1]) (by linarith))
    (Real.log_le_log (by linarith [h2.2]) (by linarith))

theorem continuous_weightExponent : Continuous (weightExponent γ s₀) := by
  refine Continuous.sub (Continuous.log (by fun_prop) fun t ↦ ?_)
    (Continuous.log (by fun_prop) fun t ↦ ?_)
  · have := (exp_mul_tanh_mem hγ hs₀ t).1
    positivity
  · exact (sub_pos.mpr (exp_mul_tanh_mem hγ hs₀ t).2).ne'

/-- The differential equation of the exponent. -/
theorem hasDerivAt_weightExponent {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weightExponent γ s₀) (-(γ * Real.sinh (weightExponent γ s₀ t))) t := by
  have hy := exp_mul_tanh_mem hγ hs₀ t
  have h1 : HasDerivAt (fun t ↦ Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2))
      (-(γ * (Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2)))) t := by
    have h2 : HasDerivAt (fun t ↦ Real.exp (-(γ * |t|))) (Real.exp (-(γ * |t|)) * -(γ * 1)) t := by
      have h3 : HasDerivAt (fun t : ℝ ↦ |t|) 1 t :=
        (hasDerivAt_id t).congr_of_eventuallyEq
          ((lt_mem_nhds ht).mono fun u hu ↦ abs_of_pos hu)
      exact ((h3.const_mul γ).neg).exp
    exact (h2.mul_const _).congr_deriv (by ring)
  rw [weightExponent, sinh_log_sub_log hy]
  refine (((h1.const_add 1).log ?_).sub ((h1.const_sub 1).log ?_)).congr_deriv ?_
  · have := hy.1
    positivity
  · exact (sub_pos.mpr hy.2).ne'
  · have h4 : 1 + Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2) ≠ 0 := by
      have := hy.1
      positivity
    have h5 : 1 - Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2) ≠ 0 := (sub_pos.mpr hy.2).ne'
    generalize Real.exp (-(γ * |t|)) * Real.tanh (s₀ / 2) = y at *
    field_simp
    ring

/-- `∫₀^t sinh s(u) du ≤ |t| sinh s₀`. -/
theorem integral_sinh_weightExponent_le (t : ℝ) :
    ∫ u in 0..|t|, Real.sinh (weightExponent γ s₀ u) ≤ |t| * Real.sinh s₀ := by
  have h1 := intervalIntegral.integral_mono_on (abs_nonneg t)
    (μ := MeasureTheory.volume)
    ((Real.continuous_sinh.comp (continuous_weightExponent hγ hs₀)).intervalIntegrable 0 |t|)
    (continuous_const.intervalIntegrable 0 |t|)
    fun u _ ↦ Real.sinh_le_sinh.mpr (weightExponent_le hγ hs₀ u)
  simpa using h1

/-- `γ ∫₀^t sinh s(u) du = s₀ - s(t)`. -/
theorem mul_integral_sinh_weightExponent (t : ℝ) :
    γ * ∫ u in 0..|t|, Real.sinh (weightExponent γ s₀ u) = s₀ - weightExponent γ s₀ t := by
  have hc := continuous_weightExponent hγ hs₀
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (abs_nonneg t)
    hc.continuousOn (fun u hu ↦ hasDerivAt_weightExponent hγ hs₀ hu.1)
    ((((Real.continuous_sinh.comp hc).const_mul γ).neg).intervalIntegrable 0 |t|)
  have h2 : weightExponent γ s₀ |t| = weightExponent γ s₀ t := by
    rw [weightExponent, weightExponent, abs_abs]
  rw [weightExponent_zero, h2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at h1
  linarith

end Exponent

/-! ### Weights and cutoffs -/

/-- Chebyshev's inequality for the exponential weight. -/
theorem ofReal_norm_sq_sub_starProjection_le {κ : Type*} {s : ℝ} (hs : 0 ≤ s) {F : κ → ℝ} {Λ : ℝ}
    {P : κ → Prop} (hP : ∀ k, ¬P k → Λ ≤ F k) (x : ℓ²(κ, ℂ)) :
    ENNReal.ofReal (‖x - (cutoffSpace P).starProjection x‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp (-(2 * s * Λ))) * expWeight s F x := by
  classical
  have h1 := LGT.FluxTail.hasSum_norm_sq (x - (cutoffSpace P).starProjection x)
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h1.summable, expWeight,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, lp.coeFn_sub, Pi.sub_apply,
    starProjection_cutoffSpace_apply, ← mul_assoc, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal ?_
  split_ifs with hk
  · rw [sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  · rw [sub_zero]
    refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
    nlinarith [mul_nonneg hs (sub_nonneg.mpr (hP k hk))]

/-- The weight of a state in which `F` is bounded. -/
theorem expWeight_le_of_mem_cutoffSpace {κ : Type*} {s : ℝ} (hs : 0 ≤ s) {F : κ → ℝ} {ℓ : ℝ}
    {x : ℓ²(κ, ℂ)} (hx : x ∈ cutoffSpace fun k ↦ F k ≤ ℓ) :
    expWeight s F x ≤ ENNReal.ofReal (Real.exp (2 * s * ℓ) * ‖x‖ ^ 2) := by
  have h1 := LGT.FluxTail.hasSum_norm_sq x
  rw [← h1.tsum_eq, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (h1.summable.mul_left _), expWeight]
  refine tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases hk : F k ≤ ℓ
  · gcongr
  · rw [hx k hk, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]

theorem twelve_div_thirteen_le_two_mul_tanh : 12 / 13 ≤ 2 * Real.tanh (1 / 2) := by
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h4 := Real.exp_pos (-(1 / 2) : ℝ)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
    ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
  have h5 : 19 * Real.exp (-(1 / 2) : ℝ) ≤ 7 * Real.exp (1 / 2) := by
    nlinarith [mul_pos h4 h4]
  linarith

/-! ### The propagation of the weight with the optimal exponent -/

section Leakage

variable (h : IsLinearRate b H π F a γ β) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hU : IsGeneratedBy b U H)
  (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
include h hγ hβ hU hH hs₀

/-- **Propagation of an exponential weight.** If the rate of change of `F` under `H` is at most
`γ F + β`, then
`‖e^{s(t) F} U(t) x‖ ≤ exp(β ∫₀^{|t|} sinh s(u) du) ‖e^{s₀ F} x‖` for all states `x` and all times
`t`, with `tanh (s(t) / 2) = e^{-γ |t|} tanh (s₀ / 2)`. -/
theorem IsLinearRate.expWeight_apply_le (t : ℝ) (x : ℓ²(κ, ℂ)) :
    expWeight (weightExponent γ s₀ t) (fun k ↦ F (π k)) (U t x) ≤
      ENNReal.ofReal (Real.exp (2 * (β * ∫ u in 0..|t|, Real.sinh (weightExponent γ s₀ u)))) *
        expWeight s₀ (fun k ↦ F (π k)) x := by
  have hc := continuous_weightExponent hγ hs₀
  have hc' := Real.continuous_sinh.comp hc
  have hI : ∀ u, HasDerivAt (fun T ↦ β * ∫ u in 0..T, Real.sinh (weightExponent γ s₀ u))
      (β * Real.sinh (weightExponent γ s₀ u)) u := fun u ↦
    (hc'.integral_hasStrictDerivAt 0 u).hasDerivAt.const_mul β
  have h1 := h.expWeight_le hγ hβ hU hH (abs_nonneg t) hc.continuousOn
    (continuous_iff_continuousAt.mpr fun u ↦ (hI u).continuousAt).continuousOn
    (fun u _ ↦ weightExponent_nonneg hγ hs₀ u)
    (fun u hu ↦ hasDerivAt_weightExponent hγ hs₀ hu.1) (fun _ _ ↦ le_rfl) (fun u _ ↦ hI u)
    (fun _ _ ↦ le_rfl) (σ := SignType.sign t) (by
      rcases lt_trichotomy t 0 with ht | rfl | ht <;> simp [*]) x
  rw [sign_mul_abs, weightExponent_zero, intervalIntegral.integral_same, mul_zero, sub_zero] at h1
  rwa [weightExponent, abs_abs] at h1

variable {ℓ Λ : ℝ} {x : ℓ²(κ, ℂ)} (hx : x ∈ cutoffSpace fun k ↦ F (π k) ≤ ℓ) {P : κ → Prop}
  (hP : ∀ k, ¬P k → Λ ≤ F (π k))
include hx hP

/-- **Leakage for a rate that grows linearly.** If `F ≤ ℓ` in the state `x`, and
`F ≥ Λ` in every configuration that does not satisfy `P`, then the part of `U(t) x` in these
configurations has norm at most `exp(s₀ ℓ + β ∫₀^{|t|} sinh s(u) du - s(t) Λ) ‖x‖`. -/
theorem IsLinearRate.leakage (t : ℝ) :
    ‖U t x - (cutoffSpace P).starProjection (U t x)‖ ≤
      Real.exp (s₀ * ℓ + β * (∫ u in 0..|t|, Real.sinh (weightExponent γ s₀ u)) -
        weightExponent γ s₀ t * Λ) * ‖x‖ := by
  have h1 := (ofReal_norm_sq_sub_starProjection_le (weightExponent_nonneg hγ hs₀ t)
    hP (U t x)).trans (mul_le_mul_right
      ((h.expWeight_apply_le hγ hβ hU hH hs₀ t x).trans (mul_le_mul_right
        (expWeight_le_of_mem_cutoffSpace hs₀ hx) _)) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_assoc, ← mul_assoc, ← Real.exp_add,
    ← Real.exp_add] at h1
  refine le_of_sq_le_sq (h1.trans_eq ?_) (by positivity)
  rw [mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- The leakage with the exponent estimated for short times; for `γ = 0`, a bounded rate, nothing
is lost and `weightExponent 0 s₀ t = s₀`. -/
theorem IsLinearRate.leakage_le_of_time (t : ℝ) :
    ‖U t x - (cutoffSpace P).starProjection (U t x)‖ ≤
      Real.exp (s₀ * ℓ + β * (|t| * Real.sinh s₀) - weightExponent γ s₀ t * Λ) * ‖x‖ := by
  refine (h.leakage hγ hβ hU hH hs₀ hx hP t).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  linarith [mul_le_mul_of_nonneg_left (integral_sinh_weightExponent_le hγ hs₀ t) hβ]

/-- **Leakage for `γ > 0`**: the bound is `exp(s₀ (ℓ + β/γ) - s(t) (Λ + β/γ)) ‖x‖`. -/
theorem IsLinearRate.leakage_of_pos (hγ' : 0 < γ) (t : ℝ) :
    ‖U t x - (cutoffSpace P).starProjection (U t x)‖ ≤
      Real.exp (s₀ * (ℓ + β / γ) - weightExponent γ s₀ t * (Λ + β / γ)) * ‖x‖ := by
  refine (h.leakage hγ hβ hU hH hs₀ hx hP t).trans_eq ?_
  have h1 := mul_integral_sinh_weightExponent hγ hs₀ t
  have h2 : β * (∫ u in 0..|t|, Real.sinh (weightExponent γ s₀ u)) =
      β / γ * (s₀ - weightExponent γ s₀ t) := by
    rw [← h1]
    field_simp
  rw [h2]
  congr 2
  ring

omit hs₀ in
/-- **The cutoff that suffices**, for `γ > 0`: if
`Λ + β/γ ≥ (13/12) e^{γ |t|} (ℓ + β/γ + log (1/ε))`, then the leakage at time `t` is at most
`ε ‖x‖`. -/
theorem IsLinearRate.leakage_le_of_cutoff (hγ' : 0 < γ) {ε : ℝ} (hε : 0 < ε) (hΛ0 : 0 ≤ Λ) {t : ℝ}
    (hΛ : 13 / 12 * Real.exp (γ * |t|) * (ℓ + β / γ + Real.log (1 / ε)) ≤ Λ + β / γ) :
    ‖U t x - (cutoffSpace P).starProjection (U t x)‖ ≤ ε * ‖x‖ := by
  refine (h.leakage_of_pos hγ hβ hU hH zero_le_one hx hP hγ' t).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← Real.le_log_iff_exp_le hε, one_mul]
  have h1 := two_mul_exp_mul_tanh_le_weightExponent hγ zero_le_one t
  have h2 : 12 / 13 * Real.exp (-(γ * |t|)) ≤ weightExponent γ 1 t := by
    have := mul_le_mul_of_nonneg_left twelve_div_thirteen_le_two_mul_tanh
      (Real.exp_pos (-(γ * |t|))).le
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg hΛ0 (div_nonneg hβ hγ))
  have h4 := mul_le_mul_of_nonneg_left hΛ
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 13) (Real.exp_pos (-(γ * |t|))).le)
  have h5 : Real.exp (-(γ * |t|)) * Real.exp (γ * |t|) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h6 : 12 / 13 * Real.exp (-(γ * |t|)) *
      (13 / 12 * Real.exp (γ * |t|) * (ℓ + β / γ + Real.log (1 / ε))) =
        ℓ + β / γ + Real.log (1 / ε) := by
    linear_combination (ℓ + β / γ + Real.log (1 / ε)) * h5
  rw [h6] at h4
  rw [one_div, Real.log_inv] at h4
  linarith

end Leakage

section Bounded

variable (h : IsLinearRate b H π F a 0 β) (hβ : 0 ≤ β) (hU : IsGeneratedBy b U H)
  (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure) {ℓ Λ : ℝ} {x : ℓ²(κ, ℂ)}
  (hx : x ∈ cutoffSpace fun k ↦ F (π k) ≤ ℓ) {P : κ → Prop} (hP : ∀ k, ¬P k → Λ ≤ F (π k))
include h hβ hU hH hx hP

/-- **Leakage for a bounded rate**, `γ = 0`: for every `s ≥ 0` the bound is
`exp(β |t| sinh s - s (Λ - ℓ)) ‖x‖`. -/
theorem IsLinearRate.leakage_of_zero {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    ‖U t x - (cutoffSpace P).starProjection (U t x)‖ ≤
      Real.exp (β * |t| * Real.sinh s - s * (Λ - ℓ)) * ‖x‖ := by
  refine (h.leakage_le_of_time le_rfl hβ hU hH hs hx hP t).trans_eq ?_
  rw [weightExponent_zero_left]
  congr 2
  ring

/-- **Leakage for a bounded rate, with the power of the distance**: with `m = Λ - ℓ > 0` the bound
is `(e β |t| / (2 m))^m ‖x‖`. -/
theorem IsLinearRate.leakage_rpow (hm : ℓ < Λ) (t : ℝ) :
    ‖U t x - (cutoffSpace P).starProjection (U t x)‖ ≤
      (Real.exp 1 * (β * |t|) / (2 * (Λ - ℓ))) ^ (Λ - ℓ) * ‖x‖ := by
  set m := Λ - ℓ with hmdef
  have hm0 : 0 < m := sub_pos.mpr hm
  have key := fun s hs ↦ h.leakage_of_zero hβ hU hH hx hP (s := s) hs t
  obtain ⟨c, hc⟩ : ∃ c, c = β * |t| := ⟨_, rfl⟩
  simp only [← hc] at key ⊢
  rcases (hc ▸ mul_nonneg hβ (abs_nonneg t) : 0 ≤ c).eq_or_lt with h0 | h0
  · -- nothing moves
    have h0' : c = 0 := h0.symm
    rw [h0', mul_zero, zero_div, Real.zero_rpow hm0.ne', zero_mul]
    have h1 : Tendsto (fun s ↦ Real.exp (c * Real.sinh s - s * m) * ‖x‖) atTop (𝓝 0) := by
      have h2 : Tendsto (fun s : ℝ ↦ Real.exp (-(s * m))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hm0)
      simpa [h0'] using h2.mul_const ‖x‖
    exact ge_of_tendsto h1 ((eventually_ge_atTop 0).mono key)
  rcases le_total c (2 * m) with h1 | h1
  · have h2 : 0 < 2 * m / c := by positivity
    refine (key (Real.log (2 * m / c)) (Real.log_nonneg ((one_le_div h0).mpr h1))).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h3 : c * Real.sinh (Real.log (2 * m / c)) ≤ m := by
      have h4 : Real.sinh (Real.log (2 * m / c)) ≤ 2 * m / c / 2 := by
        rw [Real.sinh_eq, Real.exp_log h2]
        linarith [Real.exp_pos (-Real.log (2 * m / c))]
      refine (mul_le_mul_of_nonneg_left h4 h0.le).trans_eq ?_
      field_simp
    have h5 : Real.exp 1 * c / (2 * m) = Real.exp (1 - Real.log (2 * m / c)) := by
      rw [Real.exp_sub, Real.exp_log h2]
      field_simp
    rw [h5, ← Real.exp_mul, Real.exp_le_exp]
    linarith
  · have h2 := key 0 le_rfl
    rw [Real.sinh_zero, mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul] at h2
    refine h2.trans ?_
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow ?_ hm0.le)
    rw [one_le_div (by positivity)]
    exact h1.trans (le_mul_of_one_le_left h0.le (Real.one_le_exp zero_le_one))

/-- **The cutoff that suffices for a bounded rate**: `Λ ≥ ℓ + 1.18 β |t| + log (1/ε)`. -/
theorem IsLinearRate.leakage_le_of_cutoff_of_zero {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (hΛ : ℓ + Real.sinh 1 * β * |t| + Real.log (1 / ε) ≤ Λ) :
    ‖U t x - (cutoffSpace P).starProjection (U t x)‖ ≤ ε * ‖x‖ := by
  refine (h.leakage_of_zero hβ hU hH hx hP zero_le_one t).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← Real.le_log_iff_exp_le hε]
  rw [one_div, Real.log_inv] at hΛ
  linarith

end Bounded

end ManyBody
