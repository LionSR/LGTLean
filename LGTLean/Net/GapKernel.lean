/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The extremal kernel of the commutator equation

The odd function
```
G(t) = (sin t / 2) ∫₀^∞ e^{-|t| u} tanh (π u / 2) du
```
on the real line is integrable, with
```
∫ |G(t)| dt = π / 2,        ∫ G(t) e^{i t x} dt = i / x    for |x| ≥ 1.
```
It is the kernel of Sz.-Nagy. For a generator `N` with the evolution `τ_t` and a gap `Δ`, the
average `-i ∫ G(Δ t) τ_t(X) dt` divides the matrix elements of `X` between two spectral points of
`N` by their difference, and its norm is at most `π / (2 Δ)` times that of `X`; no other kernel
gives a smaller constant.

The values of the two integrals come from the same formula. By Fubini's theorem the first one is
`∫₀^∞ tanh (π u / 2) coth (π u / 2) / (1 + u²) du`, and the second one is a telescoping sum by the
expansion of `tanh` in partial fractions.

This file is analysis on the real line and belongs in QICLean.

Source: B. Sz.-Nagy, *Über gewisse Extremalfragen bei transformierten trigonometrischen
Entwicklungen II*, Ber. Math.-Phys. Kl. Sächs. Akad. Wiss. Leipzig 91 (1939); for the use in the
commutator equation, Bhatia, Davis and McIntosh, Linear Algebra Appl. 52 (1983) 45, and Bhatia,
*Matrix Analysis*, section VII.2. The formula with `tanh` and the proof are not taken from these
sources.

## Main definitions

* `LGT.GapKernel.kernel` — the function `G`.

## Main results

* `LGT.GapKernel.integrable_kernel`, `LGT.GapKernel.integral_abs_kernel`.
* `LGT.GapKernel.integral_kernel_mul_exp`.
* `LGT.GapKernel.integral_abs_kernel_mul`, `LGT.GapKernel.integral_kernel_mul_mul_exp` — the kernel
  `G(Δ t)` for a gap `Δ`.
-/

namespace LGT

namespace GapKernel

open MeasureTheory Set Real Filter Topology

/-! ### The function `tanh (π u / 2)` -/

/-- The function `tanh (π u / 2) = (1 - e^{-π u}) / (1 + e^{-π u})`. -/
private noncomputable def damp (u : ℝ) : ℝ := (1 - exp (-(π * u))) / (1 + exp (-(π * u)))

private theorem continuous_damp : Continuous damp := by
  have h1 : Continuous fun u : ℝ ↦ 1 - exp (-(π * u)) := by fun_prop
  have h2 : Continuous fun u : ℝ ↦ 1 + exp (-(π * u)) := by fun_prop
  exact h1.div h2 fun u ↦ (by positivity : (0 : ℝ) < 1 + exp (-(π * u))).ne'

private theorem damp_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ damp u := by
  have h : exp (-(π * u)) ≤ 1 := exp_le_one_iff.mpr (by have := pi_pos; nlinarith)
  exact div_nonneg (by linarith) (by positivity)

private theorem damp_le_one (u : ℝ) : damp u ≤ 1 := by
  rw [damp, div_le_one (by positivity)]
  linarith [exp_pos (-(π * u))]

/-- The expansion of `coth` in partial fractions. -/
private theorem hasSum_coth {v : ℝ} (hv : 0 < v) :
    HasSum (fun n : ℕ ↦ 2 * v / (v ^ 2 + (n + 1) ^ 2))
      (π * ((1 + exp (-(2 * π * v))) / (1 - exp (-(2 * π * v)))) - 1 / v) := by
  have hz : ((v : ℂ) * Complex.I) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    exact hv.ne (by simpa using this)
  have h1 := (summable_cotTerm hz).hasSum
  have h2 := cot_series_rep' hz
  have h3 : ∀ n : ℕ, cotTerm ((v : ℂ) * Complex.I) n =
      (((2 * v / (v ^ 2 + (n + 1) ^ 2) : ℝ)) : ℂ) * -Complex.I := by
    intro n
    have h4 : ((v : ℂ) ^ 2 + (n + 1) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < v ^ 2 + (n + 1) ^ 2 := by positivity
      exact_mod_cast this.ne'
    have h5 : ((v : ℂ) * Complex.I - (n + 1)) * ((v : ℂ) * Complex.I + (n + 1)) =
        -((v : ℂ) ^ 2 + (n + 1) ^ 2) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    have h6 := mul_ne_zero_iff.mp (h5 ▸ neg_ne_zero.mpr h4)
    rw [cotTerm, one_div_add_one_div h6.1 h6.2, h5]
    push_cast
    field_simp
    ring
  have h7 : Complex.cot (π * ((v : ℂ) * Complex.I)) =
      (((1 + exp (-(2 * π * v))) / (1 - exp (-(2 * π * v))) : ℝ) : ℂ) * -Complex.I := by
    rw [Complex.cot_eq_exp_ratio]
    have h8 : 2 * Complex.I * (π * ((v : ℂ) * Complex.I)) = ((-(2 * π * v) : ℝ) : ℂ) := by
      push_cast
      linear_combination (2 * π * v : ℂ) * Complex.I_mul_I
    have h9 : (1 - Complex.exp (-(2 * π * v) : ℝ)) ≠ 0 := by
      have : exp (-(2 * π * v)) < 1 := exp_lt_one_iff.mpr (by have := pi_pos; nlinarith)
      rw [← Complex.ofReal_exp]
      exact_mod_cast (by linarith : (0 : ℝ) < 1 - exp (-(2 * π * v))).ne'
    rw [h8]
    push_cast
    push_cast at h9
    field_simp
    rw [Complex.I_sq]
    ring
  have h10 : 1 / ((v : ℂ) * Complex.I) = ((1 / v : ℝ) : ℂ) * -Complex.I := by
    have : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    push_cast
    field_simp
    rw [Complex.I_sq, neg_neg]
  have h11 : ∑' n : ℕ, cotTerm ((v : ℂ) * Complex.I) n =
      ((π * ((1 + exp (-(2 * π * v))) / (1 - exp (-(2 * π * v)))) - 1 / v : ℝ) : ℂ) *
        -Complex.I := by
    simp only [cotTerm]
    rw [← h2, h7, h10]
    push_cast
    ring
  rw [h11] at h1
  simp only [h3] at h1
  have h12 := h1.mul_right Complex.I
  have h13 : ∀ z : ℂ, z * -Complex.I * Complex.I = z := fun z ↦ by
    rw [mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
  simp only [h13] at h12
  exact_mod_cast h12

/-- The expansion of `tanh (π u / 2)` in partial fractions. -/
private theorem hasSum_damp {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ ↦ 4 / π * (u / (u ^ 2 + (2 * n + 1) ^ 2))) (damp u) := by
  have h1 := hasSum_coth hu
  have h2 := hasSum_coth (half_pos hu)
  set a : ℕ → ℝ := fun n ↦ 2 * u / (u ^ 2 + (n + 1) ^ 2) with ha
  have hs : Summable fun n ↦ a (2 * n) := h1.summable.comp_injective fun m n h ↦ by simpa using h
  have h3 : HasSum (fun n ↦ a (2 * n + 1))
      ((π * ((1 + exp (-(2 * π * (u / 2)))) / (1 - exp (-(2 * π * (u / 2))))) - 1 / (u / 2)) /
        2) := by
    refine (h2.div_const 2).congr_fun fun n ↦ ?_
    rw [ha]
    push_cast
    field_simp
    ring
  have h4 := (hs.hasSum.even_add_odd h3).unique h1
  have h5 := (hs.hasSum.mul_left (2 / π))
  have h6 : 2 / π * ∑' n, a (2 * n) = damp u := by
    rw [eq_sub_of_add_eq h4, damp]
    have e1 : exp (-(2 * π * (u / 2))) = exp (-(π * u)) := by congr 1; ring
    have e2 : exp (-(2 * π * u)) = exp (-(π * u)) ^ 2 := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [e1, e2]
    have h7 : exp (-(π * u)) < 1 := exp_lt_one_iff.mpr (by have := pi_pos; nlinarith)
    have h8 := exp_pos (-(π * u))
    set y := exp (-(π * u))
    have h9 : 1 - y ≠ 0 := by linarith
    have h10 : 1 + y ≠ 0 := by linarith
    have h11 : 1 - y ^ 2 ≠ 0 := by
      rw [show 1 - y ^ 2 = (1 - y) * (1 + y) by ring]
      exact mul_ne_zero h9 h10
    have h12 := pi_ne_zero
    rw [show 1 - y ^ 2 = (1 - y) * (1 + y) by ring]
    field_simp
    ring
  rw [h6] at h5
  refine h5.congr_fun fun n ↦ ?_
  rw [ha]
  push_cast
  ring

/-! ### Integrals of elementary functions -/

/-- `∫₀^∞ |sin t| e^{-t u} dt = coth (π u / 2) / (1 + u²)`. -/
private theorem integral_abs_sin {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t ↦ |sin t| * exp (-(t * u))) (Ioi 0) ∧
      (∫ t in Ioi 0, |sin t| * exp (-(t * u))) * damp u = (1 + u ^ 2)⁻¹ := by
  set f : ℝ → ℝ := fun t ↦ |sin t| * exp (-(t * u)) with hf
  have hfc : Continuous f := by fun_prop
  have hi : IntegrableOn f (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ exp (-u * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0
    refine h1.mono' hfc.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [hf, Real.norm_of_nonneg (by positivity), show -u * t = -(t * u) by ring]
    exact mul_le_of_le_one_left (exp_pos _).le (abs_sin_le_one t)
  refine ⟨hi, ?_⟩
  have hs : Ioi (0 : ℝ) = Ioc 0 π ∪ Ioi π := (Ioc_union_Ioi_eq_Ioi pi_pos.le).symm
  have h1 : ∫ t in Ioi π, f t = exp (-(π * u)) * ∫ t in Ioi 0, f t := by
    rw [← (measurePreserving_add_right volume π).setIntegral_preimage_emb
      (measurableEmbedding_addRight π) f (Ioi π), Set.preimage_add_const_Ioi, sub_self,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [hf]
    rw [sin_add_pi, abs_neg, show -((t + π) * u) = -(π * u) + -(t * u) by ring, exp_add]
    ring
  have h2 : ∫ t in Ioc 0 π, f t = (1 + exp (-(π * u))) / (1 + u ^ 2) := by
    rw [← intervalIntegral.integral_of_le pi_pos.le]
    have hd : ∀ t : ℝ, HasDerivAt (fun t ↦ -(exp (-(t * u)) * (u * sin t + cos t)) / (1 + u ^ 2))
        (sin t * exp (-(t * u))) t := fun t ↦ by
      have e1 : HasDerivAt (fun t : ℝ ↦ exp (-(t * u))) (exp (-(t * u)) * -(1 * u)) t :=
        ((hasDerivAt_id t).mul_const u).neg.exp
      have e2 : HasDerivAt (fun t : ℝ ↦ u * sin t + cos t) (u * cos t + -sin t) t :=
        ((hasDerivAt_sin t).const_mul u).add (hasDerivAt_cos t)
      refine ((e1.mul e2).neg.div_const (1 + u ^ 2)).congr_deriv ?_
      have : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have h3 : ∫ t in (0 : ℝ)..π, f t = ∫ t in (0 : ℝ)..π, sin t * exp (-(t * u)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le pi_pos.le] at ht
      simp only [hf]
      rw [abs_of_nonneg (sin_nonneg_of_mem_Icc ht)]
    rw [h3, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  have h3 : ∫ t in Ioi 0, f t = (1 + exp (-(π * u))) / (1 + u ^ 2) +
      exp (-(π * u)) * ∫ t in Ioi 0, f t := by
    rw [← h1, ← h2]
    conv_lhs => rw [hs]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set (hs ▸ subset_union_left)) (hi.mono_set (hs ▸ subset_union_right))
  have h7 : exp (-(π * u)) < 1 := exp_lt_one_iff.mpr (by have := pi_pos; nlinarith)
  have h8 := exp_pos (-(π * u))
  rw [damp]
  set y := exp (-(π * u))
  set I := ∫ t in Ioi 0, f t
  have h9 : I * (1 - y) = (1 + y) / (1 + u ^ 2) := by linarith
  have h10 : 1 + y ≠ 0 := by linarith
  rw [← mul_div_assoc, h9]
  field_simp

/-- `∫₀^∞ cos (a t) e^{-t u} dt = u / (u² + a²)`. -/
private theorem integral_cos {u : ℝ} (hu : 0 < u) (a : ℝ) :
    IntegrableOn (fun t ↦ cos (a * t) * exp (-(t * u))) (Ioi 0) ∧
      ∫ t in Ioi 0, cos (a * t) * exp (-(t * u)) = u / (u ^ 2 + a ^ 2) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ exp (-u * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0
  have hi : IntegrableOn (fun t ↦ cos (a * t) * exp (-(t * u))) (Ioi 0) := by
    refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, show -u * t = -(t * u) by ring]
    exact mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)
  refine ⟨hi, ?_⟩
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t ↦ exp (-(t * u)) * (a * sin (a * t) - u * cos (a * t)) / (u ^ 2 + a ^ 2))
      (cos (a * t) * exp (-(t * u))) t := fun t ↦ by
    have e1 : HasDerivAt (fun t : ℝ ↦ exp (-(t * u))) (exp (-(t * u)) * -(1 * u)) t :=
      ((hasDerivAt_id t).mul_const u).neg.exp
    have e0 : HasDerivAt (fun t : ℝ ↦ a * t) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have e2 : HasDerivAt (fun t : ℝ ↦ a * sin (a * t) - u * cos (a * t))
        (a * (cos (a * t) * a) - u * (-sin (a * t) * a)) t :=
      (e0.sin.const_mul a).sub (e0.cos.const_mul u)
    refine ((e1.mul e2).div_const (u ^ 2 + a ^ 2)).congr_deriv ?_
    have : u ^ 2 + a ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hlim : Tendsto
      (fun t ↦ exp (-(t * u)) * (a * sin (a * t) - u * cos (a * t)) / (u ^ 2 + a ^ 2)) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ exp (-(t * u))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hu)
    have h3 : Tendsto (fun t ↦ exp (-(t * u)) * (a * sin (a * t) - u * cos (a * t))) atTop
        (𝓝 0) := by
      refine h2.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨|a| + |u|, fun t ↦ ?_⟩)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_right (abs_nonneg a) (abs_sin_le_one _)
      · rw [norm_mul]
        exact mul_le_of_le_one_right (abs_nonneg u) (abs_cos_le_one _)
    simpa using h3.div_const (u ^ 2 + a ^ 2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) hi hlim]
  simp
  ring

/-- `∫₀^∞ u² / ((u² + a²) (u² + c²)) du = π / (2 (a + c))`. -/
private theorem integral_rational {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    IntegrableOn (fun u ↦ u / (u ^ 2 + a ^ 2) * (u / (u ^ 2 + c ^ 2))) (Ioi 0) ∧
      ∫ u in Ioi 0, u / (u ^ 2 + a ^ 2) * (u / (u ^ 2 + c ^ 2)) = π / (2 * (a + c)) := by
  have hat : ∀ b : ℝ, 0 < b → ∀ u : ℝ,
      HasDerivAt (fun u ↦ arctan (u / b)) (b / (u ^ 2 + b ^ 2)) u := fun b hb u ↦ by
      refine (((hasDerivAt_id u).div_const b).arctan).congr_deriv ?_
      simp only [id]
      field_simp
      ring
  have hlim : ∀ b : ℝ, 0 < b → Tendsto (fun u : ℝ ↦ arctan (u / b)) atTop (𝓝 (π / 2)) :=
    fun b hb ↦ (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const hb)
  -- a primitive in each of three cases
  obtain ⟨F, hF, hF0, hFl⟩ : ∃ F : ℝ → ℝ, (∀ u, 0 < u → HasDerivAt F
      (u / (u ^ 2 + a ^ 2) * (u / (u ^ 2 + c ^ 2))) u) ∧ (F 0 = 0 ∧ ContinuousAt F 0) ∧
      Tendsto F atTop (𝓝 (π / (2 * (a + c)))) := by
    rcases ha.eq_or_lt with rfl | ha
    · refine ⟨fun u ↦ arctan (u / c) / c, fun u hu ↦ ?_, ⟨by simp, ?_⟩, ?_⟩
      · refine ((hat c hc u).div_const c).congr_deriv ?_
        field_simp
        ring
      · exact ((hat c hc 0).div_const c).continuousAt
      · convert (hlim c hc).div_const c using 2
        field_simp
        ring
    rcases eq_or_ne a c with rfl | hac
    · have hd : ∀ u : ℝ, HasDerivAt (fun u ↦ (arctan (u / a) / a - u / (u ^ 2 + a ^ 2)) / 2)
          (u / (u ^ 2 + a ^ 2) * (u / (u ^ 2 + a ^ 2))) u := fun u ↦ by
        have h0 : u ^ 2 + a ^ 2 ≠ 0 := by positivity
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + a ^ 2) (2 * u) u := by
          simpa using (hasDerivAt_pow 2 u).add_const (a ^ 2)
        refine ((((hat a ha u).div_const a).sub ((hasDerivAt_id u).div h1 h0)).div_const
          2).congr_deriv ?_
        simp only [id]
        field_simp
        ring
      refine ⟨_, fun u _ ↦ hd u, ⟨by simp, (hd 0).continuousAt⟩, ?_⟩
      have h1 : Tendsto (fun u : ℝ ↦ u / (u ^ 2 + a ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero' ((eventually_gt_atTop 0).mono fun u hu ↦ by positivity)
          ((eventually_gt_atTop 0).mono fun u hu ↦ ?_) tendsto_inv_atTop_zero
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [sq_nonneg a]
      convert (((hlim a ha).div_const a).sub h1).div_const 2 using 2
      field_simp
      ring
    · have hca : c ^ 2 - a ^ 2 ≠ 0 := by
        rw [sq_sub_sq]
        exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hac.symm)
      have hd : ∀ u : ℝ, HasDerivAt
          (fun u ↦ (c * arctan (u / c) - a * arctan (u / a)) / (c ^ 2 - a ^ 2))
          (u / (u ^ 2 + a ^ 2) * (u / (u ^ 2 + c ^ 2))) u := fun u ↦ by
        refine ((((hat c hc u).const_mul c).sub ((hat a ha u).const_mul a)).div_const
          _).congr_deriv ?_
        field_simp
        ring
      refine ⟨_, fun u _ ↦ hd u, ⟨by simp, (hd 0).continuousAt⟩, ?_⟩
      convert (((hlim c hc).const_mul c).sub ((hlim a ha).const_mul a)).div_const (c ^ 2 - a ^ 2)
        using 2
      field_simp
      ring
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u / (u ^ 2 + a ^ 2) * (u / (u ^ 2 + c ^ 2)) := fun u hu ↦ by
    have : 0 < u := hu
    positivity
  have hi := integrableOn_Ioi_deriv_of_nonneg hF0.2.continuousWithinAt (fun u hu ↦ hF u hu) hnn hFl
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hF0.2.continuousWithinAt (fun u hu ↦ hF u hu) hi hFl,
    hF0.1, sub_zero]

/-! ### The kernel -/

/-- The extremal kernel `G(t) = (sin t / 2) ∫₀^∞ e^{-|t| u} tanh (π u / 2) du` of the commutator
equation, where `tanh (π u / 2) = (1 - e^{-π u}) / (1 + e^{-π u})` (Sz.-Nagy). -/
noncomputable def kernel (t : ℝ) : ℝ :=
  sin t / 2 * ∫ u in Ioi 0, exp (-(|t| * u)) * ((1 - exp (-(π * u))) / (1 + exp (-(π * u))))

theorem kernel_neg (t : ℝ) : kernel (-t) = -kernel t := by
  rw [kernel, kernel, sin_neg, abs_neg]
  ring

private theorem kernel_of_pos {t : ℝ} (ht : 0 < t) :
    kernel t = (∫ u in Ioi 0, sin t * exp (-(t * u)) * damp u) / 2 := by
  rw [kernel, abs_of_pos ht, div_mul_eq_mul_div, ← integral_const_mul]
  simp only [damp, mul_assoc]

private theorem abs_kernel_of_pos {t : ℝ} (ht : 0 < t) :
    |kernel t| = (∫ u in Ioi 0, ‖sin t * exp (-(t * u)) * damp u‖) / 2 := by
  have h1 : ∀ u ∈ Ioi (0 : ℝ), ‖sin t * exp (-(t * u)) * damp u‖ =
      |sin t| * (exp (-(t * u)) * damp u) := fun u hu ↦ by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_of_nonneg (damp_nonneg (le_of_lt hu)), Real.norm_eq_abs, mul_assoc]
  have h2 : 0 ≤ ∫ u in Ioi 0, exp (-(t * u)) * damp u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (exp_pos _).le (damp_nonneg (le_of_lt hu))
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, kernel_of_pos ht]
  simp only [mul_assoc]
  rw [integral_const_mul, abs_div, abs_mul, abs_of_nonneg h2, abs_two]

private theorem integrable_double :
    Integrable (Function.uncurry fun t u : ℝ ↦ sin t * exp (-(t * u)) * damp u)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ∧
    ∫ t in Ioi 0, ∫ u in Ioi 0, ‖sin t * exp (-(t * u)) * damp u‖ = π / 2 := by
  have h1 : ∀ u ∈ Ioi (0 : ℝ), IntegrableOn (fun t ↦ sin t * exp (-(t * u)) * damp u) (Ioi 0) ∧
      ∫ t in Ioi 0, ‖sin t * exp (-(t * u)) * damp u‖ = (1 + u ^ 2)⁻¹ := fun u hu ↦ by
    have e : ∀ t, ‖sin t * exp (-(t * u)) * damp u‖ = |sin t| * exp (-(t * u)) * damp u :=
      fun t ↦ by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le,
          Real.norm_of_nonneg (damp_nonneg (le_of_lt hu)), Real.norm_eq_abs]
    obtain ⟨h2, h3⟩ := integral_abs_sin hu
    refine ⟨?_, ?_⟩
    · refine (h2.mul_const (damp u)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun t ↦ (e t).le)
    · simp only [e]
      rw [integral_mul_const, h3]
  have hc : Continuous (Function.uncurry fun t u : ℝ ↦ sin t * exp (-(t * u)) * damp u) := by
    have := continuous_damp
    unfold Function.uncurry
    fun_prop
  have hi : Integrable (Function.uncurry fun t u : ℝ ↦ sin t * exp (-(t * u)) * damp u)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ (h1 u hu).1)
    · refine Integrable.congr (integrable_inv_one_add_sq.integrableOn (s := Ioi 0)) ?_
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ (h1 u hu).2.symm)
  refine ⟨hi, ?_⟩
  rw [integral_integral_swap hi.norm,
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (h1 u hu).2]
  simp

private theorem integrableOn_kernel : IntegrableOn kernel (Ioi 0) :=
  (integrable_double.1.integral_prod_left.div_const 2).congr
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun _ ht ↦ (kernel_of_pos ht).symm))

private theorem integrableOn_kernel_Iic : IntegrableOn kernel (Iic 0) := by
  have h : kernel = fun t ↦ -kernel (-t) := funext fun t ↦ by rw [kernel_neg, neg_neg]
  rw [h]
  refine Integrable.neg (f := fun t ↦ kernel (-t)) ?_
  rw [← IntegrableOn, integrableOn_Iic_iff_integrableOn_Iio]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (measurableEmbedding_neg) (f := kernel) (s := Ioi 0)
  simpa [Function.comp_def] using this.mpr integrableOn_kernel

/-- The kernel is integrable. -/
theorem integrable_kernel : Integrable kernel := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact integrableOn_kernel_Iic.union integrableOn_kernel

/-- The `L¹` norm of the kernel: `∫ |G(t)| dt = π / 2`. -/
theorem integral_abs_kernel : ∫ t, |kernel t| = π / 2 := by
  have h1 : ∀ t, |kernel t| = |kernel (|t|)| := fun t ↦ by
    rcases abs_choice t with h | h
    · rw [h]
    · rw [h, kernel_neg, abs_neg]
  rw [integral_congr_ae (.of_forall h1), integral_comp_abs (f := fun t ↦ |kernel t|),
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ abs_kernel_of_pos ht, integral_div,
    integrable_double.2]
  ring

/-! ### The Fourier transform -/

private theorem hasSum_telescope {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / (x + 2 * n) - 1 / (x + 2 * (n + 1 : ℕ))) (1 / x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp only [Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (x + 2 * n))]
    have h : Tendsto (fun n : ℕ ↦ 1 / (x + 2 * (n : ℝ))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ ?_)
      exact tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
    simpa using (tendsto_const_nhds (x := 1 / (x + 2 * ((0 : ℕ) : ℝ)))).sub h
  · intro n
    rw [sub_nonneg]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    linarith

/-- The integral over `u` in the Fourier transform of the kernel, by the partial fractions of
`tanh`. -/
private theorem integral_damp {x : ℝ} (hx : 1 ≤ x) :
    ∫ u in Ioi 0, (u / (u ^ 2 + (x - 1) ^ 2) - u / (u ^ 2 + (x + 1) ^ 2)) / 2 * damp u =
      1 / x := by
  set r : ℝ → ℝ := fun u ↦ u / (u ^ 2 + (x - 1) ^ 2) - u / (u ^ 2 + (x + 1) ^ 2) with hr
  have h0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ r u := fun u hu ↦ by
    have hu : 0 < u := hu
    rw [hr, sub_nonneg]
    refine div_le_div_of_nonneg_left hu.le (by positivity) ?_
    nlinarith
  set F : ℕ → ℝ → ℝ := fun n u ↦ r u / 2 * (4 / π * (u / (u ^ 2 + (2 * n + 1) ^ 2))) with hF
  have h1 : ∀ n, IntegrableOn (F n) (Ioi 0) ∧
      ∫ u in Ioi 0, F n u = 1 / (x + 2 * n) - 1 / (x + 2 * (n + 1 : ℕ)) := fun n ↦ by
    have hc : (0 : ℝ) < 2 * n + 1 := by positivity
    obtain ⟨a1, a2⟩ := integral_rational (sub_nonneg.mpr hx) hc
    obtain ⟨b1, b2⟩ := integral_rational (by linarith : 0 ≤ x + 1) hc
    have e : F n = fun u ↦ 2 / π * (u / (u ^ 2 + (x - 1) ^ 2) * (u / (u ^ 2 + (2 * n + 1) ^ 2)) -
        u / (u ^ 2 + (x + 1) ^ 2) * (u / (u ^ 2 + (2 * n + 1) ^ 2))) := by
      funext u
      rw [hF, hr]
      ring
    rw [e]
    refine ⟨(a1.sub b1).const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub a1 b1, a2, b2]
    have p := pi_ne_zero
    have q1 : x - 1 + (2 * n + 1) ≠ 0 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have q2 : x + 1 + (2 * n + 1) ≠ 0 := by positivity
    have q3 : x + 2 * n ≠ 0 := by positivity
    have q4 : x + 2 * (n + 1 : ℕ) ≠ 0 := by positivity
    have q5 : x - 1 + (2 * n + 1) = x + 2 * n := by ring
    have q6 : x + 1 + (2 * n + 1) = x + 2 * (n + 1 : ℕ) := by push_cast; ring
    rw [q5, q6]
    field_simp
  have h2 : ∀ n, ∫ u in Ioi 0, ‖F n u‖ = 1 / (x + 2 * n) - 1 / (x + 2 * (n + 1 : ℕ)) := fun n ↦ by
    rw [← (h1 n).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ Real.norm_of_nonneg ?_
    have hu' : 0 < u := hu
    have := h0 u hu
    rw [hF]
    positivity
  have h3 := hasSum_telescope (zero_lt_one.trans_le hx)
  have h4 := hasSum_integral_of_summable_integral_norm (fun n ↦ (h1 n).1)
    (by simpa only [h2] using h3.summable)
  simp only [h1] at h4
  rw [← h4.unique h3]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  exact ((hasSum_damp hu).mul_left (r u / 2)).tsum_eq.symm

private theorem integral_kernel_mul_sin {x : ℝ} (hx : 1 ≤ x) :
    2 * ∫ t in Ioi 0, kernel t * sin (t * x) = 1 / x := by
  have hi : Integrable (Function.uncurry fun t u : ℝ ↦
      sin (t * x) * (sin t * exp (-(t * u)) * damp u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine integrable_double.1.bdd_mul (c := 1) (f := fun p : ℝ × ℝ ↦ sin (p.1 * x))
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p ↦ abs_sin_le_one _)
  have h1 : 2 * ∫ t in Ioi 0, kernel t * sin (t * x) =
      ∫ t in Ioi 0, ∫ u in Ioi 0, sin (t * x) * (sin t * exp (-(t * u)) * damp u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [kernel_of_pos ht, integral_const_mul]
    ring
  rw [h1, integral_integral_swap hi, ← integral_damp hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  obtain ⟨a1, a2⟩ := integral_cos hu (x - 1)
  obtain ⟨b1, b2⟩ := integral_cos hu (x + 1)
  have e : ∀ t, sin (t * x) * (sin t * exp (-(t * u)) * damp u) =
      (cos ((x - 1) * t) * exp (-(t * u)) - cos ((x + 1) * t) * exp (-(t * u))) *
        (damp u / 2) := fun t ↦ by
    have : cos ((x - 1) * t) - cos ((x + 1) * t) = 2 * (sin (t * x) * sin t) := by
      rw [show (x - 1) * t = t * x - t by ring, show (x + 1) * t = t * x + t by ring, cos_sub,
        cos_add]
      ring
    rw [← sub_mul, this]
    ring
  simp only [e]
  rw [integral_mul_const, integral_sub a1 b1, a2, b2]
  ring

/-- **The Fourier transform of the kernel.** `∫ G(t) e^{i t x} dt = i / x` for `|x| ≥ 1`. -/
theorem integral_kernel_mul_exp {x : ℝ} (hx : 1 ≤ |x|) :
    ∫ t, (kernel t : ℂ) * Complex.exp (t * x * Complex.I) = Complex.I / x := by
  -- the integral is `2 i ∫₀^∞ G(t) sin (t x) dt`
  have hb : ∀ y : ℝ, Integrable fun t : ℝ ↦ (kernel t : ℂ) * Complex.exp (t * y * Complex.I) :=
    fun y ↦ integrable_kernel.ofReal.mul_bdd (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have h1 : ∫ t, (kernel t : ℂ) * Complex.exp (t * x * Complex.I) =
      Complex.I * ((2 * ∫ t in Ioi 0, kernel t * sin (t * x) : ℝ) : ℂ) := by
    have h2 := integral_comp_neg_Ioi (0 : ℝ)
      fun t : ℝ ↦ (kernel t : ℂ) * Complex.exp (t * x * Complex.I)
    rw [neg_zero] at h2
    rw [← intervalIntegral.integral_Iic_add_Ioi (hb x).integrableOn (hb x).integrableOn, ← h2,
      ← integral_add, ← integral_const_mul, ← integral_complex_ofReal, ← integral_const_mul]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [kernel_neg]
      push_cast
      rw [Complex.sin]
      ring_nf
      rw [Complex.I_sq]
      ring
    · have := (hb (-x)).neg.integrableOn (s := Ioi 0)
      refine this.congr (.of_forall fun t ↦ ?_)
      simp [kernel_neg]
    · exact (hb x).integrableOn
  rw [h1]
  rcases le_abs.mp hx with h | h
  · rw [integral_kernel_mul_sin h]
    push_cast
    ring
  · have h3 := integral_kernel_mul_sin h
    simp only [mul_neg, sin_neg, integral_neg] at h3
    rw [show 2 * ∫ t in Ioi 0, kernel t * sin (t * x) = 1 / x by
      rw [← neg_inj, h3]; ring]
    push_cast
    ring

/-! ### The kernel for the gap `Δ` -/

section Scaling

variable {Δ : ℝ} (hΔ : 0 < Δ)
include hΔ

theorem integrable_kernel_mul : Integrable fun t ↦ kernel (Δ * t) :=
  integrable_kernel.comp_mul_left' hΔ.ne'

/-- `∫ |G(Δ t)| dt = π / (2 Δ)`. -/
theorem integral_abs_kernel_mul : ∫ t, |kernel (Δ * t)| = π / (2 * Δ) := by
  rw [Measure.integral_comp_mul_left (fun t ↦ |kernel t|) Δ, integral_abs_kernel,
    abs_of_pos (inv_pos.mpr hΔ), smul_eq_mul]
  field_simp

/-- `∫ G(Δ t) e^{i t x} dt = i / x` for `|x| ≥ Δ`. -/
theorem integral_kernel_mul_mul_exp {x : ℝ} (hx : Δ ≤ |x|) :
    ∫ t, (kernel (Δ * t) : ℂ) * Complex.exp (t * x * Complex.I) = Complex.I / x := by
  have h1 : 1 ≤ |x / Δ| := by rwa [abs_div, abs_of_pos hΔ, one_le_div hΔ]
  have h2 := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ (kernel t : ℂ) * Complex.exp (t * (x / Δ : ℝ) * Complex.I)) Δ
  have h3 : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have h4 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h ↦ by
    rw [h, abs_zero] at hx
    exact hΔ.not_ge hx
  rw [integral_kernel_mul_exp h1, abs_of_pos (inv_pos.mpr hΔ), ← Complex.coe_smul,
    smul_eq_mul] at h2
  rw [show Complex.I / x = ((Δ⁻¹ : ℝ) : ℂ) * (Complex.I / ((x / Δ : ℝ) : ℂ)) by
    push_cast
    field_simp, ← h2]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only
  congr 2
  push_cast
  field_simp

end Scaling

end GapKernel

end LGT
