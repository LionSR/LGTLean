/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CircleGinibre
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Exponential moments of cosine interactions on a compact commutative group

Let `Γ` be a compact commutative group with its normalized Haar measure, and `χ i : Γ → U(1)`
continuous characters. For a finite set `I` and `β ≥ 0` let

`w_I(x) = ∏_{i ∈ I} e^{β Re χ_i(x)}` (`LGT.AngleModel.weight`), `c(β) = π e √(β + 1)`
(`LGT.AngleModel.cost`).

The characters may satisfy arbitrary relations, as the plaquette variables of a lattice gauge theory
do. Let `D ⊆ I`. If the characters in `D` are onto and every element of `Γ` is a square, then

`∫ w_I e^{β ∑_{i ∈ D} (1 - Re χ_i)} ≤ c(β)^{|D|} ∫ w_I`.

So the action of `D` has an exponential moment that does not depend on `I`. The left side is
`e^{β |D|} ∫ w_{I \ D}`. By Ginibre's inequality `∫ w_{I \ D} ∫ w_D ≤ ∫ w_I`, and `∫ w_D` is at
least the product of the integrals over the single characters, each of which is at least
`e^β / c(β)`.

## Main results

* `LGT.AngleModel.exp_le_cost_mul_integral`: `e^β ≤ c(β) ∫ e^{β Re z} dz` on the circle.
* `LGT.AngleModel.exp_moment`: the exponential moment above.
* `LGT.AngleModel.flip_moment`: `∫ w_I e^{-2 β ∑_{i ∈ D} Re χ_i} ≤ ∫ w_I`, for all continuous
  characters.
* `LGT.AngleModel.weight_shift_sq_le`: `w_I(x)² ≤ e^{2 β B} w_I(x r) w_I(x r⁻¹)` if
  `∑_{i ∈ I} (1 - Re χ_i(r)) ≤ B`.
-/

noncomputable section

open MeasureTheory Finset Real

namespace LGT

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- The integral of a continuous function `f` on the circle with respect to the normalized Haar
measure, in the angle from any point `z`: `∫_{-π}^{π} f (e^{it} z) dt = 2π ∫ f`. -/
theorem integral_circle_angle {f : Circle → ℝ} (hf : Continuous f) (z : Circle) :
    (∫ t in -π..π, f (Circle.exp t * z)) = (2 * π) * ∫ x, f x ∂ν := by
  let F (t : ℝ) (y : Circle) := f (Circle.exp t * y)
  let g (t : ℝ) := f (Circle.exp t)
  have hp : Function.Periodic g (2 * π) := fun t ↦ congrArg f (Circle.periodic_exp t)
  have h (y : Circle) : (∫ t in -π..π, F t y) = ∫ t in -π..π, g t := by
    let a := (y : ℂ).arg
    have he (t) : F t y = g (t + a) := by simp [F, g, a, Circle.exp_add]
    simp_rw [he]
    rw [intervalIntegral.integral_comp_add_right, show π + a = -π + a + 2 * π by ring,
      hp.intervalIntegral_add_eq _ (-π), show -π + 2 * π = π by ring]
  have hc : Continuous (Function.uncurry F) := by unfold F; fun_prop
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc (-π) π)).prod ν) := by
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)
  have hm := integral_integral_swap hi
  have hl : -π ≤ π := by linarith [Real.pi_pos]
  have hv (t : ℝ) : (∫ y, F t y ∂ν) = ∫ y, f y ∂ν :=
    integral_mul_left_eq_self f (Circle.exp t)
  simp_rw [hv, ← intervalIntegral.integral_of_le hl, h] at hm
  rw [intervalIntegral.integral_const, integral_const, probReal_univ, one_smul,
    smul_eq_mul, show π - -π = 2 * π by ring] at hm
  exact (h z).trans hm.symm

namespace AngleModel

variable {β : ℝ}

/-- The constant `π e √(β + 1)`, the factor for removing one interaction from the weight. -/
def cost (β : ℝ) := π * Real.exp 1 * √(β + 1)

theorem cost_pos (hβ : 0 ≤ β) : 0 < cost β := by unfold cost; positivity

theorem one_le_cost (hβ : 0 ≤ β) : 1 ≤ cost β :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi])
      (Real.one_le_exp zero_le_one))
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_left hβ))

theorem cost_sq (hβ : 0 ≤ β) : cost β ^ 2 = (π * Real.exp 1) ^ 2 * (β + 1) := by
  unfold cost
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- `e^β ≤ π e √(β + 1) ∫ e^{β Re z} dz` for the normalized Haar measure on the circle and `β ≥ 0`.
It suffices to integrate over an arc of length of order `1 / √(β + 1)` around `z = 1`. -/
theorem exp_le_cost_mul_integral (hβ : 0 ≤ β) :
    Real.exp β ≤ cost β * ∫ x : Circle, Real.exp (β * (x : ℂ).re) ∂ν := by
  let f (z : Circle) := Real.exp (β * (z : ℂ).re)
  let R := √(β + 1)
  let h := R⁻¹
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (le_add_of_nonneg_left hβ)
  have hr := zero_lt_one.trans_le hR
  have hh : 0 < h := inv_pos.mpr hr
  have hh₁ : h ≤ π := (inv_le_one_of_one_le₀ hR).trans (by linarith [Real.two_le_pi])
  have hm : -h ≤ h := by linarith
  have hc : Continuous f := by unfold f; fun_prop
  have hi : Continuous fun t ↦ f (Circle.exp t * 1) := by fun_prop
  have hb (t : ℝ) (ht : t ∈ Set.Icc (-h) h) :
      Real.exp (β - 1) ≤ f (Circle.exp t * 1) := by
    rw [mul_one]
    have hsq : (β + 1) * h ^ 2 = 1 := by
      rw [show β + 1 = R ^ 2 from (Real.sq_sqrt (by positivity)).symm]
      unfold h
      field_simp
    have ht' := mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((abs_le.mpr ht).trans (le_abs_self _)))
      (show 0 ≤ β + 1 by positivity)
    have ha := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := t)) hβ
    unfold f
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.exp_le_exp]
    nlinarith only [hsq, ht', ha, sq_nonneg t]
  have hle := (intervalIntegral.integral_mono_on (μ := volume) hm intervalIntegrable_const
    (hi.intervalIntegrable _ _) hb).trans
    (intervalIntegral.integral_mono_interval (neg_le_neg hh₁) hm hh₁
      (.of_forall fun _ ↦ (Real.exp_pos _).le) (hi.intervalIntegrable _ _))
  rw [intervalIntegral.integral_const, smul_eq_mul, integral_circle_angle ν hc] at hle
  calc
    Real.exp β = (Real.exp 1 * R / 2) * ((h - -h) * Real.exp (β - 1)) := by
      rw [Real.exp_sub]
      unfold h
      field_simp
      ring
    _ ≤ (Real.exp 1 * R / 2) * ((2 * π) * ∫ x, f x ∂ν) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by unfold cost R f; ring

variable {Γ ι : Type*} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (χ : ι → Γ →* Circle)

/-- The product `∏_{i ∈ I} e^{β Re χ_i(x)}` of cosine interactions. -/
def weight (β : ℝ) (I : Finset ι) (x : Γ) : ℝ :=
  ∏ i ∈ I, Real.exp (β * (χ i x : ℂ).re)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [SecondCountableTopology Γ]
  [MeasurableSpace Γ] [BorelSpace Γ] in
theorem continuous_weight (hc : ∀ i, Continuous (χ i)) (I : Finset ι) :
    Continuous (weight χ β I) :=
  continuous_finsetProd _ fun i _ ↦ Real.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_re.comp (continuous_subtypeVal.comp (hc i))))

private theorem integral_mul (hsq : ∀ z : Γ, ∃ w, w * w = z)
    (hc : ∀ i, Continuous (χ i)) (hβ : 0 ≤ β) (I J : Finset ι) :
    (∫ x, weight χ β I x ∂μ) * (∫ x, weight χ β J x ∂μ) ≤
      ∫ x, weight χ β I x * weight χ β J x ∂μ := by
  have h (D : Finset ι) : IsGinibreFun (weight χ β D) :=
    .prod D fun i ↦ (isGinibreFun_exp_re hβ).comp (χ i)
  have hi := ginibre_inequality (μ := μ) hsq continuous_const (continuous_weight χ hc I)
    (continuous_weight χ hc J) (IsGinibreWeight.const 1) (h I) (h J)
  simpa using hi

include ν in
private theorem integral_ge (hsq : ∀ z : Γ, ∃ w, w * w = z)
    (hc : ∀ i, Continuous (χ i)) (hβ : 0 ≤ β)
    (I : Finset ι) (hs : ∀ i ∈ I, Function.Surjective (χ i)) :
    Real.exp β ^ #I ≤ cost β ^ #I * ∫ x, weight χ β I x ∂μ := by
  classical
  have hcost := cost_pos hβ
  induction I using Finset.induction_on with
  | empty => simp [weight]
  | @insert i I hi ih =>
    have hm : MeasurePreserving (χ i) μ ν :=
      (χ i).measurePreserving (hc i) (hs _ (mem_insert_self _ _)) (by simp)
    have h₁ : Real.exp β ≤ cost β * ∫ x, weight χ β {i} x ∂μ := by
      have h := exp_le_cost_mul_integral ν hβ
      have hcont : Continuous (fun x : Circle ↦ Real.exp (β * (x : ℂ).re)) := by fun_prop
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hcont.aestronglyMeasurable] at h
      simpa [weight] using h
    have h₂ := ih fun j hj ↦ hs j (mem_insert_of_mem hj)
    have h₃ := integral_mul μ χ hsq hc hβ I {i}
    have he (x) : weight χ β I x * weight χ β {i} x = weight χ β (insert i I) x := by
      simp [weight, prod_insert hi, mul_comm]
    simp_rw [he] at h₃
    rw [card_insert_of_notMem hi, pow_succ, pow_succ]
    refine (mul_le_mul h₂ h₁ (Real.exp_pos _).le ((by positivity : 0 ≤ Real.exp β ^ #I).trans
      h₂)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)

include ν in
/-- **An exponential moment that does not depend on the other interactions.** Let `β ≥ 0`, let every
element of `Γ` be a square, and let the characters `χ i`, `i ∈ D`, be onto. For `D ⊆ I`,
`∫ w_I e^{β ∑_{i ∈ D} (1 - Re χ_i)} ≤ (π e √(β + 1))^{|D|} ∫ w_I`. The characters may satisfy
relations. -/
theorem exp_moment (hsq : ∀ z : Γ, ∃ w, w * w = z)
    (hc : ∀ i, Continuous (χ i)) (hβ : 0 ≤ β)
    {I D : Finset ι} (hd : D ⊆ I) (hs : ∀ i ∈ D, Function.Surjective (χ i)) :
    (∫ x, weight χ β I x *
      Real.exp (β * ∑ i ∈ D, (1 - (χ i x : ℂ).re)) ∂μ) ≤
      cost β ^ #D * ∫ x, weight χ β I x ∂μ := by
  classical
  have hcost := cost_pos hβ
  have h₁ := integral_ge ν μ χ hsq hc hβ D hs
  have h₂ := integral_mul μ χ hsq hc hβ D (I \ D)
  have he (x) : weight χ β D x * weight χ β (I \ D) x = weight χ β I x := by
    unfold weight
    rw [mul_comm, prod_sdiff hd]
  simp_rw [he] at h₂
  have hm (x) : weight χ β I x * Real.exp (β * ∑ i ∈ D, (1 - (χ i x : ℂ).re)) =
      Real.exp β ^ #D * weight χ β (I \ D) x := by
    rw [← he, mul_right_comm]
    congr 1
    unfold weight
    rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum, sum_sub_distrib, ← Real.exp_natCast_mul,
      sum_const, nsmul_eq_mul, mul_one]
    congr 1
    ring
  simp_rw [hm, integral_const_mul]
  have h₃ : 0 ≤ ∫ x, weight χ β (I \ D) x ∂μ :=
    integral_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right h₁ h₃).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

private theorem haar_nonneg {f : Γ → ℝ} (hc : Continuous f)
    (hk : IsPosKernel fun x y ↦ f (x * y⁻¹)) :
    0 ≤ ∫ x, f x ∂μ := by
  have h : Continuous (fun z : Γ × Γ ↦ f (z.1 * z.2⁻¹)) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi := hk.integral_nonneg (μ := μ) h.measurable (C := C)
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using hC (x * y⁻¹) (Set.mem_univ _))
  have hv (y : Γ) : (∫ x, f (x * y⁻¹) ∂μ) = ∫ x, f x ∂μ := by
    simp_rw [mul_comm _ y⁻¹]
    exact integral_mul_left_eq_self f _
  rw [integral_prod_symm _ (h.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))] at hi
  simpa only [hv, integral_const, probReal_univ, one_smul] using hi

/-- **Reversing signs cannot increase the partition function**: for `D ⊆ I` and `β ≥ 0`,
`∫ w_I e^{-2 β ∑_{i ∈ D} Re χ_i} ≤ ∫ w_I`. The characters need not be onto and may satisfy
relations. -/
theorem flip_moment (hc : ∀ i, Continuous (χ i)) (hβ : 0 ≤ β)
    {I D : Finset ι} (hd : D ⊆ I) :
    (∫ x, weight χ β I x * Real.exp (-(2 * β * ∑ i ∈ D, (χ i x : ℂ).re)) ∂μ) ≤
      ∫ x, weight χ β I x ∂μ := by
  classical
  let u (A : Finset ι) (x : Γ) := β * ∑ i ∈ A, (χ i x : ℂ).re
  have hk (A : Finset ι) : IsPosKernel fun x y ↦ u A (x * y⁻¹) := by
    apply IsPosKernel.smul _ hβ
    apply IsPosKernel.sum
    intro i _
    convert (isPosKernel_re.add isPosKernel_im).comp (χ i) using 3 with x y
    rw [map_mul, map_inv, re_mul_inv]
  let w (x : Γ) := weight χ β I x
  let v (x : Γ) := w x * Real.exp (-(2 * β * ∑ i ∈ D, (χ i x : ℂ).re))
  have hw : Continuous w := continuous_weight χ hc I
  have hv : Continuous v := by
    unfold v
    exact hw.mul ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      Complex.continuous_re.comp (continuous_subtypeVal.comp (hc i)))).neg.rexp)
  change (∫ x, v x ∂μ) ≤ ∫ x, w x ∂μ
  rw [← sub_nonneg, ← integral_sub (hw.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hv.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply haar_nonneg μ (hw.sub hv)
  have he (x : Γ) : w x - v x = Real.exp (u (I \ D) x) * (2 * Real.sinh (u D x)) := by
    have hs : w x = Real.exp (u (I \ D) x) * Real.exp (u D x) := by
      unfold w weight u
      rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum, ← mul_add, sum_sdiff hd]
    have hn : -(2 * β * ∑ i ∈ D, (χ i x : ℂ).re) = -(2 * u D x) := by unfold u; ring
    unfold v
    rw [hs, hn, mul_assoc, ← Real.exp_add (u D x),
      show u D x + -(2 * u D x) = -u D x by ring, Real.sinh_eq]
    ring
  simp only [Pi.sub_apply, he]
  exact (hk _).exp.mul ((hk _).sinh.smul zero_le_two)

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] in
/-- If `∑_{i ∈ I} (1 - Re χ_i(r)) ≤ B`, then `w_I(x)² ≤ e^{2 β B} w_I(x r) w_I(x r⁻¹)`. In the
product of the two translates the terms of first order in `r` cancel. -/
theorem weight_shift_sq_le (I : Finset ι) (hβ : 0 ≤ β) (x r : Γ) {B : ℝ}
    (hr : ∑ i ∈ I, (1 - (χ i r : ℂ).re) ≤ B) :
    weight χ β I x ^ 2 ≤ Real.exp (β * B) ^ 2 *
      weight χ β I (x * r) * weight χ β I (x * r⁻¹) := by
  have h (i : ι) :
      (χ i x : ℂ).re + (χ i x : ℂ).re ≤
        ((1 - (χ i r : ℂ).re) + (1 - (χ i r : ℂ).re)) +
          (χ i (x * r) : ℂ).re + (χ i (x * r⁻¹) : ℂ).re := by
    have hle (z : Circle) : (z : ℂ).re ≤ 1 := by simpa using Complex.re_le_norm (z : ℂ)
    simp only [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hle (χ i x))) (sub_nonneg.mpr (hle (χ i r)))]
  have hi := sum_le_sum (s := I) (fun i _ ↦ h i)
  simp only [sum_add_distrib] at hi
  simp only [weight, pow_two, ← Real.exp_sum, ← mul_sum, ← Real.exp_add, ← mul_add,
    Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by linarith only [hi, hr]) hβ

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] in
/-- If `∑_{i ∈ I} (1 - Re χ_i(r)) ≤ B`, then `w_I(x)` is at most `e^{β B}` times `w_I(x r)` or at
most `e^{β B}` times `w_I(x r⁻¹)`. -/
theorem weight_shift_or_inv (I : Finset ι) (hβ : 0 ≤ β) (x r : Γ) {B : ℝ}
    (hr : ∑ i ∈ I, (1 - (χ i r : ℂ).re) ≤ B) :
    weight χ β I x ≤ Real.exp (β * B) * weight χ β I (x * r) ∨
    weight χ β I x ≤ Real.exp (β * B) * weight χ β I (x * r⁻¹) := by
  have hp (y) : 0 < weight χ β I y := prod_pos fun _ _ ↦ Real.exp_pos _
  have h := weight_shift_sq_le χ I hβ x r hr
  by_contra! h'
  have ht := mul_lt_mul h'.1 h'.2.le (mul_pos (Real.exp_pos _) (hp _)) (hp x).le
  nlinarith only [h, ht]

end AngleModel
end LGT
