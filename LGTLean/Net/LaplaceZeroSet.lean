/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Weights `exp (-t V)` that concentrate on the zero set of `V`

Let `V ≥ 0` be a function on a finite-dimensional real vector space with translation-invariant
measure `μ`. As `t → ∞` the weights `exp (-t V)` concentrate on the zero set of `V`. This file
compares means with these weights up to errors of order `1 / t`:

* `Laplace.IsBigOInv μ V g` says that the mean of `g` with weight `exp (-t V)` is `O(1 / t)`.
  Such functions form a linear space.
* `Laplace.isBigOInv_fderiv_apply`: integration by parts. The derivative of `V` along a
  compactly supported `C¹` vector field has mean `O(1 / t)`.
* `Laplace.isBigOInv_of_eq_zero`: a function that vanishes near the zero set has mean `O(1 / t)`.

Nothing here mentions a gauge theory; the file belongs in Mathlib or QICLean, and is stated here
while its interface is unsettled.
-/

open MeasureTheory Filter Topology Set Real

noncomputable section

namespace Laplace

section Definitions

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {V : E → ℝ}

/-- The mean of `g` with weight `exp (-t V)` is `O(1 / t)` as `t → ∞`. -/
def IsBigOInv (μ : Measure E) (V g : E → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
    |∫ x, g x * exp (-(t * V x)) ∂μ| ≤ C / t * ∫ x, exp (-(t * V x)) ∂μ

/-- `g` is integrable with the weight `exp (-t V)` for some `t`, hence, when `V ≥ 0`, for every
larger one. -/
def IsTame (μ : Measure E) (V g : E → ℝ) : Prop :=
  ∃ t₀ : ℝ, Integrable (fun x ↦ g x * exp (-(t₀ * V x))) μ

theorem IsTame.const_mul {f : E → ℝ} (hf : IsTame μ V f) (c : ℝ) :
    IsTame μ V (fun x ↦ c * f x) := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨t, (ht.const_mul c).congr (Eventually.of_forall fun x ↦ by simp [mul_assoc])⟩

theorem IsTame.neg {f : E → ℝ} (hf : IsTame μ V f) : IsTame μ V (fun x ↦ -f x) := by
  simpa using hf.const_mul (-1)

theorem isTame_const (h1 : Integrable (fun x ↦ exp (-V x)) μ) (c : ℝ) :
    IsTame μ V (fun _ ↦ c) := ⟨1, by simpa using h1.const_mul c⟩

theorem IsBigOInv.const_mul {f : E → ℝ} (hf : IsBigOInv μ V f) (c : ℝ) :
    IsBigOInv μ V (fun x ↦ c * f x) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|c| * C, ?_⟩
  filter_upwards [hC] with t h
  simp only [mul_assoc]
  rw [integral_const_mul, abs_mul]
  calc |c| * |∫ x, f x * exp (-(t * V x)) ∂μ| ≤ |c| * (C / t * ∫ x, exp (-(t * V x)) ∂μ) := by
        gcongr
    _ = _ := by ring

theorem IsBigOInv.neg {f : E → ℝ} (hf : IsBigOInv μ V f) : IsBigOInv μ V (fun x ↦ -f x) := by
  simpa using hf.const_mul (-1)

theorem IsBigOInv.congr' {f g : E → ℝ} (hf : IsBigOInv μ V f) (h : ∀ x, f x = g x) :
    IsBigOInv μ V g := by
  rwa [← funext h]

end Definitions

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E} {V : E → ℝ}
  [BorelSpace E]

theorem integrable_mul_exp_of_le (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) {g : E → ℝ} {t₀ t : ℝ}
    (hg : Integrable (fun x ↦ g x * exp (-(t₀ * V x))) μ) (ht : t₀ ≤ t) :
    Integrable (fun x ↦ g x * exp (-(t * V x))) μ := by
  have h := hg.mul_bdd (c := 1) (g := fun x ↦ exp (-((t - t₀) * V x)))
    (by fun_prop : Continuous fun x ↦ exp (-((t - t₀) * V x))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
      nlinarith [mul_nonneg (sub_nonneg.2 ht) (h0 x)])
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

theorem IsTame.eventually (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) {g : E → ℝ}
    (hg : IsTame μ V g) :
    ∀ᶠ t : ℝ in atTop, Integrable (fun x ↦ g x * exp (-(t * V x))) μ := by
  obtain ⟨t₀, h⟩ := hg
  filter_upwards [eventually_ge_atTop t₀] with t ht using integrable_mul_exp_of_le hV h0 h ht

theorem IsTame.add (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) {f g : E → ℝ} (hf : IsTame μ V f)
    (hg : IsTame μ V g) : IsTame μ V (fun x ↦ f x + g x) := by
  obtain ⟨t, ht⟩ := ((hf.eventually hV h0).and (hg.eventually hV h0)).exists
  exact ⟨t, (ht.1.add ht.2).congr (Eventually.of_forall fun x ↦ by simp [add_mul])⟩

theorem IsTame.sub (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) {f g : E → ℝ} (hf : IsTame μ V f)
    (hg : IsTame μ V g) : IsTame μ V (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hV h0 hg.neg

theorem IsTame.mono (hV : Continuous V) {f g : E → ℝ} (hg : IsTame μ V g)
    (hf : AEStronglyMeasurable f μ) (hfg : ∀ x, |f x| ≤ |g x|) : IsTame μ V f := by
  obtain ⟨t, ht⟩ := hg
  refine ⟨t, ht.mono (hf.mul (by fun_prop :
    Continuous fun x ↦ exp (-(t * V x))).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)⟩
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hfg x) (abs_nonneg _)

theorem isTame_of_hasCompactSupport [IsFiniteMeasureOnCompacts μ]
    {f : E → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) : IsTame μ V f :=
  ⟨0, by simpa using hf.integrable_of_hasCompactSupport hs⟩

/-- `V` itself is integrable with the weight `exp (-2 V)`. -/
theorem isTame_self (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x)
    (h1 : Integrable (fun x ↦ exp (-V x)) μ) : IsTame μ V V := by
  refine ⟨2, h1.mono (by fun_prop : Continuous fun x ↦
    V x * exp (-(2 * V x))).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    abs_of_nonneg (mul_nonneg (h0 x) (exp_pos _).le)]
  have h2 : V x * exp (-V x) ≤ 1 := by
    have := add_one_le_exp (V x)
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)]
    linarith
  calc V x * exp (-(2 * V x)) = V x * exp (-V x) * exp (-V x) := by
        rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ 1 * exp (-V x) := by gcongr
    _ = _ := one_mul _

/-! ### The linear space of functions of mean `O(1 / t)` -/

theorem IsBigOInv.add (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) {f g : E → ℝ}
    (hf : IsBigOInv μ V f) (hg : IsBigOInv μ V g) (tf : IsTame μ V f) (tg : IsTame μ V g) :
    IsBigOInv μ V (fun x ↦ f x + g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD, tf.eventually hV h0, tg.eventually hV h0] with t h1 h2 h3 h4
  simp only [add_mul]
  rw [integral_add h3 h4, add_div, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem IsBigOInv.sub (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) {f g : E → ℝ}
    (hf : IsBigOInv μ V f) (hg : IsBigOInv μ V g) (tf : IsTame μ V f) (tg : IsTame μ V g) :
    IsBigOInv μ V (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hV h0 hg.neg tf tg.neg

/-- A function dominated by a function of mean `O(1 / t)` has mean `O(1 / t)`. -/
theorem IsBigOInv.mono (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) {f g : E → ℝ}
    (hg : IsBigOInv μ V g) (tg : IsTame μ V g) (hfg : ∀ x, |f x| ≤ g x) : IsBigOInv μ V f := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, ?_⟩
  filter_upwards [hC, tg.eventually hV h0] with t h h3
  refine le_trans ?_ ((le_abs_self _).trans h)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le h3 (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  gcongr
  exact hfg x

/-- **The region away from the zero set.** A tame function that vanishes where `V < δ` has mean
`O(1 / t)` (in fact it is exponentially small). -/
theorem isBigOInv_of_eq_zero [μ.IsOpenPosMeasure] (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x)
    (h1 : Integrable (fun x ↦ exp (-V x)) μ) {x₀ : E} (hx₀ : V x₀ = 0) {f : E → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (tf : IsTame μ V f) (hf : ∀ x, V x < δ → f x = 0) : IsBigOInv μ V f := by
  obtain ⟨t₀, ht₀⟩ := tf
  set J := ∫ x, |f x * exp (-(t₀ * V x))| ∂μ
  have hJ : 0 ≤ J := integral_nonneg fun x ↦ abs_nonneg _
  set S : Set E := {x | V x < δ / 2}
  have hSo : IsOpen S := isOpen_lt hV continuous_const
  have hSpos : 0 < μ S := hSo.measure_pos μ ⟨x₀, by simp [S, hx₀, hδ]⟩
  have hI : ∀ t : ℝ, 1 ≤ t → Integrable (fun x ↦ exp (-(t * V x))) μ := fun t ht ↦ by
    simpa using integrable_mul_exp_of_le (g := fun _ ↦ 1) (t₀ := 1) hV h0 (by simpa using h1) ht
  -- the measure of `S` is finite, since `exp (-V)` is bounded below on it
  have hSfin : μ S < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) (h1.measure_ge_lt_top (exp_pos (-(δ / 2))))
    intro x hx
    simp only [S, mem_ofPred_eq] at hx ⊢
    exact exp_le_exp.2 (by linarith)
  set s := μ.real S
  have hs : 0 < s := ENNReal.toReal_pos hSpos.ne' hSfin.ne
  have hZ : ∀ t : ℝ, 1 ≤ t → exp (-(t * (δ / 2))) * s ≤ ∫ x, exp (-(t * V x)) ∂μ := by
    intro t ht
    calc exp (-(t * (δ / 2))) * s = ∫ _ in S, exp (-(t * (δ / 2))) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, exp (-(t * V x)) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const hSfin.ne) (hI t ht).integrableOn
            hSo.measurableSet fun x hx ↦ exp_le_exp.2 ?_
          have : V x < δ / 2 := hx
          have := mul_le_mul_of_nonneg_left this.le (by linarith : 0 ≤ t)
          linarith
      _ ≤ _ := setIntegral_le_integral (hI t ht) (Eventually.of_forall fun x ↦ (exp_pos _).le)
  have hnum : ∀ t : ℝ, t₀ ≤ t →
      |∫ x, f x * exp (-(t * V x)) ∂μ| ≤ exp (-((t - t₀) * δ)) * J := by
    intro t ht
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (ht₀.abs.const_mul _) (Eventually.of_forall fun x ↦ ?_)
    rcases lt_or_ge (V x) δ with h | h
    · simp [hf x h]
    · rw [norm_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _),
        abs_of_pos (exp_pos _), mul_left_comm, ← exp_add]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 ht)]
  -- `t exp (-t δ / 2)` is bounded
  refine ⟨exp (t₀ * δ) * J / s * (2 / δ), ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop t₀] with t ht1 ht2
  have htpos : 0 < t := by linarith
  have hexp : exp (-(t * (δ / 2))) ≤ 2 / δ / t := by
    have := add_one_le_exp (t * (δ / 2))
    rw [exp_neg, div_div, ← one_div]
    rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
    nlinarith
  calc |∫ x, f x * exp (-(t * V x)) ∂μ| ≤ exp (-((t - t₀) * δ)) * J := hnum t ht2
    _ = exp (t₀ * δ) * J / s * exp (-(t * (δ / 2))) * (exp (-(t * (δ / 2))) * s) := by
        have : exp (-((t - t₀) * δ)) =
            exp (t₀ * δ) * exp (-(t * (δ / 2))) * exp (-(t * (δ / 2))) := by
          rw [← exp_add, ← exp_add]; ring_nf
        rw [this]; field_simp
    _ ≤ exp (t₀ * δ) * J / s * (2 / δ / t) * ∫ x, exp (-(t * V x)) ∂μ := by
        gcongr
        exact hZ t ht1
    _ = _ := by ring

/-! ### Integration by parts -/

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- **Integration by parts.** The derivative of `V` along a compactly supported `C¹` vector field
`X` has mean `O(1 / t)`: it equals `1 / t` times the mean of the divergence of `X`. -/
theorem isBigOInv_fderiv_apply (hV : ContDiff ℝ 1 V) (h0 : ∀ x, 0 ≤ V x)
    (h1 : Integrable (fun x ↦ exp (-V x)) μ) {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXs : HasCompactSupport X) : IsBigOInv μ V (fun x ↦ fderiv ℝ V x (X x)) := by
  classical
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap (b.coord k)
  let u : Fin (Module.finrank ℝ E) → E → ℝ := fun k x ↦ c k (X x)
  have hu : ∀ k, ContDiff ℝ 1 (u k) := fun k ↦ (c k).contDiff.comp hX
  have hus : ∀ k, HasCompactSupport (u k) := fun k ↦
    hXs.comp_left (g := c k) (map_zero _)
  let w : E → ℝ := fun x ↦ ∑ k, fderiv ℝ (u k) x (b k)
  have hw : Continuous w := continuous_finsetSum _ fun k _ ↦
    ((hu k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hws : HasCompactSupport w := by
    refine HasCompactSupport.intro (K := tsupport X) hXs fun x hx ↦ ?_
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h2 : x ∉ tsupport (u k) := fun h ↦ hx (closure_mono
      (show Function.support (u k) ⊆ Function.support X from
        fun y hy h' ↦ hy (by simp [u, h'])) h)
    have h3 : x ∉ tsupport (fderiv ℝ (u k)) := fun h ↦ h2 (tsupport_fderiv_subset ℝ h)
    rw [image_eq_zero_of_notMem_tsupport h3]; rfl
  obtain ⟨C, hC⟩ := hws.exists_bound_of_continuous hw
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  have htpos : 0 < t := by linarith
  have hI : Integrable (fun x ↦ exp (-(t * V x))) μ := by
    simpa using integrable_mul_exp_of_le (g := fun _ ↦ 1) (t₀ := 1) hV.continuous h0
      (by simpa using h1) ht
  let e : E → ℝ := fun x ↦ exp (-(t * V x))
  have he : ContDiff ℝ 1 e := ((contDiff_const.mul hV).neg).exp
  have hde : ∀ x v, fderiv ℝ e x v = -(t * (fderiv ℝ V x v * e x)) := by
    intro x v
    have hd : HasFDerivAt e (e x • -(t • fderiv ℝ V x)) x :=
      (((hV.differentiable one_ne_zero x).hasFDerivAt.const_mul t).neg).exp
    rw [hd.fderiv]
    simp [mul_comm, mul_left_comm]
  have hparts : ∀ k, ∫ x, u k x * fderiv ℝ e x (b k) ∂μ =
      -∫ x, fderiv ℝ (u k) x (b k) * e x ∂μ := by
    intro k
    have hc1 : Continuous fun x ↦ fderiv ℝ (u k) x (b k) :=
      ((hu k).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hs1 : HasCompactSupport fun x ↦ fderiv ℝ (u k) x (b k) :=
      ((hus k).fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L (b k)) rfl
    have hc2 : Continuous fun x ↦ fderiv ℝ e x (b k) :=
      (he.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ ↦ (hu k).differentiable one_ne_zero x)
      (fun x _ ↦ he.differentiable one_ne_zero x)
    · exact (hc1.mul he.continuous).integrable_of_hasCompactSupport hs1.mul_right
    · exact ((hu k).continuous.mul hc2).integrable_of_hasCompactSupport (hus k).mul_right
    · exact ((hu k).continuous.mul he.continuous).integrable_of_hasCompactSupport
        (hus k).mul_right
  have hsum : ∀ x, fderiv ℝ V x (X x) = ∑ k, u k x * fderiv ℝ V x (b k) := by
    intro x
    conv_lhs => rw [← b.sum_repr (X x)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [u, c]
  have hkey : t * ∫ x, fderiv ℝ V x (X x) * e x ∂μ = ∫ x, w x * e x ∂μ := by
    have hc2 : ∀ k, Continuous fun x ↦ fderiv ℝ V x (b k) := fun k ↦
      (hV.continuous_fderiv one_ne_zero).clm_apply continuous_const
    calc t * ∫ x, fderiv ℝ V x (X x) * e x ∂μ
        = ∫ x, ∑ k, -(u k x * fderiv ℝ e x (b k)) ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only [hsum, hde, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k, ∫ x, -(u k x * fderiv ℝ e x (b k)) ∂μ := by
          refine integral_finsetSum _ fun k _ ↦ Integrable.neg ?_
          exact ((hu k).continuous.mul ((he.continuous_fderiv one_ne_zero).clm_apply
            continuous_const)).integrable_of_hasCompactSupport (hus k).mul_right
      _ = ∑ k, ∫ x, fderiv ℝ (u k) x (b k) * e x ∂μ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_neg, hparts, neg_neg]
      _ = ∫ x, w x * e x ∂μ := by
          rw [← integral_finsetSum]
          · simp only [w, Finset.sum_mul]
          · intro k _
            exact ((((hu k).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              he.continuous).integrable_of_hasCompactSupport
              (((hus k).fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L (b k)) rfl).mul_right
  have hbound : |∫ x, w x * e x ∂μ| ≤ C * ∫ x, e x ∂μ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hI.const_mul C) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (e x), abs_of_pos (exp_pos _)]
    gcongr
    exact hC x
  rw [← hkey, abs_mul, abs_of_pos htpos] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ htpos, mul_comm]
  exact hbound

/-! ### Cutoffs built from `V` -/

/-- A smooth function of `V` that is `1` where `V ≤ a` and `0` where `b ≤ V`. -/
def cutoff (V : E → ℝ) (a b : ℝ) (x : E) : ℝ := smoothTransition ((b - V x) / (b - a))

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] in
theorem cutoff_eq_one {a b : ℝ} (hab : a < b) {x : E} (hx : V x ≤ a) : cutoff V a b x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] in
theorem cutoff_eq_zero {a b : ℝ} (hab : a < b) {x : E} (hx : b ≤ V x) : cutoff V a b x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (sub_pos.2 hab).le)

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] in
theorem cutoff_nonneg (a b : ℝ) (x : E) : 0 ≤ cutoff V a b x := smoothTransition.nonneg _

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] in
theorem cutoff_le_one (a b : ℝ) (x : E) : cutoff V a b x ≤ 1 := smoothTransition.le_one _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem contDiff_cutoff {n : ℕ∞} (hV : ContDiff ℝ n V) (a b : ℝ) :
    ContDiff ℝ n (cutoff V a b) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub hV).div_const _)

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hasCompactSupport_cutoff_smul {F : Type*} [Zero F] [SMulWithZero ℝ F] {a b : ℝ}
    (hab : a < b) (hc : IsCompact {x | V x ≤ b}) (f : E → F) :
    HasCompactSupport fun x ↦ cutoff V a b x • f x :=
  HasCompactSupport.intro hc fun x hx ↦ by
    have hx' : b < V x := not_le.1 hx
    simp [cutoff_eq_zero hab hx'.le]

/-! ### Zero sets along which `V` grows quadratically -/

/-- Data that express that `V` grows quadratically away from its zero set `K`. All conditions are
pointwise, near `K`:

* `Q x` is, up to an error of order `V x`, the displacement of `x` from a point of `K`;
* the derivative of `V` along the vector field `X` dominates `V`;
* `Q x` is recovered from the derivative of `V`, up to an error of order `V x`, through the field
  of linear maps `A x`. -/
structure Certificate (V : E → ℝ) (K : Set E) where
  /-- The approximate displacement from the zero set. -/
  Q : E → E
  /-- A vector field along which `V` grows. -/
  X : E → E
  /-- The field of linear maps that recovers `Q` from the derivative of `V`. -/
  A : E → (E →L[ℝ] ℝ) →L[ℝ] E
  /-- The conditions hold where `V ≤ δ`. -/
  δ : ℝ
  /-- The constant in the conditions. -/
  C : ℝ
  δ_pos : 0 < δ
  C_nonneg : 0 ≤ C
  contDiff_Q : ContDiff ℝ 1 Q
  contDiff_X : ContDiff ℝ 1 X
  contDiff_A : ContDiff ℝ 1 A
  le_fderiv : ∀ x, V x ≤ δ → V x ≤ C * fderiv ℝ V x (X x)
  near : ∀ x, V x ≤ δ → ∃ k ∈ K, ‖x - k‖ ^ 2 ≤ C * V x ∧ ‖x - k - Q x‖ ≤ C * V x
  newton : ∀ x, V x ≤ δ → ∀ φ : E →L[ℝ] ℝ,
    |φ (Q x) - fderiv ℝ V x (A x φ)| ≤ C * ‖φ‖ * V x

/-- The mean of `V` itself is `O(1 / t)`. -/
theorem Certificate.isBigOInv_self {K : Set E} (c : Certificate V K) (hV : ContDiff ℝ 1 V)
    (h0 : ∀ x, 0 ≤ V x) (h1 : Integrable (fun x ↦ exp (-V x)) μ)
    (hc : IsCompact {x | V x ≤ c.δ}) {x₀ : E} (hx₀ : V x₀ = 0) : IsBigOInv μ V V := by
  have hδ : c.δ / 2 < c.δ := half_lt_self c.δ_pos
  set χ := cutoff V (c.δ / 2) c.δ with hχ
  have hχc : ContDiff ℝ 1 χ := contDiff_cutoff (n := 1) hV _ _
  let Y : E → E := fun x ↦ χ x • (c.C • c.X x)
  have hY : ContDiff ℝ 1 Y := hχc.smul (contDiff_const.smul c.contDiff_X)
  have hYs : HasCompactSupport Y := hasCompactSupport_cutoff_smul hδ hc _
  have i1 := isBigOInv_fderiv_apply hV h0 h1 hY hYs
  have t1 : IsTame μ V fun x ↦ fderiv ℝ V x (Y x) := by
    refine isTame_of_hasCompactSupport
      ((hV.continuous_fderiv one_ne_zero).clm_apply hY.continuous) ?_
    exact hYs.mono fun x hx h' ↦ hx (by simp [h'])
  have b1 : ∀ x, |χ x * V x| ≤ fderiv ℝ V x (Y x) := by
    intro x
    rw [abs_of_nonneg (mul_nonneg (cutoff_nonneg _ _ _) (h0 x))]
    simp only [Y, map_smul, smul_eq_mul]
    rcases le_or_gt (V x) c.δ with h | h
    · exact mul_le_mul_of_nonneg_left (c.le_fderiv x h) (cutoff_nonneg _ _ _)
    · simp [hχ, cutoff_eq_zero hδ h.le]
  have i2 : IsBigOInv μ V fun x ↦ χ x * V x := i1.mono hV.continuous h0 t1 b1
  have t2 : IsTame μ V fun x ↦ χ x * V x :=
    t1.mono hV.continuous (hχc.continuous.mul hV.continuous).aestronglyMeasurable
      fun x ↦ (b1 x).trans (le_abs_self _)
  have tV := isTame_self hV.continuous h0 h1
  have t3 : IsTame μ V fun x ↦ V x - χ x * V x := tV.sub hV.continuous h0 t2
  have i3 : IsBigOInv μ V fun x ↦ V x - χ x * V x :=
    isBigOInv_of_eq_zero hV.continuous h0 h1 hx₀ (half_pos c.δ_pos) t3
      fun x hx ↦ by simp [hχ, cutoff_eq_one hδ hx.le]
  simpa using i2.add hV.continuous h0 i3 t2 t3

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The second-order Taylor bound for a compactly supported `C²` function. -/
theorem exists_taylor_bound {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f y - f x - fderiv ℝ f x (y - x)| ≤ B * ‖y - x‖ ^ 2 := by
  obtain ⟨B, hB⟩ := (hf.fderiv_right (m := 1) (by norm_num)).lipschitzWith_of_hasCompactSupport
    (hs.fderiv ℝ) one_ne_zero
  refine ⟨B, B.property, fun x y ↦ ?_⟩
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderiv ℝ f) (φ := fderiv ℝ f x) (C := B * ‖y - x‖)
    (fun z _ ↦ (hf.differentiable two_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ ?_) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  · rw [Real.norm_eq_abs] at h
    linarith [h, sq ‖y - x‖, mul_assoc (B : ℝ) ‖y - x‖ ‖y - x‖]
  · refine (hB.norm_sub_le z x).trans ?_
    gcongr
    exact norm_sub_le_of_mem_segment hz

/-- **Concentration on an orbit, with a rate.** Let a compact group act on `E` by linear isometries
that preserve `V`, and let the zero set of `V` be the orbit of `x₀`, along which `V` grows
quadratically. Then for every tame `C²` function `f` the mean of `f` with weight `exp (-t V)`
differs by `O(1 / t)` from the mean of `f` over the orbit.

No coordinates normal to the orbit occur: the first-order term is a derivative of `V`, removed by
an integration by parts, and the remainder is of order `V`, whose mean is `O(1 / t)`. -/
theorem Certificate.isBigOInv_sub_orbit {K : Set E} (c : Certificate V K) (hV : ContDiff ℝ 2 V)
    (h0 : ∀ x, 0 ≤ V x) (h1 : Integrable (fun x ↦ exp (-V x)) μ)
    (hc : IsCompact {x | V x ≤ c.δ})
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (η : Measure G) [IsProbabilityMeasure η]
    [η.IsMulRightInvariant] (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (hρ : Continuous fun p : G × E ↦ ρ p.1 p.2) (hμ : ∀ u, MeasurePreserving (ρ u) μ μ)
    (hVρ : ∀ u x, V (ρ u x) = V x) (hQ : ∀ u x, c.Q (ρ u x) = ρ u (c.Q x)) {x₀ : E}
    (hx₀ : V x₀ = 0) (hK : K = range fun u ↦ ρ u x₀) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (tf : IsTame μ V f) : IsBigOInv μ V fun x ↦ f x - ∫ u, f (ρ u x₀) ∂η := by
  have hVc := hV.continuous
  have hV1 : ContDiff ℝ 1 V := hV.of_le one_le_two
  have hab : c.δ / 2 < c.δ := half_lt_self c.δ_pos
  have iV := c.isBigOInv_self hV1 h0 h1 hc hx₀
  have tV := isTame_self hVc h0 h1
  set m := ∫ u, f (ρ u x₀) ∂η with hm
  -- the localized function
  let f₁ : E → ℝ := fun x ↦ cutoff V (c.δ / 2) c.δ x • f x
  have hf₁ : ContDiff ℝ 2 f₁ := (contDiff_cutoff (n := 2) hV _ _).smul hf
  have hf₁s : HasCompactSupport f₁ := hasCompactSupport_cutoff_smul hab hc _
  have hdf₁ : ContDiff ℝ 1 (fderiv ℝ f₁) := hf₁.fderiv_right (by norm_num)
  have hf₁0 : ∀ x, c.δ < V x → fderiv ℝ f₁ x = 0 ∧ f₁ x = 0 := by
    intro x hx
    have he : f₁ =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const hVc).mem_nhds hx] with y hy
      simp [f₁, cutoff_eq_zero hab (le_of_lt hy)]
    exact ⟨by rw [he.fderiv_eq]; simp, he.eq_of_nhds⟩
  obtain ⟨B, hB0, hB⟩ := exists_taylor_bound hf₁ hf₁s
  obtain ⟨M, hM⟩ := (hf₁s.fderiv ℝ).exists_bound_of_continuous hdf₁.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀)
  -- far away
  have t1 : IsTame μ V f₁ := isTame_of_hasCompactSupport hf₁.continuous hf₁s
  have t2 : IsTame μ V fun x ↦ f x - f₁ x := tf.sub hVc h0 t1
  have i2 : IsBigOInv μ V fun x ↦ f x - f₁ x :=
    isBigOInv_of_eq_zero hVc h0 h1 hx₀ (half_pos c.δ_pos) t2
      fun x hx ↦ by simp [f₁, cutoff_eq_one hab hx.le]
  -- the first-order term
  let Y : E → E := fun x ↦ c.A x (fderiv ℝ f₁ x)
  have hY : ContDiff ℝ 1 Y := c.contDiff_A.clm_apply hdf₁
  have hYs : HasCompactSupport Y := (hf₁s.fderiv ℝ).mono fun x hx h' ↦ hx (by simp [Y, h'])
  have i3 := isBigOInv_fderiv_apply hV1 h0 h1 hY hYs
  have t3 : IsTame μ V fun x ↦ fderiv ℝ V x (Y x) :=
    isTame_of_hasCompactSupport ((hV1.continuous_fderiv one_ne_zero).clm_apply hY.continuous)
      (hYs.mono fun x hx h' ↦ hx (by simp [h']))
  let q : E → ℝ := fun x ↦ fderiv ℝ f₁ x (c.Q x)
  have hq : Continuous q := hdf₁.continuous.clm_apply c.contDiff_Q.continuous
  have hqs : HasCompactSupport q := (hf₁s.fderiv ℝ).mono fun x hx h' ↦ hx (by simp [q, h'])
  have tq : IsTame μ V q := isTame_of_hasCompactSupport hq hqs
  have t4 : IsTame μ V fun x ↦ q x - fderiv ℝ V x (Y x) := tq.sub hVc h0 t3
  have i4 : IsBigOInv μ V fun x ↦ q x - fderiv ℝ V x (Y x) := by
    refine (iV.const_mul (c.C * M)).mono hVc h0 (tV.const_mul _) fun x ↦ ?_
    rcases le_or_gt (V x) c.δ with h | h
    · refine (c.newton x h _).trans ?_
      have := hM x
      have := h0 x
      have := c.C_nonneg
      gcongr
    · have := h0 x
      have := c.C_nonneg
      simp only [q, Y, (hf₁0 x h).1, map_zero, zero_apply, sub_zero, abs_zero]
      positivity
  have iq : IsBigOInv μ V q := by simpa using i4.add hVc h0 i3 t4 t3
  -- the remaining function, averaged over the group
  let g : E → ℝ := fun x ↦ f₁ x - q x
  have hg : Continuous g := hf₁.continuous.sub hq
  obtain ⟨N, hN⟩ := (hf₁s.sub hqs).exists_bound_of_continuous hg
  have hgρ : Continuous fun p : G × E ↦ g (ρ p.1 p.2) := hg.comp hρ
  have hgu : ∀ x, Integrable (fun u ↦ g (ρ u x)) η := fun x ↦
    (integrable_const N).mono' (hgρ.comp (by fun_prop : Continuous fun u : G ↦
      (u, x))).aestronglyMeasurable (Eventually.of_forall fun u ↦ hN _)
  have hfu : ∀ w : G, Integrable (fun u ↦ f (ρ u (ρ w x₀))) η := by
    intro w
    have hcont : Continuous fun u : G ↦ f (ρ u (ρ w x₀)) :=
      hf.continuous.comp (hρ.comp (by fun_prop : Continuous fun u : G ↦ (u, ρ w x₀)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hav : ∀ x, |(∫ u, g (ρ u x) ∂η) - m| ≤ ((B + M) * c.C + |m| / c.δ) * V x := by
    intro x
    have hVx := h0 x
    have hC := c.C_nonneg
    have hδ := c.δ_pos
    rcases le_or_gt (V x) c.δ with h | h
    · obtain ⟨k, hk, hk1, hk2⟩ := c.near x h
      rw [hK] at hk
      obtain ⟨w, rfl⟩ := hk
      have hmw : m = ∫ u, f (ρ u (ρ w x₀)) ∂η := by
        rw [hm, ← integral_mul_right_eq_self _ w]
        simp
      have hle : ∀ u, ‖g (ρ u x) - f (ρ u (ρ w x₀))‖ ≤ (B + M) * c.C * V x := by
        intro u
        have e1 : f (ρ u (ρ w x₀)) = f₁ (ρ u (ρ w x₀)) := by
          have : V (ρ u (ρ w x₀)) ≤ c.δ / 2 := by
            rw [hVρ, hVρ, hx₀]; exact (half_pos hδ).le
          simp [f₁, cutoff_eq_one hab this]
        have e2 := hB (ρ u x) (ρ u (ρ w x₀))
        have e3 : ‖ρ u (ρ w x₀) - ρ u x‖ ^ 2 ≤ c.C * V x := by
          rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]; exact hk1
        have e4 : ‖ρ u x - ρ u (ρ w x₀) - c.Q (ρ u x)‖ ≤ c.C * V x := by
          rw [hQ, ← map_sub, ← map_sub, LinearIsometryEquiv.norm_map]; exact hk2
        have e5 : |fderiv ℝ f₁ (ρ u x) (ρ u x - ρ u (ρ w x₀) - c.Q (ρ u x))| ≤
            M * (c.C * V x) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hM _) e4 (norm_nonneg _) hM0)
        have e6 : g (ρ u x) - f (ρ u (ρ w x₀)) =
            fderiv ℝ f₁ (ρ u x) (ρ u x - ρ u (ρ w x₀) - c.Q (ρ u x)) -
            (f₁ (ρ u (ρ w x₀)) - f₁ (ρ u x) -
              fderiv ℝ f₁ (ρ u x) (ρ u (ρ w x₀) - ρ u x)) := by
          simp only [g, q, e1, map_sub]
          ring
        rw [Real.norm_eq_abs, e6]
        refine (abs_sub _ _).trans ?_
        have := e2.trans (mul_le_mul_of_nonneg_left e3 hB0)
        calc _ ≤ M * (c.C * V x) + B * (c.C * V x) := add_le_add e5 this
          _ = _ := by ring
      rw [hmw, ← integral_sub (hgu x) (hfu w), ← Real.norm_eq_abs, ← hmw]
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hle)).trans ?_
      simp only [probReal_univ, mul_one]
      have : 0 ≤ |m| / c.δ := by positivity
      nlinarith [mul_nonneg this hVx]
    · have : ∀ u, g (ρ u x) = 0 := fun u ↦ by
        have := hf₁0 (ρ u x) (by rwa [hVρ])
        simp [g, q, this.1, this.2]
      simp only [this, integral_zero, zero_sub, abs_neg]
      have h2 : |m| ≤ |m| / c.δ * V x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        gcongr
      have : 0 ≤ (B + M) * c.C * V x := by positivity
      linarith
  have i5 : IsBigOInv μ V fun x ↦ (∫ u, g (ρ u x) ∂η) - m :=
    (iV.const_mul _).mono hVc h0 (tV.const_mul _) hav
  -- the average over the group does not change the mean
  have i6 : IsBigOInv μ V fun x ↦ g x - m := by
    obtain ⟨D, hD⟩ := i5
    refine ⟨D, ?_⟩
    filter_upwards [hD, eventually_ge_atTop 1] with t ht ht1
    have hI : Integrable (fun x ↦ exp (-(t * V x))) μ := by
      simpa using integrable_mul_exp_of_le (g := fun _ ↦ 1) (t₀ := 1) hVc h0
        (by simpa using h1) ht1
    have hprod : Integrable (fun p : G × E ↦ g (ρ p.1 p.2) * exp (-(t * V p.2))) (η.prod μ) :=
      (hI.comp_snd η).bdd_mul hgρ.aestronglyMeasurable (c := N)
        (Eventually.of_forall fun p ↦ hN _)
    have hgI : Integrable (fun x ↦ g x * exp (-(t * V x))) μ :=
      hI.bdd_mul hg.aestronglyMeasurable (c := N) (Eventually.of_forall hN)
    have hsame : ∫ x, g x * exp (-(t * V x)) ∂μ =
        ∫ x, (∫ u, g (ρ u x) ∂η) * exp (-(t * V x)) ∂μ := by
      have hu : ∀ u, ∫ x, g (ρ u x) * exp (-(t * V x)) ∂μ = ∫ x, g x * exp (-(t * V x)) ∂μ := by
        intro u
        have := (hμ u).integral_comp (ρ u).toHomeomorph.measurableEmbedding
          (fun x ↦ g x * exp (-(t * V x)))
        simpa [hVρ] using this
      calc ∫ x, g x * exp (-(t * V x)) ∂μ
          = ∫ u, ∫ x, g (ρ u x) * exp (-(t * V x)) ∂μ ∂η := by simp [hu]
        _ = ∫ x, ∫ u, g (ρ u x) * exp (-(t * V x)) ∂η ∂μ := integral_integral_swap hprod
        _ = _ := by simp only [integral_mul_const]
    have hgI' : Integrable (fun x ↦ (∫ u, g (ρ u x) ∂η) * exp (-(t * V x))) μ := by
      simpa only [integral_mul_const] using hprod.integral_prod_right
    have hE : ∫ x, (g x - m) * exp (-(t * V x)) ∂μ =
        ∫ x, ((∫ u, g (ρ u x) ∂η) - m) * exp (-(t * V x)) ∂μ := by
      simp only [sub_mul]
      rw [integral_sub hgI (hI.const_mul m), integral_sub hgI' (hI.const_mul m), hsame]
    rw [hE]
    exact ht
  have t6 : IsTame μ V fun x ↦ g x - m := (t1.sub hVc h0 tq).sub hVc h0 (isTame_const h1 m)
  have := (i2.add hVc h0 iq t2 tq).add hVc h0 i6 (t2.add hVc h0 tq) t6
  refine this.congr' fun x ↦ ?_
  simp only [g]
  ring

end Laplace
