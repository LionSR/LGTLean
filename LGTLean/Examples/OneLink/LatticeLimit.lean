/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Mean-field theory is exact at large `N` for a real action

Let `z_N` be a random variable with `|z_N| ≤ N`, such as the trace of a matrix of `U(N)` or `SU(N)`,
with `N⁻² log E exp(N h Re z_N) → φ(h)` for `h > 0`. On a finite set `Λ` of sites with couplings
`J_{xy} ≥ 0` of row and column sums `b`, the free energy of independent copies `z_x` with the action
`Σ_{x,y} J_{xy} Re(z_x conj z_y) + N α Σ_x Re z_x`, `α > 0`, satisfies
`N⁻² log Z → |Λ| sup_{0 ≤ v ≤ 1} (φ(α + 2 b v) - b v²)` (`LGT.OneLink.tendsto_log_lattice`).

* Lower bound, for every `N`: Jensen's inequality for the product measure with density
  `exp(N (α + 2 b v) Re z_x)`; the means contribute `b m² - 2 b v m ≥ -b v²`
  (`LGT.OneLink.lattice_ge`).
* Upper bound: `Re(z_x conj z_y) ≤ (|z_x|² + |z_y|²) / 2` reduces to one site
  (`LGT.OneLink.lattice_le`), and `|w|²` is a maximum of linear functions over a finite net.

Nothing here mentions a gauge theory; the application is in
`LGTLean.Examples.OneLink.PolyakovLattice`.
-/

open Finset MeasureTheory Filter

open scoped Topology ComplexConjugate

namespace LGT.OneLink

section Finite

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → ℂ}
  {Λ : Type*} [Fintype Λ] {J : Λ → Λ → ℝ} {b α n : ℝ}

/-- The action `Σ_{x,y} J_{xy} Re(z_x conj z_y) + n α Σ_x Re z_x`. -/
noncomputable def latticeAction (J : Λ → Λ → ℝ) (α n : ℝ) (z : Ω → ℂ) (ω : Λ → Ω) : ℝ :=
  ∑ x, ∑ y, J x y * (z (ω x) * conj (z (ω y))).re + n * α * ∑ x, (z (ω x)).re

/-- The partition function on `Λ`. -/
noncomputable def latticeZ (μ : Measure Ω) (J : Λ → Λ → ℝ) (α n : ℝ) (z : Ω → ℂ) : ℝ :=
  ∫ ω, Real.exp (latticeAction J α n z ω) ∂(Measure.pi fun _ : Λ ↦ μ)

/-- The integral with a source. -/
noncomputable def sourceZ (μ : Measure Ω) (h n : ℝ) (z : Ω → ℂ) : ℝ :=
  ∫ ω, Real.exp (n * h * (z ω).re) ∂μ

omit [IsProbabilityMeasure μ] in
theorem integrable_of_bounded [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

omit [IsProbabilityMeasure μ] in
theorem integrable_exp_of_bounded [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable (fun ω ↦ Real.exp (f ω)) μ := by
  refine integrable_of_bounded μ hf.exp (C := Real.exp C) fun ω ↦ ?_
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC ω))

variable (hz : Measurable z) {C : ℝ} (hC : ∀ ω, ‖z ω‖ ≤ C)

include hz hC in
theorem sourceZ_pos (h n : ℝ) : 0 < sourceZ μ h n z := by
  refine integral_exp_pos (integrable_exp_of_bounded μ (C := |n * h| * C) ?_ fun ω ↦ ?_)
  · exact (Complex.measurable_re.comp hz).const_mul _
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC ω)) (abs_nonneg _)

include hz in
theorem measurable_latticeAction : Measurable (latticeAction J α n z (Λ := Λ)) := by
  have h1 (x : Λ) : Measurable fun ω : Λ → Ω ↦ z (ω x) := hz.comp (measurable_pi_apply x)
  unfold latticeAction
  refine Measurable.add (Finset.measurable_sum _ fun x _ ↦ Finset.measurable_sum _ fun y _ ↦ ?_)
    ((Finset.measurable_sum _ fun x _ ↦ Complex.measurable_re.comp (h1 x)).const_mul _)
  exact (Complex.measurable_re.comp
    ((h1 x).mul (Complex.continuous_conj.measurable.comp (h1 y)))).const_mul _

omit [MeasurableSpace Ω] in
include hC in
theorem abs_latticeAction_le (ω : Λ → Ω) : |latticeAction J α n z ω| ≤
    ∑ x, ∑ y, |J x y| * (C * C) + |n * α| * ∑ _x : Λ, C := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC (ω x)))
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_))
      (abs_nonneg _)
    exact (Complex.abs_re_le_norm _).trans (hC _)

include hz hC in
theorem latticeZ_pos : 0 < latticeZ μ J α n z (Λ := Λ) :=
  integral_exp_pos (integrable_exp_of_bounded _ (measurable_latticeAction hz)
    (abs_latticeAction_le hC))

omit [MeasurableSpace Ω] in
/-- **Reduction to one site.** -/
theorem latticeAction_le (hJ : ∀ x y, 0 ≤ J x y) (h1 : ∀ x, ∑ y, J x y = b)
    (h2 : ∀ y, ∑ x, J x y = b) (ω : Λ → Ω) :
    latticeAction J α n z ω ≤ ∑ x, (b * ‖z (ω x)‖ ^ 2 + n * α * (z (ω x)).re) := by
  have key (x y : Λ) : J x y * (z (ω x) * conj (z (ω y))).re ≤
      J x y * (‖z (ω x)‖ ^ 2 / 2) + J x y * (‖z (ω y)‖ ^ 2 / 2) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) (hJ x y)
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖z (ω x)‖ - ‖z (ω y)‖)]
  rw [latticeAction, sum_add_distrib, mul_sum univ _ (n * α)]
  refine add_le_add_left ((sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ key x y).trans (le_of_eq ?_)) _
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y ↦ J x y * (‖z (ω y)‖ ^ 2 / 2))]
  simp only [← sum_mul, h1, h2, ← mul_sum, ← sum_div]
  ring

/-- The integral over one site. -/
noncomputable def siteZ (μ : Measure Ω) (b α n : ℝ) (z : Ω → ℂ) : ℝ :=
  ∫ ω, Real.exp (b * ‖z ω‖ ^ 2 + n * α * (z ω).re) ∂μ

include hz hC in
theorem lattice_le (hJ : ∀ x y, 0 ≤ J x y) (h1 : ∀ x, ∑ y, J x y = b)
    (h2 : ∀ y, ∑ x, J x y = b) :
    latticeZ μ J α n z (Λ := Λ) ≤ siteZ μ b α n z ^ Fintype.card Λ := by
  have hm : Measurable fun ω ↦ b * ‖z ω‖ ^ 2 + n * α * (z ω).re :=
    ((hz.norm.pow_const 2).const_mul _).add ((Complex.measurable_re.comp hz).const_mul _)
  have hb (ω) : |b * ‖z ω‖ ^ 2 + n * α * (z ω).re| ≤ |b| * C ^ 2 + |n * α| * C := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z ω‖)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC ω)) (abs_nonneg _)
  have h3 : ∫ ω : Λ → Ω, ∏ x, Real.exp (b * ‖z (ω x)‖ ^ 2 + n * α * (z (ω x)).re)
      ∂(Measure.pi fun _ ↦ μ) = siteZ μ b α n z ^ Fintype.card Λ := by
    rw [integral_fintype_prod_eq_prod (fun _ ω ↦ Real.exp (b * ‖z ω‖ ^ 2 + n * α * (z ω).re)),
      prod_const, card_univ, siteZ]
  rw [← h3]
  refine integral_mono (integrable_exp_of_bounded _ (measurable_latticeAction hz)
    (abs_latticeAction_le hC)) ?_ fun ω ↦ ?_
  · exact Integrable.fintype_prod (f := fun _ ω ↦ Real.exp (b * ‖z ω‖ ^ 2 + n * α * (z ω).re))
      fun _ ↦ integrable_exp_of_bounded μ hm hb
  · change Real.exp _ ≤ ∏ x, _
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (latticeAction_le hJ h1 h2 ω)

include hz hC in
/-- **The lower bound**, for every `n` and every trial value `v`. -/
theorem lattice_ge (hJ : ∀ x y, 0 ≤ J x y) (h1 : ∀ x, ∑ y, J x y = b)
    (h2 : ∀ y, ∑ x, J x y = b) (hb : 0 ≤ b) (v : ℝ) :
    sourceZ μ (α + 2 * b * v) n z ^ Fintype.card Λ *
      Real.exp (-(Fintype.card Λ * (n ^ 2 * (b * v ^ 2)))) ≤ latticeZ μ J α n z (Λ := Λ) := by
  classical
  set h := α + 2 * b * v with hh
  set S := sourceZ μ h n z with hS
  have hS0 : 0 < S := sourceZ_pos μ hz hC h n
  have hre : Measurable fun ω ↦ (z ω).re := Complex.measurable_re.comp hz
  let e : Ω → ℝ := fun ω ↦ Real.exp (n * h * (z ω).re)
  have hem : Measurable e := (hre.const_mul _).exp
  have heC (ω) : |n * h * (z ω).re| ≤ |n * h| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC ω)) (abs_nonneg _)
  have heB (ω) : ‖(e ω : ℂ)‖ ≤ Real.exp (|n * h| * C) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (heC ω))
  have hecm : Measurable fun ω ↦ (e ω : ℂ) := Complex.measurable_ofReal.comp hem
  have hzB : Integrable (fun ω ↦ (e ω : ℂ) * z ω) μ :=
    Integrable.of_bound (hecm.mul hz).aestronglyMeasurable (Real.exp (|n * h| * C) * C)
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul (heB ω) (hC ω) (norm_nonneg _) (Real.exp_pos _).le)
  have heI : Integrable (fun ω ↦ (e ω : ℂ)) μ :=
    Integrable.of_bound hecm.aestronglyMeasurable _ (Eventually.of_forall heB)
  have heS : ∫ ω, (e ω : ℂ) ∂μ = S := by rw [integral_complex_ofReal]; rfl
  -- the mean and the fluctuation
  let m : ℂ := (∫ ω, (e ω : ℂ) * z ω ∂μ) / S
  let d : Ω → ℂ := fun ω ↦ z ω - m
  have hdm : Measurable d := hz.sub_const m
  have hdB (ω) : ‖d ω‖ ≤ C + ‖m‖ := (norm_sub_le _ _).trans (add_le_add_left (hC ω) _)
  have hd0 : ∫ ω, (e ω : ℂ) * d ω ∂μ = 0 := by
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS0.ne'
    simp only [d, mul_sub]
    rw [integral_sub hzB (heI.mul_const m), integral_mul_const, heS]
    simp only [m]; field_simp; ring
  let P : Measure (Λ → Ω) := Measure.pi fun _ ↦ μ
  let E : (Λ → Ω) → ℝ := fun ω ↦ ∏ x, e (ω x)
  have hEexp (ω) : E ω = Real.exp (∑ x, n * h * (z (ω x)).re) := (Real.exp_sum _ _).symm
  have hEm : Measurable E := Finset.measurable_prod _ fun x _ ↦ hem.comp (measurable_pi_apply x)
  have hE0 (ω) : 0 ≤ E ω := by rw [hEexp]; positivity
  have hEB (ω) : |E ω| ≤ Real.exp (∑ _x : Λ, |n * h| * C) := by
    rw [abs_of_nonneg (hE0 ω), hEexp]
    exact Real.exp_le_exp.mpr (sum_le_sum fun x _ ↦ (le_abs_self _).trans (heC _))
  have hdx (x : Λ) : Measurable fun ω : Λ → Ω ↦ d (ω x) := hdm.comp (measurable_pi_apply x)
  -- a bounded real function times `E` is integrable
  have hint {f : (Λ → Ω) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
      Integrable (fun ω ↦ E ω * f ω) P :=
    integrable_of_bounded P (hEm.mul hf) (C := Real.exp (∑ _x : Λ, |n * h| * C) * B) fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hEB ω) (hB ω) (abs_nonneg _) (Real.exp_pos _).le
  have hD0 (ω : Ω) : 0 ≤ C + ‖m‖ := (norm_nonneg _).trans (hdB ω)
  -- linear terms vanish
  have hlin (a : ℂ) (x : Λ) : ∫ ω, E ω * (d (ω x) * a).re ∂P = 0 := by
    have h3 : ∫ ω : Λ → Ω, ∏ i, ((e (ω i) : ℂ) * if i = x then d (ω i) else 1) ∂P = 0 := by
      rw [integral_fintype_prod_eq_prod (fun i ω ↦ (e ω : ℂ) * if i = x then d ω else 1)]
      refine prod_eq_zero (mem_univ x) ?_
      simpa using hd0
    have h4 (ω : Λ → Ω) : ∏ i, ((e (ω i) : ℂ) * if i = x then d (ω i) else 1) =
        (E ω : ℂ) * d (ω x) := by
      rw [prod_mul_distrib, prod_ite_eq' univ x (fun i ↦ d (ω i))]
      simp [E]
    simp only [h4] at h3
    have h5 : ∫ ω, (E ω : ℂ) * d (ω x) * a ∂P = 0 := by rw [integral_mul_const, h3, zero_mul]
    have h6 : Integrable (fun ω ↦ (E ω : ℂ) * d (ω x) * a) P := by
      refine Integrable.of_bound (((Complex.measurable_ofReal.comp hEm).mul
        (hdx x)).mul_const a).aestronglyMeasurable
        (Real.exp (∑ _x : Λ, |n * h| * C) * (C + ‖m‖) * ‖a‖) (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hEB ω) (hdB _) (norm_nonneg _)
        (Real.exp_pos _).le) (norm_nonneg _)
    have h7 := integral_re h6
    rw [h5] at h7
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)) h7
    change E ω * (d (ω x) * a).re = ((E ω : ℂ) * d (ω x) * a).re
    rw [mul_assoc, Complex.re_ofReal_mul]
  -- quadratic terms are nonnegative
  have hquad (x y : Λ) : 0 ≤ ∫ ω, E ω * (d (ω x) * conj (d (ω y))).re ∂P := by
    by_cases hxy : x = y
    · subst hxy
      refine integral_nonneg fun ω ↦ mul_nonneg (hE0 ω) ?_
      rw [Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    · have h3 : ∫ ω : Λ → Ω, ∏ i, ((e (ω i) : ℂ) * if i = x then d (ω i) else
          if i = y then conj (d (ω i)) else 1) ∂P = 0 := by
        rw [integral_fintype_prod_eq_prod (fun i ω ↦ (e ω : ℂ) * if i = x then d ω else
          if i = y then conj (d ω) else 1)]
        refine prod_eq_zero (mem_univ x) ?_
        simpa using hd0
      have h4 (ω : Λ → Ω) : ∏ i, ((e (ω i) : ℂ) * if i = x then d (ω i) else
          if i = y then conj (d (ω i)) else 1) = (E ω : ℂ) * (d (ω x) * conj (d (ω y))) := by
        have h5 (i : Λ) : (if i = x then d (ω i) else if i = y then conj (d (ω i)) else 1) =
            (if i = x then d (ω i) else 1) * if i = y then conj (d (ω i)) else 1 := by
          by_cases h6 : i = x
          · have : i ≠ y := fun h7 ↦ hxy (h6.symm.trans h7)
            simp [h6, hxy]
          · simp [h6]
        simp only [h5]
        rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ x (fun i ↦ d (ω i)),
          prod_ite_eq' univ y (fun i ↦ conj (d (ω i)))]
        simp [E]
      simp only [h4] at h3
      have h6 : Integrable (fun ω ↦ (E ω : ℂ) * (d (ω x) * conj (d (ω y)))) P := by
        refine Integrable.of_bound ((Complex.measurable_ofReal.comp hEm).mul
          ((hdx x).mul (Complex.continuous_conj.measurable.comp (hdx y)))).aestronglyMeasurable
          (Real.exp (∑ _x : Λ, |n * h| * C) * ((C + ‖m‖) * (C + ‖m‖)))
          (Eventually.of_forall fun ω ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hEB ω) (mul_le_mul (hdB _) (hdB _) (norm_nonneg _) (hD0 (ω x)))
          (by positivity) (Real.exp_pos _).le
      have h7 := integral_re h6
      rw [h3] at h7
      refine le_of_eq (Eq.symm (Eq.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)) h7))
      change E ω * (d (ω x) * conj (d (ω y))).re = ((E ω : ℂ) * (d (ω x) * conj (d (ω y)))).re
      rw [Complex.re_ofReal_mul]
  -- the action around the mean
  set c : ℝ := -(Fintype.card Λ * (n ^ 2 * (b * v ^ 2))) with hc
  let c' : ℝ := Fintype.card Λ * (b * (‖m‖ ^ 2 - 2 * n * v * m.re + n ^ 2 * v ^ 2))
  have hc' : 0 ≤ c' := by
    have h3 : m.re ^ 2 ≤ ‖m‖ ^ 2 := by
      rw [← sq_abs m.re]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm m) 2
    have : 0 ≤ ‖m‖ ^ 2 - 2 * n * v * m.re + n ^ 2 * v ^ 2 := by nlinarith [sq_nonneg (m.re - n * v)]
    positivity
  have hact (ω : Λ → Ω) : latticeAction J α n z ω - ∑ x, n * h * (z (ω x)).re - c =
      ∑ x, ∑ y, J x y * (d (ω x) * conj (d (ω y))).re +
        ∑ x, (d (ω x) * (2 * b * conj m - 2 * n * b * v)).re + c' := by
    have q (x y : Λ) : J x y * (z (ω x) * conj (z (ω y))).re =
        J x y * (d (ω x) * conj (d (ω y))).re + J x y * (d (ω x) * conj m).re +
          J x y * (d (ω y) * conj m).re + J x y * ‖m‖ ^ 2 := by
      have e1 : z (ω x) = d (ω x) + m := by simp [d]
      have e2 : z (ω y) = d (ω y) + m := by simp [d]
      rw [e1, e2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [map_add, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have q2 : ∑ x, ∑ y, J x y * (d (ω y) * conj m).re = ∑ x, b * (d (ω x) * conj m).re := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ by rw [← sum_mul, h2]
    have q3 (x : Λ) : (d (ω x) * (2 * b * conj m - 2 * n * b * v)).re =
        2 * (b * (d (ω x) * conj m).re) - 2 * n * b * v * (d (ω x)).re := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have q4 (x : Λ) : (z (ω x)).re = (d (ω x)).re + m.re := by simp [d]
    simp only [latticeAction, q, sum_add_distrib, q2, q3, sum_sub_distrib, ← sum_mul, h1, ← mul_sum,
      q4, sum_const, card_univ, nsmul_eq_mul]
    simp only [c', hc, hh]
    ring
  -- `exp A ≥ exp c E (1 + A - L - c)`
  have hpt (ω : Λ → Ω) : Real.exp c * (E ω + E ω *
      (∑ x, ∑ y, J x y * (d (ω x) * conj (d (ω y))).re +
        ∑ x, (d (ω x) * (2 * b * conj m - 2 * n * b * v)).re + c')) ≤
      Real.exp (latticeAction J α n z ω) := by
    rw [← hact, hEexp]
    have h3 := Real.add_one_le_exp
      (latticeAction J α n z ω - ∑ x, n * h * (z (ω x)).re - c)
    have h4 : Real.exp (latticeAction J α n z ω) = Real.exp c *
        (Real.exp (∑ x, n * h * (z (ω x)).re) *
          Real.exp (latticeAction J α n z ω - ∑ x, n * h * (z (ω x)).re - c)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (∑ x, n * h * (z (ω x)).re)).le
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos c).le
  -- integrability of the pieces
  have i1 (x y : Λ) : Integrable (fun ω ↦ E ω * (d (ω x) * conj (d (ω y))).re) P := by
    refine hint (Complex.measurable_re.comp
      ((hdx x).mul (Complex.continuous_conj.measurable.comp (hdx y))))
      (B := (C + ‖m‖) * (C + ‖m‖)) fun ω ↦ (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hdB _) (hdB _) (norm_nonneg _) (hD0 (ω x))
  have i2 (a : ℂ) (x : Λ) : Integrable (fun ω ↦ E ω * (d (ω x) * a).re) P := by
    refine hint (Complex.measurable_re.comp ((hdx x).mul_const a))
      (B := (C + ‖m‖) * ‖a‖) fun ω ↦ (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hdB _) (norm_nonneg _)
  have i3 : Integrable E P := integrable_of_bounded P hEm hEB
  have hES : ∫ ω, E ω ∂P = S ^ Fintype.card Λ := by
    rw [integral_fintype_prod_eq_prod (fun _ ω ↦ e ω), prod_const, card_univ]; rfl
  have hsplit (ω : Λ → Ω) : E ω + E ω * (∑ x, ∑ y, J x y * (d (ω x) * conj (d (ω y))).re +
      ∑ x, (d (ω x) * (2 * b * conj m - 2 * n * b * v)).re + c') =
      E ω + (∑ x, ∑ y, J x y * (E ω * (d (ω x) * conj (d (ω y))).re) +
        ∑ x, E ω * (d (ω x) * (2 * b * conj m - 2 * n * b * v)).re + E ω * c') := by
    simp only [mul_add, mul_sum]
    congr 3
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  simp only [hsplit] at hpt
  have j1 : Integrable (fun ω ↦ ∑ x, ∑ y, J x y * (E ω * (d (ω x) * conj (d (ω y))).re)) P :=
    integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ (i1 x y).const_mul _
  have j2 : Integrable (fun ω ↦ ∑ x, E ω * (d (ω x) * (2 * b * conj m - 2 * n * b * v)).re) P :=
    integrable_finsetSum _ fun x _ ↦ i2 _ x
  have h3 := integral_mono ((i3.add ((j1.add j2).add (i3.mul_const c'))).const_mul (Real.exp c))
    (integrable_exp_of_bounded P (measurable_latticeAction hz) (abs_latticeAction_le hC)) hpt
  rw [integral_const_mul] at h3
  have h4 : ∫ ω, (E + ((fun ω ↦ ∑ x, ∑ y, J x y * (E ω * (d (ω x) * conj (d (ω y))).re)) +
      (fun ω ↦ ∑ x, E ω * (d (ω x) * (2 * b * conj m - 2 * n * b * v)).re) +
        fun ω ↦ E ω * c')) ω ∂P = S ^ Fintype.card Λ +
      (∑ x, ∑ y, J x y * ∫ ω, E ω * (d (ω x) * conj (d (ω y))).re ∂P + 0 +
        S ^ Fintype.card Λ * c') := by
    rw [integral_add' i3 ((j1.add j2).add (i3.mul_const c')),
      integral_add' (j1.add j2) (i3.mul_const c'), integral_add' j1 j2, hES,
      integral_mul_const, hES,
      integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ (i1 x y).const_mul _,
      integral_finsetSum _ fun x _ ↦ i2 _ x]
    congr 3
    · refine sum_congr rfl fun x _ ↦ ?_
      rw [integral_finsetSum _ fun y _ ↦ (i1 x y).const_mul _]
      exact sum_congr rfl fun y _ ↦ integral_const_mul _ _
    · exact sum_eq_zero fun x _ ↦ hlin _ x
  rw [h4] at h3
  refine le_trans ?_ h3
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos c).le
  have h5 : 0 ≤ ∑ x, ∑ y, J x y * ∫ ω, E ω * (d (ω x) * conj (d (ω y))).re ∂P :=
    sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (hJ x y) (hquad x y)
  have h6 : 0 ≤ S ^ Fintype.card Λ * c' := by positivity
  linarith

end Finite

/-! ### The limit -/

/-- The mean-field free energy `sup_{0 ≤ v ≤ 1} (φ(α + 2 b v) - b v²)`. -/
noncomputable def meanFieldSup (φ : ℝ → ℝ) (b α : ℝ) : ℝ :=
  ⨆ v : Set.Icc (0 : ℝ) 1, (φ (α + 2 * b * v) - b * (v : ℝ) ^ 2)

section Limit

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
  [∀ N, IsProbabilityMeasure (μ N)] {z : ∀ N, Ω N → ℂ} (hz : ∀ N, Measurable (z N))
  (hC : ∀ N ω, ‖z N ω‖ ≤ N) {φ : ℝ → ℝ}
  (hφ : ∀ h > 0, Tendsto (fun N : ℕ ↦ Real.log (sourceZ (μ N) h N (z N)) / (N : ℝ) ^ 2) atTop
    (𝓝 (φ h)))
  {b α : ℝ}

include hz hC hφ in
theorem limit_le {h : ℝ} (hh : 0 < h) : φ h ≤ h := by
  refine le_of_tendsto (hφ h hh) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : sourceZ (μ N) h N (z N) ≤ Real.exp (N ^ 2 * h) := by
    have hre : Measurable fun ω ↦ N * h * (z N ω).re :=
      (Complex.measurable_re.comp (hz N)).const_mul _
    have h2 (ω) : N * h * (z N ω).re ≤ N ^ 2 * h := by
      have := (Complex.re_le_norm (z N ω)).trans (hC N ω)
      nlinarith [mul_pos hN0 hh]
    have h3 (ω) : |N * h * (z N ω).re| ≤ N * h * N := by
      rw [abs_mul, abs_of_pos (mul_pos hN0 hh)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC N ω))
        (mul_pos hN0 hh).le
    calc sourceZ (μ N) h N (z N) ≤ ∫ _ω, Real.exp (N ^ 2 * h) ∂(μ N) :=
          integral_mono (integrable_exp_of_bounded (μ N) hre h3) (integrable_const _)
            fun ω ↦ Real.exp_le_exp.mpr (h2 ω)
      _ = _ := by simp
  have h4 := Real.log_le_log (sourceZ_pos (μ N) (hz N) (hC N) h N) h1
  rw [Real.log_exp] at h4
  rw [div_le_iff₀ (by positivity)]
  linarith

include hz hC hφ in
theorem bddAbove_meanField (hb : 0 ≤ b) (hα : 0 < α) : BddAbove
    (Set.range fun v : Set.Icc (0 : ℝ) 1 ↦ φ (α + 2 * b * v) - b * (v : ℝ) ^ 2) := by
  refine ⟨α + 2 * b, ?_⟩
  rintro _ ⟨⟨v, v0, v1⟩, rfl⟩
  have h1 := limit_le μ hz hC hφ (show 0 < α + 2 * b * v by positivity)
  have h2 : 2 * b * v ≤ 2 * b := by nlinarith
  have h3 : 0 ≤ b * v ^ 2 := by positivity
  change φ (α + 2 * b * v) - b * v ^ 2 ≤ _
  linarith

variable (hrot : ∀ (N : ℕ) (a : ℂ) (h : ℝ), ‖a‖ ≤ h →
  ∫ ω, Real.exp (N * (a * z N ω).re) ∂(μ N) ≤ sourceZ (μ N) h N (z N))

include hz hC hφ hrot in
/-- The upper bound for one site. -/
theorem eventually_siteZ_lt (hb : 0 ≤ b) (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.log (siteZ (μ N) b α N (z N)) / (N : ℝ) ^ 2 <
      meanFieldSup φ b α + 3 * ε := by
  -- a finite net of the unit disc
  set δ := √(ε / (b + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : b * δ ^ 2 ≤ ε := by
    rw [hδ, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨t, ht, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) 1) hδ0
  have hne : t.Nonempty := by
    have h1 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    obtain ⟨v, hv, -⟩ := Set.mem_iUnion₂.mp (hcov h1)
    exact ⟨v, hv⟩
  let s : Finset ℂ := htf.toFinset
  have hs (v) (hv : v ∈ s) : ‖v‖ ≤ 1 := by
    simpa using ht (htf.mem_toFinset.mp hv)
  have hs0 : 0 < s.card := card_pos.mpr (htf.toFinset_nonempty.mpr hne)
  -- the sources
  have h1 : ∀ᶠ N : ℕ in atTop, ∀ v ∈ s,
      Real.log (sourceZ (μ N) (α + 2 * b * ‖v‖) N (z N)) / (N : ℝ) ^ 2 <
        φ (α + 2 * b * ‖v‖) + ε :=
    (Filter.eventually_all_finset s).mpr fun v _ ↦
      (hφ _ (by positivity)).eventually_lt_const (lt_add_of_pos_right _ hε)
  have h2 : Tendsto (fun N : ℕ ↦ Real.log s.card / (N : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  filter_upwards [h1, h2.eventually_lt_const hε, eventually_gt_atTop 0] with N h3 h4 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set M := meanFieldSup φ b α with hM
  have hre (a : ℂ) : Measurable fun ω ↦ N * (a * z N ω).re :=
    (Complex.measurable_re.comp ((hz N).const_mul a)).const_mul _
  have hreB (a : ℂ) (ω) : |N * (a * z N ω).re| ≤ N * (‖a‖ * N) := by
    rw [abs_mul, abs_of_pos hN0]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) hN0.le
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC N ω) (norm_nonneg _)
  let a : ℂ → ℂ := fun v ↦ α + 2 * b * conj v
  have ha (v : ℂ) : ‖a v‖ ≤ α + 2 * b * ‖v‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_of_nonneg hα.le]
    · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hb]
      simp
  -- the pointwise bound
  have hpt (ω) : Real.exp (b * ‖z N ω‖ ^ 2 + N * α * (z N ω).re) ≤
      ∑ v ∈ s, Real.exp (N ^ 2 * (ε - b * ‖v‖ ^ 2)) * Real.exp (N * (a v * z N ω).re) := by
    have hw : z N ω / N ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_natCast]
      exact div_le_one_of_le₀ (hC N ω) hN0.le
    obtain ⟨v, hv, hvw⟩ := Set.mem_iUnion₂.mp (hcov hw)
    have hvw' : ‖z N ω / N - v‖ ^ 2 ≤ δ ^ 2 := by
      rw [Metric.mem_ball, dist_eq_norm] at hvw
      exact pow_le_pow_left₀ (norm_nonneg _) hvw.le 2
    have h5 : ‖z N ω‖ ^ 2 = 2 * N * (conj v * z N ω).re - N ^ 2 * ‖v‖ ^ 2 +
        N ^ 2 * ‖z N ω / N - v‖ ^ 2 := by
      have e1 : z N ω = N * (z N ω / N) := by
        have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
      set w := z N ω / N
      rw [e1, norm_mul, Complex.norm_natCast]
      simp only [← Complex.normSq_eq_norm_sq, mul_pow, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have h6 : b * ‖z N ω‖ ^ 2 + N * α * (z N ω).re ≤
        N ^ 2 * (ε - b * ‖v‖ ^ 2) + N * (a v * z N ω).re := by
      have e2 : (a v * z N ω).re = α * (z N ω).re + 2 * b * (conj v * z N ω).re := by
        simp only [a, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvw' hb)
        (sq_nonneg (N : ℝ))
      have h8 := mul_le_mul_of_nonneg_left hδ1 (sq_nonneg (N : ℝ))
      rw [h5, e2]
      linarith
    refine le_trans ?_ (single_le_sum (f := fun v ↦ Real.exp (N ^ 2 * (ε - b * ‖v‖ ^ 2)) *
      Real.exp (N * (a v * z N ω).re)) (fun v _ ↦ by positivity) (htf.mem_toFinset.mpr hv))
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr h6
  have hSm : Measurable fun ω ↦ b * ‖z N ω‖ ^ 2 + N * α * (z N ω).re :=
    (((hz N).norm.pow_const 2).const_mul _).add
      ((Complex.measurable_re.comp (hz N)).const_mul _)
  have hSb (ω) : |b * ‖z N ω‖ ^ 2 + N * α * (z N ω).re| ≤ |b| * (N : ℝ) ^ 2 + |N * α| * N := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z N ω‖)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC N ω) 2) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC N ω)) (abs_nonneg _)
  have hsite : siteZ (μ N) b α N (z N) ≤ s.card * Real.exp (N ^ 2 * (M + 2 * ε)) := by
    have hI (v : ℂ) := integrable_exp_of_bounded (μ N) (hre (a v)) (hreB (a v))
    calc siteZ (μ N) b α N (z N)
        ≤ ∫ ω, ∑ v ∈ s, Real.exp (N ^ 2 * (ε - b * ‖v‖ ^ 2)) *
            Real.exp (N * (a v * z N ω).re) ∂(μ N) :=
          integral_mono (integrable_exp_of_bounded (μ N) hSm hSb)
            (integrable_finsetSum _ fun v _ ↦ (hI v).const_mul _) hpt
      _ = ∑ v ∈ s, Real.exp (N ^ 2 * (ε - b * ‖v‖ ^ 2)) *
            ∫ ω, Real.exp (N * (a v * z N ω).re) ∂(μ N) := by
          rw [integral_finsetSum _ fun v _ ↦ (hI v).const_mul _]
          exact sum_congr rfl fun v _ ↦ integral_const_mul _ _
      _ ≤ ∑ _v ∈ s, Real.exp (N ^ 2 * (M + 2 * ε)) := by
          refine sum_le_sum fun v hv ↦ ?_
          have g1 := hrot N (a v) _ (ha v)
          have g2 := h3 v hv
          have g3 := sourceZ_pos (μ N) (hz N) (hC N) (α + 2 * b * ‖v‖) N
          rw [div_lt_iff₀ (by positivity), Real.log_lt_iff_lt_exp g3] at g2
          have g4 : φ (α + 2 * b * ‖v‖) - b * ‖v‖ ^ 2 ≤ M :=
            le_ciSup (bddAbove_meanField μ hz hC hφ hb hα) ⟨‖v‖, norm_nonneg v, hs v hv⟩
          calc _ ≤ Real.exp (N ^ 2 * (ε - b * ‖v‖ ^ 2)) *
                Real.exp ((φ (α + 2 * b * ‖v‖) + ε) * N ^ 2) := by
                gcongr; exact g1.trans g2.le
            _ ≤ _ := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have := mul_le_mul_of_nonneg_left g4 (sq_nonneg (N : ℝ))
                linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hpos : 0 < siteZ (μ N) b α N (z N) :=
    integral_exp_pos (integrable_exp_of_bounded (μ N) hSm hSb)
  have h5 := Real.log_le_log hpos hsite
  rw [Real.log_mul (by exact_mod_cast hs0.ne') (Real.exp_pos _).ne', Real.log_exp] at h5
  rw [div_lt_iff₀ (by positivity)] at h4 ⊢
  linarith

include hz hC hφ hrot in
/-- **Mean-field theory is exact at large `N`** for the real action on every finite set of sites
with nonnegative couplings of row and column sums `b`. -/
theorem tendsto_log_lattice {Λ : Type*} [Fintype Λ] [Nonempty Λ] {J : Λ → Λ → ℝ}
    (hJ : ∀ x y, 0 ≤ J x y) (h1 : ∀ x, ∑ y, J x y = b) (h2 : ∀ y, ∑ x, J x y = b) (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ Real.log (latticeZ (μ N) J α N (z N)) / (N : ℝ) ^ 2) atTop
      (𝓝 (Fintype.card Λ * meanFieldSup φ b α)) := by
  have hb : 0 ≤ b := by
    obtain ⟨x⟩ := ‹Nonempty Λ›
    exact h1 x ▸ sum_nonneg fun y _ ↦ hJ x y
  have hΛ : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  rw [tendsto_order]
  constructor
  · intro c hc
    have h3 : c / Fintype.card Λ < meanFieldSup φ b α := by rwa [div_lt_iff₀' hΛ]
    obtain ⟨⟨v, v0, v1⟩, hv⟩ := exists_lt_of_lt_ciSup h3
    change c / Fintype.card Λ < φ (α + 2 * b * v) - b * v ^ 2 at hv
    rw [div_lt_iff₀' hΛ] at hv
    have h4 := ((hφ (α + 2 * b * v) (by positivity)).sub_const (b * v ^ 2)).const_mul
      (Fintype.card Λ : ℝ)
    filter_upwards [h4.eventually_const_lt hv, eventually_gt_atTop 0] with N h5 hN
    refine h5.trans_le ?_
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h6 := lattice_ge (μ N) (hz N) (hC N) (α := α) (n := N) hJ h1 h2 hb v
    have hS := sourceZ_pos (μ N) (hz N) (hC N) (α + 2 * b * v) N
    have h7 := Real.log_le_log (by positivity) h6
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h7
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h7
    field_simp
    ring
  · intro c hc
    have h3 : meanFieldSup φ b α < c / Fintype.card Λ := by rwa [lt_div_iff₀' hΛ]
    set ε := (c / Fintype.card Λ - meanFieldSup φ b α) / 3 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    filter_upwards [eventually_siteZ_lt μ hz hC hφ hrot hb hα hε0, eventually_gt_atTop 0]
      with N h4 hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h5 := Real.log_le_log (latticeZ_pos (μ N) (hz N) (hC N))
      (lattice_le (μ N) (hz N) (hC N) (α := α) (n := N) hJ h1 h2)
    rw [Real.log_pow] at h5
    have h6 : meanFieldSup φ b α + 3 * ε = c / Fintype.card Λ := by rw [hε]; ring
    rw [h6, lt_div_iff₀' hΛ] at h4
    refine lt_of_le_of_lt ?_ h4
    rw [mul_div_assoc']
    gcongr

end Limit

end LGT.OneLink
