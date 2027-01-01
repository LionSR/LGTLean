/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GapNormBound
import LGTLean.Net.GNSFlow
import LGTLean.Net.GeneratorGap
import LGTLean.Net.GroundFlow
import LGTLean.Net.LaplaceResolvent
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Distributions.Exponential

/-!
# A bound for the gap from time averages of a correlation function

Let `V t = e^{-itA}` be a unitary group with `A Ω = 0`, `‖Ω‖ = 1`, and let `v` be orthogonal to
`Ω`. For a probability measure `ν` of times let `S_ν v = ∫ V(t) v dν(t)`
(`ManyBody.UnitaryFlow.average`), so that `‖S_ν v‖² = ∬ ⟨v, V(t - s) v⟩ dν(s) dν(t)` is an average
of the correlation function of `v`.
For the law `ν = ν_n` of a sum of `n` independent exponential times of rate `μ`
(`ManyBody.waitingTime`), `S_ν = (1 + iA/μ)^{-n}`, and we prove:

* **an upper bound for the gap** (`ManyBody.UnitaryFlow.norm_average_sq_mul_le`): if the spectrum of
  `A` has a gap `D` above the simple eigenvalue `0`, then `‖S_ν v‖² (1 + D²/μ²)^n ≤ ‖v‖²`, that is
  `D² ≤ μ² ((‖v‖² / ‖S_ν v‖²)^{1/n} - 1)`. Nothing is assumed about the overlap of `v` with the
  lowest excitations, and the spectrum may be unbounded;
* **the bound is close to the excitation energy if the overlap is known**
  (`ManyBody.UnitaryFlow.norm_starProjection_sq_le`): if `K` is an invariant subspace on which
  `‖A x‖ ≤ E ‖x‖`, then `‖P_K v‖² ≤ (1 + E²/μ²)^n ‖S_ν v‖²`. With an overlap `p = ‖P_K v‖²` the
  upper bound for `1 + D²/μ²` is at most `(1 + E²/μ²) (‖v‖²/p)^{1/n}`, and the last factor tends
  to `1`;
* **finitely many times** (`ManyBody.UnitaryFlow.exists_quadrature`): for every `ε > 0` there are a
  step `τ` and a number `N` such that `Σ_{i,k<N} p_i p_k ⟨v, V((k-i)τ) v⟩`, with the weights
  `p_i = ν([iτ, (i+1)τ))`, differs from `‖S_ν v‖²` by at most `ε`. The error for given `τ` and `N`
  is explicit in the modulus of continuity of `t ↦ V(t) v`
  (`ManyBody.UnitaryFlow.norm_average_sub_sum_le`).

For the Hilbert space of an invariant state `ω` and `v = X Ω - ω(X) Ω` the correlation function is
`ω(X† τ_{-t}(X)) - |ω(X)|²` (`ManyBody.IsStateFlow.inner_excitationVector`).

A lower bound for the gap does not follow from finitely many values of correlation functions.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

/-- **The law of the sum of `n` independent exponential times** of rate `μ`. -/
def waitingTime (μ : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => Measure.conv (expMeasure μ) (waitingTime μ n)

theorem isProbabilityMeasure_waitingTime {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    IsProbabilityMeasure (waitingTime μ n) := by
  induction n with
  | zero => rw [waitingTime]; infer_instance
  | succ n ih =>
    have := isProbabilityMeasure_expMeasure hμ
    rw [waitingTime]
    infer_instance

theorem expMeasure_Iio {μ : ℝ} : expMeasure μ (Iio 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos (r := μ) le_rfl

/-- The times are nonnegative. -/
theorem waitingTime_Iio {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : waitingTime μ n (Iio 0) = 0 := by
  induction n with
  | zero => rw [waitingTime, Measure.dirac_apply' _ measurableSet_Iio]; simp
  | succ n ih =>
    have := isProbabilityMeasure_expMeasure hμ
    have := isProbabilityMeasure_waitingTime hμ n
    rw [waitingTime, Measure.conv, Measure.map_apply measurable_add measurableSet_Iio]
    refine measure_mono_null (t := Iio 0 ×ˢ univ ∪ univ ×ˢ Iio 0) (fun p hp ↦ ?_) ?_
    · by_contra hcon
      simp only [mem_union, mem_prod, mem_Iio, mem_univ, and_true, true_and, not_or, not_lt] at hcon
      have h1 : p.1 + p.2 < 0 := hp
      linarith [hcon.1, hcon.2]
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, expMeasure_Iio, zero_mul]
      · rw [Measure.prod_prod, ih, mul_zero]

/-- **The spectrum below a number `D`.** If an operator with a gap has no spectrum in the open
interval `(0, D)`, it has the gap `D`. -/
theorem IsGappedOperator.of_forall_notMem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E} {Δ D : ℝ}
    (h : IsGappedOperator A 0 Δ) (hD : 0 < D)
    (hA : ∀ e : ℝ, Δ ≤ e → e < D → (e : ℂ) ∉ spectrumSet A) :
    IsGappedOperator A 0 D :=
  ⟨h.isSelfAdjoint, h.mem_spectrumSet, h.exists_ground, hD, fun z hz hz0 ↦ by
    obtain ⟨t, rfl, ht⟩ := h.exists_le z hz hz0
    rw [zero_add] at ht
    exact ⟨t, rfl, by rw [zero_add]; exact not_lt.1 fun h' ↦ hA t ht h' hz⟩⟩

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : UnitaryFlow E)

/-- **The average of the orbit** `∫ V(t) v dν(t)`. -/
def average (ν : Measure ℝ) (v : E) : E := ∫ t, V t v ∂ν

variable {V} {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem integrable_orbit (v : E) : Integrable (fun t ↦ V t v) ν :=
  (integrable_const ‖v‖).mono' (V.continuous v).aestronglyMeasurable
    (.of_forall fun t ↦ ((V t).norm_map v).le)

theorem norm_average_le (v : E) : ‖V.average ν v‖ ≤ ‖v‖ := by
  refine (norm_integral_le_of_norm_le_const (.of_forall fun t ↦ ((V t).norm_map v).le)).trans_eq ?_
  simp

variable [CompleteSpace E]

theorem inner_average (x v : E) : ⟪x, V.average ν v⟫_ℂ = ∫ t, ⟪x, V t v⟫_ℂ ∂ν :=
  ((innerSL ℂ x).integral_comp_comm (integrable_orbit v)).symm

/-- The average over a convolution is the average of the average. -/
theorem average_conv (v : E) :
    V.average (Measure.conv ν ν') v = V.average ν (V.average ν' v) := by
  have hc : Continuous fun p : ℝ × ℝ ↦ V (p.1 + p.2) v := (V.continuous v).comp (by fun_prop)
  rw [average, Measure.conv, integral_map (by fun_prop) (V.continuous v).aestronglyMeasurable,
    integral_prod _ ((integrable_const ‖v‖).mono' hc.aestronglyMeasurable
      (.of_forall fun p ↦ ((V _).norm_map v).le)), average]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [V.map_add, average]
  exact (V s).toContinuousLinearMap.integral_comp_comm (integrable_orbit v)

omit [CompleteSpace E] in
/-- **The average over an exponential time** is the resolvent `μ (μ + iA)⁻¹`. -/
theorem average_expMeasure {μ : ℝ} (hμ : 0 < μ) (v : E) :
    V.average (expMeasure μ) v = (μ : ℂ) • V.laplace μ v := by
  rw [average, expMeasure, gammaMeasure]
  have h1 := integral_withDensity_eq_integral_toReal_smul (μ := volume)
    (f := gammaPDF 1 μ) (measurable_exponentialPDFReal μ).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) fun t ↦ V t v
  rw [h1, laplace, ← integral_smul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
  have h2 := exponentialPDF_eq μ t
  rw [show gammaPDF 1 μ t = exponentialPDF μ t from rfl, h2]
  rcases lt_or_gt_of_ne ht with h3 | h3
  · rw [indicator_of_notMem (by simpa using h3.le)]
    simp [not_le.2 h3]
  · rw [indicator_of_mem h3]
    simp only [h3.le, ite_true]
    rw [ENNReal.toReal_ofReal (by positivity), smul_smul, ← Complex.coe_smul]
    push_cast
    rfl

variable {Ω v : E} {μ D : ℝ}

theorem average_dirac_zero (v : E) : V.average (Measure.dirac 0) v = v := by
  rw [average, integral_dirac, V.map_zero]

/-- The averages of a vector orthogonal to a fixed vector are orthogonal to it. -/
theorem inner_average_eq_zero (hV : ∀ t, V t Ω = Ω) (hv : ⟪Ω, v⟫_ℂ = 0) :
    ⟪Ω, V.average ν v⟫_ℂ = 0 := by
  rw [inner_average]
  refine (integral_congr_ae (.of_forall fun t ↦ ?_)).trans (integral_zero _ _)
  change ⟪Ω, V t v⟫_ℂ = 0
  rw [← hv, ← (V t).inner_map_map Ω v, hV]

/-- `‖v‖² = ‖x‖² + ‖A x‖²/μ²` for `x = (1 + iA/μ)⁻¹ v`. -/
theorem norm_sq_eq_average_expMeasure (hμ : 0 < μ) (v : E) :
    ∃ y, (V.average (expMeasure μ) v, y) ∈ V.generator.graph ∧
      ‖v‖ ^ 2 = ‖V.average (expMeasure μ) v‖ ^ 2 + ‖y‖ ^ 2 / μ ^ 2 := by
  have hz : 0 < ((μ : ℝ) : ℂ).re := by simpa using hμ
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
  have h1 := V.generator.graph.smul_mem (μ : ℂ) (laplace_mem_graph (V := V) hz v)
  rw [Prod.smul_mk, ← average_expMeasure hμ] at h1
  set x := V.average (expMeasure μ) v with hx
  set y := (μ : ℂ) • Complex.I • (x - v) with hy
  refine ⟨y, h1, ?_⟩
  have h2 : v = x + (Complex.I * (μ : ℂ)⁻¹) • y := by
    rw [hy, smul_smul, smul_smul]
    have h3 : Complex.I * (μ : ℂ)⁻¹ * μ * Complex.I = -1 := by
      field_simp
      exact Complex.I_sq
    rw [h3, neg_one_smul, neg_sub, add_sub_cancel]
  have h4 : (⟪x, (Complex.I * (μ : ℂ)⁻¹) • y⟫_ℂ).re = 0 := by
    have h5 := im_inner_eq_zero h1
    rw [inner_smul_right, ← Complex.ofReal_inv, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul,
      h5, mul_zero, neg_zero]
  conv_lhs => rw [h2, @norm_add_sq ℂ]
  change _ + 2 * (⟪x, (Complex.I * (μ : ℂ)⁻¹) • y⟫_ℂ).re + _ = _
  rw [h4, norm_smul, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hμ.le, mul_pow, inv_pow]
  ring

/-- **The gap from a time average of the correlation function.** Let the generator of `V` have the
simple eigenvalue `0` with the eigenvector `Ω` and the rest of its spectrum in `[D, ∞)`, and let `v`
be orthogonal to `Ω`. The average over the sum of `n` exponential times of rate `μ` satisfies
`‖S v‖² (1 + D²/μ²)^n ≤ ‖v‖²`. -/
theorem norm_average_sq_mul_le (hgap : IsGappedOperator V.generator 0 D) (hΩ : ‖Ω‖ = 1)
    (hV : ∀ t, V t Ω = Ω) (hμ : 0 < μ) (hv : ⟪Ω, v⟫_ℂ = 0) (n : ℕ) :
    ‖V.average (waitingTime μ n) v‖ ^ 2 * (1 + D ^ 2 / μ ^ 2) ^ n ≤ ‖v‖ ^ 2 := by
  have h0 := mem_generator_graph_zero_iff.2 hV
  induction n with
  | zero => rw [waitingTime, average_dirac_zero, pow_zero, mul_one]
  | succ n ih =>
    have := isProbabilityMeasure_expMeasure hμ
    have := isProbabilityMeasure_waitingTime hμ n
    rw [waitingTime, average_conv]
    set w := V.average (waitingTime μ n) v
    have hw : ⟪Ω, w⟫_ℂ = 0 := inner_average_eq_zero hV hv
    obtain ⟨y, hy, h1⟩ := norm_sq_eq_average_expMeasure (V := V) hμ w
    have h2 := hgap.mul_norm_le hΩ h0 hy (inner_average_eq_zero hV hw)
    set x := V.average (expMeasure μ) w
    have hD := hgap.gap_pos
    have h3 : ‖x‖ ^ 2 * (1 + D ^ 2 / μ ^ 2) ≤ ‖w‖ ^ 2 := by
      rw [h1]
      have h4 : (D * ‖x‖) ^ 2 / μ ^ 2 ≤ ‖y‖ ^ 2 / μ ^ 2 := by gcongr
      calc _ = ‖x‖ ^ 2 + (D * ‖x‖) ^ 2 / μ ^ 2 := by ring
        _ ≤ _ := by gcongr
    calc _ = ‖x‖ ^ 2 * (1 + D ^ 2 / μ ^ 2) * (1 + D ^ 2 / μ ^ 2) ^ n := by ring
      _ ≤ ‖w‖ ^ 2 * (1 + D ^ 2 / μ ^ 2) ^ n := by gcongr
      _ ≤ _ := ih

/-- **The averages of a state with a known overlap.** Let `K` be a closed subspace that the flow
preserves and on which `‖A x‖ ≤ E ‖x‖`. Then `‖P_K v‖² ≤ (1 + E²/μ²)^n ‖S v‖²`. -/
theorem norm_starProjection_sq_le {K : Submodule ℂ E} [K.HasOrthogonalProjection]
    (hK : V.Preserves K) {e : ℝ} (hKe : ∀ x y, (x, y) ∈ V.generator.graph → x ∈ K → ‖y‖ ≤ e * ‖x‖)
    (hμ : 0 < μ) (v : E) (n : ℕ) :
    ‖K.starProjection v‖ ^ 2 ≤
      (1 + e ^ 2 / μ ^ 2) ^ n * ‖V.average (waitingTime μ n) v‖ ^ 2 := by
  have hcomm : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : E),
      K.starProjection (V.average ν x) = V.average ν (K.starProjection x) := fun ν _ x ↦ by
    rw [average, ← K.starProjection.integral_comp_comm (integrable_orbit x), average]
    exact integral_congr_ae (.of_forall fun t ↦ hK.starProjection_apply t x)
  suffices h : ‖K.starProjection v‖ ^ 2 ≤
      (1 + e ^ 2 / μ ^ 2) ^ n * ‖K.starProjection (V.average (waitingTime μ n) v)‖ ^ 2 by
    refine h.trans ?_
    gcongr
    exact K.norm_starProjection_apply_le _
  induction n with
  | zero => rw [waitingTime, average_dirac_zero, pow_zero, one_mul]
  | succ n ih =>
    have := isProbabilityMeasure_expMeasure hμ
    have := isProbabilityMeasure_waitingTime hμ n
    rw [waitingTime, average_conv, hcomm (expMeasure μ)]
    set w := K.starProjection (V.average (waitingTime μ n) v) with hw
    obtain ⟨y, hy, h1⟩ := norm_sq_eq_average_expMeasure (V := V) hμ w
    have hxK : V.average (expMeasure μ) w ∈ K := by
      rw [hw, ← hcomm]
      exact K.starProjection_apply_mem _
    have h2 := hKe _ _ hy hxK
    set x := V.average (expMeasure μ) w
    have h3 : ‖w‖ ^ 2 ≤ (1 + e ^ 2 / μ ^ 2) * ‖x‖ ^ 2 := by
      rw [h1]
      have h4 : ‖y‖ ^ 2 / μ ^ 2 ≤ (e * ‖x‖) ^ 2 / μ ^ 2 := by gcongr
      calc _ ≤ ‖x‖ ^ 2 + (e * ‖x‖) ^ 2 / μ ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ (1 + e ^ 2 / μ ^ 2) ^ n * ‖w‖ ^ 2 := ih
      _ ≤ (1 + e ^ 2 / μ ^ 2) ^ n * ((1 + e ^ 2 / μ ^ 2) * ‖x‖ ^ 2) := by gcongr
      _ = _ := by ring

/-! ### Finitely many times -/

/-- The weight `ν([iτ, (i+1)τ))` of the time `iτ`. -/
def timeWeight (ν : Measure ℝ) (τ : ℝ) (i : ℕ) : ℝ := ν.real (Ico (i * τ) ((i + 1 : ℕ) * τ))

omit [IsProbabilityMeasure ν] in
theorem timeWeight_nonneg (τ : ℝ) (i : ℕ) : 0 ≤ timeWeight ν τ i := measureReal_nonneg

omit [CompleteSpace E] in
/-- The weights add up to at most `1`. -/
theorem sum_timeWeight_le {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) :
    ∑ i ∈ Finset.range N, timeWeight ν τ i ≤ 1 := by
  have h1 : ∑ i ∈ Finset.range N, timeWeight ν τ i = ν.real (Ico 0 (N * τ)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hN : (N : ℝ) * τ ≤ (N + 1 : ℕ) * τ := by push_cast; nlinarith
      rw [Finset.sum_range_succ, ih, timeWeight, ← measureReal_union _ measurableSet_Ico,
        Ico_union_Ico_eq_Ico (by positivity) hN]
      exact Set.disjoint_left.2 fun t (h : t ∈ Ico _ _) h' ↦ absurd h.2 (not_lt.2 h'.1)
  exact h1.trans_le measureReal_le_one

/-- **The average as a sum over finitely many times**, for a measure on the nonnegative times: the
error is `θ + ν([Nτ, ∞)) ‖v‖`, with `‖V(u) v - v‖ ≤ θ` for `0 ≤ u ≤ τ`. -/
theorem norm_average_sub_sum_le (hν : ν (Iio 0) = 0) {τ θ : ℝ} (hτ : 0 ≤ τ) (hθ0 : 0 ≤ θ)
    (hθ : ∀ u, 0 ≤ u → u ≤ τ → ‖V u v - v‖ ≤ θ) (N : ℕ) :
    ‖V.average ν v - ∑ i ∈ Finset.range N, (timeWeight ν τ i : ℂ) • V (i * τ) v‖ ≤
      θ + ν.real (Ici (N * τ)) * ‖v‖ := by
  have hint : ∀ s : Set ℝ, IntegrableOn (fun t ↦ V t v) s ν := fun s ↦
    (integrable_orbit v).integrableOn
  have h1 : ∀ N : ℕ, ‖(∫ t in Ico 0 (N * τ), V t v ∂ν) -
      ∑ i ∈ Finset.range N, (timeWeight ν τ i : ℂ) • V (i * τ) v‖ ≤
        θ * ν.real (Ico 0 (N * τ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hN : (N : ℝ) * τ ≤ (N + 1 : ℕ) * τ := by push_cast; nlinarith
      have hu : Ico 0 (((N + 1 : ℕ) : ℝ) * τ) = Ico 0 (N * τ) ∪ Ico (N * τ) ((N + 1 : ℕ) * τ) :=
        (Ico_union_Ico_eq_Ico (by positivity) hN).symm
      have hd : Disjoint (Ico 0 ((N : ℝ) * τ)) (Ico (N * τ) ((N + 1 : ℕ) * τ)) :=
        by
          refine Set.disjoint_left.2 fun t (h : t ∈ Ico _ _) h' ↦ absurd h.2 (not_lt.2 h'.1)
      rw [hu, setIntegral_union hd measurableSet_Ico (hint _) (hint _), Finset.sum_range_succ,
        measureReal_union hd measurableSet_Ico, add_sub_add_comm, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ih ?_)
      have h2 : (timeWeight ν τ N : ℂ) • V (N * τ) v =
          ∫ _ in Ico (N * τ) ((N + 1 : ℕ) * τ), V (N * τ) v ∂ν := by
        rw [setIntegral_const, timeWeight, Complex.coe_smul]
      rw [h2, ← integral_sub (hint _) (integrable_const _)]
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top ν _) fun t ht ↦ ?_
      have h3 : V t v = V (N * τ) (V (t - N * τ) v) := by rw [← V.map_add, add_sub_cancel]
      rw [h3, ← map_sub, (V _).norm_map]
      refine hθ _ (sub_nonneg.2 ht.1) ?_
      have h4 := ht.2
      push_cast at h4
      linarith
  have h2 : V.average ν v =
      (∫ t in Ico 0 (N * τ), V t v ∂ν) + ∫ t in Ici (N * τ), V t v ∂ν := by
    have h0 : (0 : ℝ) ≤ N * τ := by positivity
    have hd : Disjoint (Ico 0 (N * τ)) (Ici (N * τ)) :=
      Set.disjoint_left.2 fun t (h : t ∈ Ico _ _) h' ↦ absurd h.2 (not_lt.2 h')
    rw [← setIntegral_union hd measurableSet_Ici (hint _) (hint _),
      Ico_union_Ici_eq_Ici h0,
      average, ← integral_add_compl measurableSet_Ici (integrable_orbit v), compl_Ici,
      setIntegral_measure_zero _ hν, add_zero]
  rw [h2, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ((h1 N).trans ?_) ?_)
  · exact mul_le_of_le_one_right hθ0 measureReal_le_one
  · rw [mul_comm (ν.real _)]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top ν _)
      fun t _ ↦ ((V t).norm_map v).le

omit [CompleteSpace E] [IsProbabilityMeasure ν] in
/-- The norm of a sum over finitely many times in terms of the correlation function. -/
theorem norm_sum_orbit_sq (p : ℕ → ℝ) (τ : ℝ) (v : E) (N : ℕ) :
    ((‖∑ i ∈ Finset.range N, (p i : ℂ) • V (i * τ) v‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (p i * p k : ℂ) * ⟪v, V ((k - i) * τ) v⟫_ℂ := by
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
    (∑ i ∈ Finset.range N, (p i : ℂ) • V (i * τ) v)).symm.trans ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, V.inner_apply_left, ← V.map_add,
    mul_assoc, show -(i * τ) + k * τ = (k - i) * τ by ring]

/-- **Finitely many values of the correlation function suffice** for the average, up to any `ε`. The
times are the differences of `0, τ, …, (N-1)τ`, and the weights are products of the weights of these
times. -/
theorem exists_quadrature (hν : ν (Iio 0) = 0) (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ, ‖((‖V.average ν v‖ ^ 2 : ℝ) : ℂ) -
      ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (timeWeight ν τ i * timeWeight ν τ k : ℂ) * ⟪v, V ((k - i) * τ) v⟫_ℂ‖ ≤ ε := by
  -- the error of the vector
  set c := 2 * ‖v‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  set θ := min (ε / c) 1 / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨τ, hτ, hτθ⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ u, 0 ≤ u → u ≤ τ → ‖V u v - v‖ ≤ θ := by
    have h1 : Continuous fun u ↦ ‖V u v - v‖ := ((V.continuous v).sub continuous_const).norm
    have h2 := h1.tendsto 0
    simp only [V.map_zero, sub_self, norm_zero] at h2
    obtain ⟨τ, hτ, h3⟩ := Metric.eventually_nhds_iff.1 (h2.eventually_le_const hθ0)
    refine ⟨τ / 2, half_pos hτ, fun u hu hu' ↦ h3 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu]
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ν.real (Ici (N * τ)) * ‖v‖ ≤ θ := by
    have h1 : Tendsto (fun N : ℕ ↦ ν (Ici (N * τ))) atTop (𝓝 0) := by
      have h2 := tendsto_measure_iInter_atTop (μ := ν) (s := fun N : ℕ ↦ Ici (N * τ))
        (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
        (fun a b hab ↦ Ici_subset_Ici.2 (by gcongr)) ⟨0, measure_ne_top _ _⟩
      have h3 : ⋂ N : ℕ, Ici ((N : ℝ) * τ) = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (t / τ)
        rw [div_lt_iff₀ hτ] at hN
        exact absurd (mem_iInter.1 ht N) (not_le.2 hN)
      rwa [h3, measure_empty] at h2
    have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).mul_const ‖v‖
    rw [ENNReal.toReal_zero, zero_mul] at h2
    exact (h2.eventually_le_const hθ0).exists
  refine ⟨τ, hτ, N, ?_⟩
  have h1 := norm_average_sub_sum_le hν hτ.le hθ0.le hτθ N
  rw [← norm_sum_orbit_sq (V := V)]
  set x := V.average ν v
  set y := ∑ i ∈ Finset.range N, (timeWeight ν τ i : ℂ) • V (i * τ) v
  have h2 : ‖x - y‖ ≤ min (ε / c) 1 := h1.trans (by linarith)
  have h3 : ‖x‖ ≤ ‖v‖ := norm_average_le v
  have h4 : ‖y‖ ≤ ‖v‖ + 1 := by
    have h5 := norm_sub_norm_le y x
    rw [norm_sub_rev] at h5
    linarith [min_le_right (ε / c) 1]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity)]
  calc _ ≤ c * (ε / c) := by
        refine mul_le_mul (by linarith) ?_ (abs_nonneg _) hc0.le
        exact (abs_norm_sub_norm_le x y).trans (h2.trans (min_le_left _ _))
    _ = ε := mul_div_cancel₀ ε hc0.ne'

end UnitaryFlow

/-! ### The correlation functions of an invariant state -/

section State

open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {ω : A →ₚ[ℂ] ℂ}

variable (ω) in
/-- The vector `X Ω - ω(X) Ω` in the Hilbert space of the state `ω`. -/
def excitationVector (X : A) : ω.GNS := gnsVector ω X - ω X • gnsVector ω 1

private theorem inner_gnsVector_one (X : A) : ⟪gnsVector ω 1, gnsVector ω X⟫_ℂ = ω X := by
  rw [inner_gnsVector, star_one, one_mul]

theorem inner_excitationVector_eq_zero (h1 : ω 1 = 1) (X : A) :
    ⟪gnsVector ω 1, excitationVector ω X⟫_ℂ = 0 := by
  rw [excitationVector, inner_sub_right, inner_smul_right, inner_gnsVector_one,
    inner_gnsVector_one, h1, mul_one, sub_self]

/-- **The connected correlation function** `ω(X† τ_{-t}(X)) - |ω(X)|²` is that of the vector
`X Ω - ω(X) Ω`. -/
theorem IsStateFlow.inner_excitationVector {τ : ℝ → A →ₗ[ℂ] A} (h : IsStateFlow ω τ)
    (h1 : ω 1 = 1) {X : A} (hX : ∀ t, ω (τ t X) = ω X) (hτ1 : ∀ t, τ t 1 = 1) (t : ℝ) :
    ⟪excitationVector ω X, h.unitaryFlow t (excitationVector ω X)⟫_ℂ =
      ω (star X * τ (-t) X) - ((‖ω X‖ ^ 2 : ℝ) : ℂ) := by
  have h2 : h.unitaryFlow t (excitationVector ω X) =
      gnsVector ω (τ (-t) X) - ω X • gnsVector ω 1 := by
    rw [excitationVector, map_sub, map_smul, h.unitaryFlow_gnsVector, h.unitaryFlow_gnsVector, hτ1]
  have h3 : ⟪excitationVector ω X, gnsVector ω 1⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_excitationVector_eq_zero h1, map_zero]
  rw [h2, inner_sub_right, inner_smul_right, h3, mul_zero, sub_zero, excitationVector,
    inner_sub_left, inner_smul_left, inner_gnsVector_one, hX, inner_gnsVector, Complex.conj_mul',
    Complex.ofReal_pow]

end State

end ManyBody

end
