/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GapNormBound
import LGTLean.Net.VacuumLimitFullSpectrum
import LGTLean.Net.SpectrumDistance
import LGTLean.Net.InvariantSector
import LGTLean.Net.FlowConvergence
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# A function of time with positive and with negative energies is constant

Let `V t = e^{-itH}` be a unitary group whose generator has `0` as a simple lowest eigenvalue, with
the unit vector `Ω`, and a gap. Let

  `⟪y, V t x⟫ = ⟪V t x', y'⟫` for all `t`.

The left side contains the energies `E ≥ 0` in the form `e^{-itE}` and the right side in the form
`e^{itE}`. So both contain the energy `0` only, and

  `⟪y, x⟫ = ⟪y, Ω⟫ ⟪Ω, x⟫`

(`ManyBody.IsGappedOperator.inner_eq_of_two_sided`). The proof is Liouville's theorem for the
Laplace transform `z ↦ ∫_0^∞ e^{-zt} ⟪y, V t x⟫ dt`: with the gap `m` the left side extends it to
the half plane `Im z > -m` and the right side to `Im z < m`, and both extensions are bounded.
-/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Two half planes -/

/-- Two bounded holomorphic functions on overlapping half planes, which agree on a part of the
strip that they have in common, are constant. -/
theorem eq_of_two_half_planes {c C : ℝ} (hc : 0 < c) {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | -c < z.im}) (hG : DifferentiableOn ℂ G {z | z.im < c})
    (hFC : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ C) (hGC : ∀ z : ℂ, z.im ≤ 0 → ‖G z‖ ≤ C)
    (h : ∀ z : ℂ, 0 < z.re → -c < z.im → z.im < c → F z = G z) {z w : ℂ} (hz : 0 ≤ z.im)
    (hw : 0 ≤ w.im) :
    F z = F w := by
  have o1 : IsOpen {z : ℂ | -c < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have o2 : IsOpen {z : ℂ | z.im < c} := isOpen_lt Complex.continuous_im continuous_const
  have hconn : IsPreconnected ({z : ℂ | -c < z.im} ∩ {z : ℂ | z.im < c}) :=
    ((convex_halfSpace_im_gt (-c)).inter (convex_halfSpace_im_lt c)).isPreconnected
  have hFG : EqOn F G ({z : ℂ | -c < z.im} ∩ {z : ℂ | z.im < c}) := by
    have h1 := (hF.mono inter_subset_left).analyticOnNhd (o1.inter o2)
    refine h1.eqOn_of_preconnected_of_eventuallyEq
      ((hG.mono inter_subset_right).analyticOnNhd (o1.inter o2)) hconn (z₀ := 1)
      ⟨by simpa using hc, by simpa using hc⟩ ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0 : ℝ) < (1 : ℂ).re by simp), o1.mem_nhds (show -c < (1 : ℂ).im by simpa using hc),
      o2.mem_nhds (show (1 : ℂ).im < c by simpa using hc)] with z hz h2 h3 using h z hz h2 h3
  set K : ℂ → ℂ := fun z ↦ if 0 ≤ z.im then F z else G z with hK
  have hd : Differentiable ℂ K := fun z ↦ by
    rcases lt_or_ge (-c) z.im with h1 | h1
    · rcases lt_or_ge z.im c with h2 | h2
      · refine ((hF z h1).differentiableAt (o1.mem_nhds h1)).congr_of_eventuallyEq ?_
        filter_upwards [o1.mem_nhds h1, o2.mem_nhds h2] with w h3 h4
        by_cases h5 : 0 ≤ w.im
        · simp only [hK, ite_eq_left h5]
        · simp only [hK, ite_eq_right h5]
          exact (hFG ⟨h3, h4⟩).symm
      · refine ((hF z h1).differentiableAt (o1.mem_nhds h1)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (show (0 : ℝ) < z.im by linarith)] with w h3
        simp only [hK, ite_eq_left (le_of_lt (show (0 : ℝ) < w.im from h3))]
    · have h2 : z.im < 0 := by linarith
      refine ((hG z (show z.im < c by linarith)).differentiableAt
        (o2.mem_nhds (show z.im < c by linarith))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h2] with w h3
      simp only [hK, ite_eq_right (not_le.2 (show w.im < 0 from h3))]
  have hb : Bornology.IsBounded (range K) := isBounded_iff_forall_norm_le.2 ⟨C, by
    rintro _ ⟨z, rfl⟩
    by_cases h5 : 0 ≤ z.im
    · simpa only [hK, ite_eq_left h5] using hFC z h5
    · simpa only [hK, ite_eq_right h5] using hGC z (not_le.1 h5).le⟩
  have h1 := hd.apply_eq_apply_of_bounded hb z w
  simpa only [hK, ite_eq_left hz, ite_eq_left hw] using h1

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {W : UnitaryFlow E} {m : ℝ}

/-! ### The resolvent of a positive generator -/

section Resolvent

variable (hgap : ∀ u w, (u, w) ∈ W.generator.graph → ∀ lam : ℝ, lam < m →
  (m - lam) * ‖u‖ ≤ ‖w - (lam : ℂ) • u‖)
include hgap

omit [CompleteSpace E] in
/-- `(m + Im z) ‖u‖ ≤ ‖(z + iH) u‖`. -/
theorem mul_norm_le_smul_add {z : ℂ} (hz : -m < z.im) {u w : E}
    (h : (u, w) ∈ W.generator.graph) : (m + z.im) * ‖u‖ ≤ ‖z • u + Complex.I • w‖ := by
  have h1 := norm_smul_add_I_smul_sq h z.re (-z.im)
  have h2 : ((z.re : ℂ) - Complex.I * ((-z.im : ℝ) : ℂ)) = z := by
    rw [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm, Complex.re_add_im]
  rw [h2] at h1
  have h3 := hgap u w h (-z.im) (by linarith)
  have h4 : 0 ≤ m - -z.im := by linarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1]
  calc ((m + z.im) * ‖u‖) ^ 2 = ((m - -z.im) * ‖u‖) ^ 2 := by ring
    _ ≤ ‖w - ((-z.im : ℝ) : ℂ) • u‖ ^ 2 := by gcongr
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The equation `(z + iH) u = y` has a solution for `Im z > -m`. -/
theorem exists_mem_graph_smul_add {z : ℂ} (hz : -m < z.im) (y : E) :
    ∃ u w, (u, w) ∈ W.generator.graph ∧ z • u + Complex.I • w = y := by
  have hn : ∀ (z' : ℂ) (u w : E), ‖w - (Complex.I * z') • u‖ = ‖z' • u + Complex.I • w‖ :=
    fun z' u w ↦ by
      have h1 : z' • u + Complex.I • w = Complex.I • (w - (Complex.I * z') • u) := by
        rw [smul_sub, smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul,
          sub_neg_eq_add, add_comm]
      rw [h1, norm_smul, Complex.norm_I, one_mul]
  have h1 : Complex.I * z ∉ spectrumSet W.generator := by
    refine notMem_spectrumSet_of_le W.isSelfAdjoint_generator (c := m + z.im) (by linarith)
      (fun u w h ↦ ?_) fun u w h ↦ ?_
    · rw [hn]
      exact mul_norm_le_smul_add hgap hz h
    · have h2 : (starRingEnd ℂ) (Complex.I * z) = Complex.I * (-(starRingEnd ℂ) z) := by
        rw [map_mul, Complex.conj_I]
        ring
      rw [h2, hn]
      have h3 := mul_norm_le_smul_add hgap (z := -(starRingEnd ℂ) z) (by simpa using hz) h
      simpa using h3
  obtain ⟨u, hu, -⟩ := notMem_spectrumSet_iff.1 h1 (-Complex.I • y)
  refine ⟨u, _, hu, ?_⟩
  rw [smul_add, smul_smul, smul_smul, ← mul_assoc, Complex.I_mul_I, mul_neg, Complex.I_mul_I]
  module

/-- The operator `1 - i (z + 1) (H + i)⁻¹ = -i (z + iH) (H + i)⁻¹` is invertible. -/
theorem isUnit_one_sub_res {z : ℂ} (hz : -m < z.im) :
    IsUnit (1 - (Complex.I * (z + 1)) • W.res) := by
  have hg : ∀ v, (W.res v, v - Complex.I • W.res v) ∈ W.generator.graph := fun v ↦ by
    have := W.isSelfAdjoint_generator.resolventI_mem_graph one_ne_zero v
    rwa [Complex.ofReal_one, one_mul] at this
  have hT : ∀ v, (1 - (Complex.I * (z + 1)) • W.res) v = v - (Complex.I * (z + 1)) • W.res v :=
    fun _ ↦ rfl
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨?_, fun y ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    rw [hT, sub_eq_zero] at hv
    have h1 := mul_norm_le_smul_add hgap hz (hg v)
    have h2 : z • W.res v + Complex.I • (v - Complex.I • W.res v) = 0 := by
      nth_rewrite 2 [hv]
      rw [smul_sub, smul_smul, smul_smul, ← mul_assoc, Complex.I_mul_I]
      module
    rw [h2, norm_zero] at h1
    have h3 : W.res v = 0 := norm_le_zero_iff.1 (by
      have := norm_nonneg (W.res v)
      by_contra! h4
      nlinarith)
    rw [hv, h3, smul_zero]
  · obtain ⟨u, w, huw, hy⟩ := exists_mem_graph_smul_add hgap hz (Complex.I • y)
    have h1 : W.res (w + Complex.I • u) = u := by
      have := W.isSelfAdjoint_generator.resolventI_apply_add one_ne_zero huw
      rwa [Complex.ofReal_one, one_mul] at this
    refine ⟨w + Complex.I • u, ?_⟩
    rw [hT, h1]
    have h2 : y = -Complex.I • (Complex.I • y) := by
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [h2, ← hy, smul_add, smul_smul, smul_smul, neg_mul Complex.I Complex.I, Complex.I_mul_I]
    module

omit hgap in
/-- The inverse of `z + iH`, as `-i (H + i)⁻¹ (1 - i (z + 1) (H + i)⁻¹)⁻¹`. -/
def extendedLaplace (W : UnitaryFlow E) (z : ℂ) : E →L[ℂ] E :=
  -Complex.I • (W.res * Ring.inverse (1 - (Complex.I * (z + 1)) • W.res))

theorem exists_extendedLaplace {z : ℂ} (hz : -m < z.im) (y : E) :
    ∃ w, (W.extendedLaplace z y, w) ∈ W.generator.graph ∧
      z • W.extendedLaplace z y + Complex.I • w = y := by
  set v := Ring.inverse (1 - (Complex.I * (z + 1)) • W.res) y with hv
  have h1 : v - (Complex.I * (z + 1)) • W.res v = y := by
    have h2 := Ring.mul_inverse_cancel _ (isUnit_one_sub_res hgap hz)
    exact congrArg (fun T : E →L[ℂ] E ↦ T y) h2
  have h3 : (W.res v, v - Complex.I • W.res v) ∈ W.generator.graph := by
    have := W.isSelfAdjoint_generator.resolventI_mem_graph one_ne_zero v
    rwa [Complex.ofReal_one, one_mul] at this
  have h4 : W.extendedLaplace z y = -Complex.I • W.res v := rfl
  refine ⟨-Complex.I • (v - Complex.I • W.res v), ?_, ?_⟩
  · rw [h4]
    exact W.generator.graph.smul_mem (-Complex.I) h3
  rw [h4]
  rw [← h1, smul_smul Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  module

theorem norm_extendedLaplace_le {z : ℂ} (hz : -m < z.im) (y : E) :
    (m + z.im) * ‖W.extendedLaplace z y‖ ≤ ‖y‖ := by
  obtain ⟨w, hw, h⟩ := exists_extendedLaplace hgap hz y
  have h1 := mul_norm_le_smul_add hgap hz hw
  rwa [h] at h1

/-- It is the Laplace transform for `Re z > 0`. -/
theorem extendedLaplace_eq {z : ℂ} (hz : -m < z.im) (hz' : 0 < z.re) (y : E) :
    W.extendedLaplace z y = W.laplace z y := by
  obtain ⟨w, hw, h⟩ := exists_extendedLaplace hgap hz y
  have h1 := laplace_apply_of_mem_graph hz' hw
  rw [h] at h1
  exact h1.symm

theorem differentiableOn_extendedLaplace (x y : E) :
    DifferentiableOn ℂ (fun z ↦ ⟪y, W.extendedLaplace z x⟫_ℂ) {z | -m < z.im} := fun z hz ↦ by
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (Complex.I * (z + 1)) • W.res) z := by fun_prop
  have h2 := (differentiableAt_inverse (𝕜 := ℂ) (isUnit_one_sub_res hgap hz)).comp z h1
  have h3 : DifferentiableAt ℂ W.extendedLaplace z :=
    ((differentiableAt_const W.res).mul h2).const_smul (-Complex.I)
  exact ((innerSL ℂ y).differentiableAt.comp z
    (h3.clm_apply (differentiableAt_const x))).differentiableWithinAt

end Resolvent

/-! ### Large and small arguments -/

/-- `η R_η x → x` for `η → ∞`. -/
theorem tendsto_smul_laplace (W : UnitaryFlow E) (x : E) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) • W.laplace η x) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨u, hu, hxu⟩ := Metric.mem_closure_iff.1 (W.dense_domain_generator x) (ε / 4)
    (by positivity)
  obtain ⟨w, huw⟩ := LinearPMap.mem_domain_iff.mp hu
  rw [dist_eq_norm] at hxu
  refine ⟨max 1 (4 * ‖w‖ / ε), fun η hη ↦ ?_⟩
  have h1 : 0 < η := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hη)
  have hz : 0 < ((η : ℂ)).re := by simpa using h1
  have hle : ∀ y, ‖(η : ℂ) • W.laplace η y‖ ≤ ‖y‖ := fun y ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h1.le]
    simpa using norm_laplace_le (V := W) hz y
  have h2 : (η : ℂ) • W.laplace η u - u = -Complex.I • W.laplace η w := by
    have h3 := laplace_apply_of_mem_graph hz huw
    have h4 := laplace_sub (V := W) hz ((η : ℂ) • u + Complex.I • w) (Complex.I • w)
    have hs : ∀ (a : ℂ) (y : E), W.laplace η (a • y) = a • W.laplace η y := fun a y ↦ by
      rw [laplace, laplace, ← integral_smul]
      simp only [map_smul, smul_comm a]
    rw [add_sub_cancel_right, h3, hs, hs] at h4
    rw [h4]
    module
  have h5 : ‖W.laplace η w‖ ≤ ε / 4 := by
    have h6 := norm_laplace_le (V := W) hz w
    have h7 : 4 * ‖w‖ / ε ≤ η := (le_max_right _ _).trans hη
    rw [div_le_iff₀ hε] at h7
    rw [Complex.ofReal_re] at h6
    refine le_of_mul_le_mul_left ?_ h1
    linarith
  have h8 : (η : ℂ) • W.laplace η x - x = (η : ℂ) • W.laplace η (x - u) +
      ((η : ℂ) • W.laplace η u - u) - (x - u) := by
    rw [laplace_sub hz, smul_sub]
    abel
  rw [dist_eq_norm, h8, h2]
  refine (norm_sub_le _ _).trans_lt ?_
  have h9 := norm_add_le ((η : ℂ) • W.laplace η (x - u)) (-Complex.I • W.laplace η w)
  have h10 := hle (x - u)
  rw [norm_smul (-Complex.I), norm_neg, Complex.norm_I, one_mul] at h9
  linarith

/-- The Laplace transform of the two forms of one function of time. -/
theorem inner_laplace_add_div {x x' y y' : E} {k : ℂ}
    (h : ∀ t, ⟪y, W t x⟫_ℂ + k = ⟪W t x', y'⟫_ℂ) {z : ℂ} (hz : 0 < z.re) :
    ⟪y, W.laplace z x⟫_ℂ + k / z =
      (starRingEnd ℂ) ⟪y', W.laplace ((starRingEnd ℂ) z) x'⟫_ℂ := by
  have hz' : 0 < ((starRingEnd ℂ) z).re := by simpa using hz
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have i1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * ⟪y, W t x⟫_ℂ) (Ioi 0) := by
    refine ((innerSL ℂ y).integrable_comp (integrableOn_laplace (V := W) hz x 0)).congr
      (Eventually.of_forall fun t ↦ ?_)
    exact inner_smul_right _ _ _
  have i2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_complex_Ioi
      (show (-z).re < 0 by simpa using hz) 0
  have e2 : ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) = 1 / z := by
    have := integral_exp_mul_complex_Ioi (show (-z).re < 0 by simpa using hz) 0
    simp only [neg_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at this
    rw [this, neg_div_neg_eq]
  rw [inner_laplace hz, inner_laplace hz', ← integral_conj]
  have e3 : ∫ t in Ioi (0 : ℝ), (starRingEnd ℂ) (Complex.exp (-((starRingEnd ℂ) z * t)) *
      ⟪y', W t x'⟫_ℂ) = ∫ t in Ioi (0 : ℝ), (Complex.exp (-(z * t)) * ⟪y, W t x⟫_ℂ +
        Complex.exp (-(z * t)) * k) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [map_mul, inner_conj_symm, ← h t, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_conj,
      Complex.conj_ofReal, mul_add]
  rw [e3, integral_add i1 (i2.mul_const k), integral_mul_const, e2]
  ring

/-- **A function of time with energies `≥ m` and with energies `≤ -m`, up to a constant,
vanishes.** -/
theorem inner_eq_zero_of_two_sided (hm : 0 < m) (hgap : ∀ u w, (u, w) ∈ W.generator.graph →
      ∀ lam : ℝ, lam < m → (m - lam) * ‖u‖ ≤ ‖w - (lam : ℂ) • u‖) {x x' y y' : E} {k : ℂ}
    (h : ∀ t, ⟪y, W t x⟫_ℂ + k = ⟪W t x', y'⟫_ℂ) : ⟪y, x⟫_ℂ = 0 := by
  set F : ℂ → ℂ := fun z ↦ ⟪y, W.extendedLaplace z x⟫_ℂ with hF
  set G : ℂ → ℂ := fun z ↦
    (starRingEnd ℂ) ⟪y', W.extendedLaplace ((starRingEnd ℂ) z) x'⟫_ℂ with hG
  have hb : ∀ (a b : E) (z : ℂ), 0 ≤ z.im → ‖⟪a, W.extendedLaplace z b⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ / m :=
    fun a b z hz ↦ by
      have h1 := norm_extendedLaplace_le hgap (show -m < z.im by linarith) b
      have h2 := norm_inner_le_norm (𝕜 := ℂ) a (W.extendedLaplace z b)
      have h3 : m * ‖W.extendedLaplace z b‖ ≤ ‖b‖ :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) h1
      rw [le_div_iff₀ hm]
      nlinarith [norm_nonneg a]
  set C := ‖y‖ * ‖x‖ / m + ‖y'‖ * ‖x'‖ / m with hC
  have hC1 : 0 ≤ ‖y‖ * ‖x‖ / m := by positivity
  have hC2 : 0 ≤ ‖y'‖ * ‖x'‖ / m := by positivity
  have hFC : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ C := fun z hz ↦ (hb y x z hz).trans (by linarith)
  have hGC : ∀ z : ℂ, z.im ≤ 0 → ‖G z‖ ≤ C := fun z hz ↦ by
    rw [hG, RCLike.norm_conj]
    exact (hb y' x' _ (by simpa using hz)).trans (by linarith)
  have hL := fun (z : ℂ) (hz : 0 < z.re) ↦ inner_laplace_add_div h hz
  have hFG' : ∀ z : ℂ, 0 < z.re → -m < z.im → z.im < m → F z + k / z = G z := fun z h1 h2 h3 ↦ by
    have h4 := hL z h1
    rw [← extendedLaplace_eq hgap h2 h1, ← extendedLaplace_eq hgap (by simpa using h3)
      (by simpa using h1)] at h4
    exact h4
  -- the constant
  have hk : k = 0 := by
    by_contra hk0
    have hk1 : 0 < ‖k‖ := norm_pos_iff.2 hk0
    have hC0 : 0 ≤ C := add_nonneg hC1 hC2
    set η : ℝ := ‖k‖ / (2 * C + 1) with hη
    have hη0 : 0 < η := by positivity
    have h1 := hFG' η (by simpa using hη0) (by simpa using hm) (by simpa using hm)
    have h2 := hFC η (by simp)
    have h3 := hGC η (by simp)
    have h4 : ‖k / (η : ℂ)‖ ≤ 2 * C := by
      rw [show k / (η : ℂ) = G η - F η by rw [← h1]; ring]
      refine (norm_sub_le _ _).trans ?_
      linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hη0.le, hη, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hk1.ne'] at h4
    linarith
  -- the Laplace transform is constant
  have hconst : ∀ η : ℝ, 0 < η → F η = F 1 := fun η _ ↦ by
    refine eq_of_two_half_planes hm (differentiableOn_extendedLaplace hgap x y) ?_ hFC hGC ?_
      (by simp) (by simp)
    · intro z hz
      have h1 : DifferentiableAt ℂ (fun z ↦ ⟪y', W.extendedLaplace z x'⟫_ℂ) ((starRingEnd ℂ) z) :=
        (differentiableOn_extendedLaplace hgap x' y').differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
            (by simpa using neg_lt_neg (show z.im < m from hz)))
      have h2 := h1.conj_conj
      rw [Complex.conj_conj] at h2
      exact h2.differentiableWithinAt
    · intro z h1 h2 h3
      rw [← hFG' z h1 h2 h3, hk, zero_div, add_zero]
  have hη : ∀ η : ℝ, 0 < η → ⟪y, (η : ℂ) • W.laplace η x⟫_ℂ = η * F 1 := fun η h0 ↦ by
    rw [inner_smul_right, ← hconst η h0]
    change _ = (η : ℂ) * ⟪y, W.extendedLaplace η x⟫_ℂ
    rw [extendedLaplace_eq hgap (by simpa using hm)
      (by simpa using h0)]
  have h0 : F 1 = 0 := by
    by_contra h1
    have h2 : 0 < ‖F 1‖ := norm_pos_iff.2 h1
    set η : ℝ := (‖y‖ * ‖x‖ + 1) / ‖F 1‖ with hηd
    have h3 : 0 < η := by positivity
    have h4 := congrArg norm (hη η h3)
    have h5 := norm_laplace_le (V := W) (show 0 < (η : ℂ).re by simpa using h3) x
    have h6 := norm_inner_le_norm (𝕜 := ℂ) y ((η : ℂ) • W.laplace η x)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h3.le] at h6
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3.le, hηd, div_mul_cancel₀ _ h2.ne',
      ← hηd] at h4
    rw [Complex.ofReal_re] at h5
    nlinarith [norm_nonneg y]
  refine tendsto_nhds_unique ((innerSL ℂ y).continuous.tendsto x |>.comp
    (tendsto_smul_laplace W x)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with η h1
  exact ((hη η h1).trans (by rw [h0, mul_zero])).symm

end UnitaryFlow

/-! ### With the ground vector -/

section Ground

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {V : UnitaryFlow E} {m : ℝ} {Ω : E}

/-- **The gap as a bound from below**, `(m - λ) ‖u‖ ≤ ‖(H - λ) u‖`, on the orthogonal
complement of the ground vector. -/
theorem IsGappedOperator.mul_norm_le_sub (hgap : IsGappedOperator V.generator 0 m) (hΩ : ‖Ω‖ = 1)
    (hV : ∀ t, V t Ω = Ω) (hK : V.Preserves (Submodule.span ℂ {Ω})ᗮ)
    {u w : (Submodule.span ℂ {Ω})ᗮ} (h : (u, w) ∈ (V.restrict hK).generator.graph) (lam : ℝ) :
    (m - lam) * ‖u‖ ≤ ‖w - (lam : ℂ) • u‖ := by
  have hm := hgap.gap_pos
  have hsa := (V.restrict hK).isSelfAdjoint_generator
  have h0 := UnitaryFlow.mem_generator_graph_zero_iff.2 hV
  by_contra! hlt
  have hu0 : u ≠ 0 := fun hu ↦ by
    rw [hu, norm_zero, mul_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  have hu : 0 < ‖u‖ := norm_pos_iff.2 hu0
  obtain ⟨e, he, hes⟩ := (V.restrict hK).exists_mem_spectrumSet_abs_sub_le h hu0
    (s := ‖w - (lam : ℂ) • u‖ / ‖u‖) (by rw [div_mul_cancel₀ _ hu.ne'])
  have hem : e < m := by
    have h1 : ‖w - (lam : ℂ) • u‖ / ‖u‖ < m - lam := (div_lt_iff₀ hu).2 hlt
    linarith [(abs_le.1 hes).2]
  have happ : ∀ ε > 0, ∃ u w, (u, w) ∈ (V.restrict hK).generator.graph ∧
      ‖w - (e : ℂ) • u‖ < ε * ‖u‖ := fun ε hε ↦ by
    by_contra! hcon
    refine notMem_spectrumSet_of_le hsa hε hcon ?_ he
    simpa only [Complex.conj_ofReal] using hcon
  have he' : (e : ℂ) ∈ spectrumSet V.generator := by
    refine mem_spectrumSet_of_approx V.isSelfAdjoint_generator.isClosed fun ε hε ↦ ?_
    obtain ⟨a, b, hab, h1⟩ := happ ε hε
    refine ⟨a, b, (UnitaryFlow.mem_generator_graph_restrict hK).1 hab, fun h2 ↦ ?_, h1.le⟩
    have h3 : a = 0 := Subtype.ext h2
    rw [h3, norm_zero, mul_zero] at h1
    exact absurd h1 (not_lt.2 (norm_nonneg _))
  rcases eq_or_ne (e : ℂ) ((0 : ℝ) : ℂ) with h1 | h1
  · obtain ⟨a, b, hab, h2⟩ := happ m hm
    rw [h1, Complex.ofReal_zero, zero_smul, sub_zero] at h2
    have h3 := hgap.mul_norm_le hΩ h0 ((UnitaryFlow.mem_generator_graph_restrict hK).1 hab)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.1 a.property)
    exact absurd h3 (not_le.2 h2)
  · obtain ⟨t, h2, h3⟩ := hgap.exists_le _ he' h1
    have := Complex.ofReal_injective h2
    linarith

/-- **A function of time with the energies `E ≥ 0` and with the energies `E ≤ 0` is constant**: if
`⟪y, V t x⟫ = ⟪V t x', y'⟫` for all `t`, then `⟪y, x⟫ = ⟪y, Ω⟫ ⟪Ω, x⟫`. -/
theorem IsGappedOperator.inner_eq_of_two_sided (hgap : IsGappedOperator V.generator 0 m)
    (hΩ : ‖Ω‖ = 1) (hV : ∀ t, V t Ω = Ω) {x x' y y' : E}
    (h : ∀ t, ⟪y, V t x⟫_ℂ = ⟪V t x', y'⟫_ℂ) : ⟪y, x⟫_ℂ = ⟪y, Ω⟫_ℂ * ⟪Ω, x⟫_ℂ := by
  have hK : V.Preserves (Submodule.span ℂ {Ω})ᗮ := UnitaryFlow.Preserves.orthogonal fun t x hx ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, hV]
    exact hx
  have hΩΩ : ⟪Ω, Ω⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hΩ]
  have hmem : ∀ x, x - ⟪Ω, x⟫_ℂ • Ω ∈ (Submodule.span ℂ {Ω})ᗮ := fun x ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hΩΩ,
      mul_one, sub_self]
  set p : E → (Submodule.span ℂ {Ω})ᗮ := fun x ↦ ⟨_, hmem x⟩ with hp
  -- the matrix elements on the complement
  have h1 : ∀ (a b : E) (t : ℝ), ⟪p a, V.restrict hK t (p b)⟫_ℂ =
      ⟪a, V t b⟫_ℂ - ⟪a, Ω⟫_ℂ * ⟪Ω, b⟫_ℂ := fun a b t ↦ by
    have h2 : ⟪Ω, V t b⟫_ℂ = ⟪Ω, b⟫_ℂ := by
      conv_lhs => rw [← hV t, LinearIsometry.inner_map_map]
    change ⟪a - ⟪Ω, a⟫_ℂ • Ω, V t (b - ⟪Ω, b⟫_ℂ • Ω)⟫_ℂ = _
    rw [map_sub, map_smul, hV, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, hΩΩ, h2, inner_conj_symm]
    ring
  have h3 := UnitaryFlow.inner_eq_zero_of_two_sided (W := V.restrict hK) hgap.gap_pos
    (fun _ _ huw lam _ ↦ hgap.mul_norm_le_sub hΩ hV hK huw lam) (x := p x) (x' := p x')
    (y := p y) (y' := p y') (k := ⟪y, Ω⟫_ℂ * ⟪Ω, x⟫_ℂ - ⟪x', Ω⟫_ℂ * ⟪Ω, y'⟫_ℂ) fun t ↦ by
      rw [h1, h t, ← inner_conj_symm _ (p y'), h1, map_sub, map_mul, inner_conj_symm,
        inner_conj_symm, inner_conj_symm]
      ring
  have h4 := h1 y x 0
  rw [UnitaryFlow.map_zero, UnitaryFlow.map_zero, h3] at h4
  exact (sub_eq_zero.1 h4.symm)

end Ground

end ManyBody

end
