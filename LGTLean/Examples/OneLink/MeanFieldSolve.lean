/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.AnalyticImplicit
import LGTLean.Examples.OneLink.CriticalLine
import LGTLean.Examples.OneLink.MeanFieldParam
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The solution of the saddle-point equations and the critical surface

For `0 ≤ b < 1` and `α > 0` the equation `L(b, u, K) = α² / 4` of
`LGTLean.Examples.OneLink.MeanFieldParam` has exactly one solution `K ∈ (0, 1)` for every charge
density `u > 0` (`LGT.OneLink.solK`). Then `μ(u) = M(b, u, K)` is strictly increasing
(`LGT.OneLink.strictMonoOn_mfMu`), tends to `μ_c(α / (1 - b))` as `u → 0`
(`LGT.OneLink.tendsto_mfMu_zero`) and to `∞` as `u → ∞` (`LGT.OneLink.tendsto_mfMu_atTop`), with
`μ_c` the critical line of the one-link integral (`LGT.OneLink.muC`). Hence a density `u > 0` with
`μ(u) = μ` exists exactly for `μ > μ_c(α / (1 - b))` (`LGT.OneLink.exists_density_iff`); it is
unique.
For `α < 1 - b` this is the critical surface `critical_line` of arXiv:2111.00474,
`ρ₀ = α / (2 (1 - b))`.
-/

open Filter Set

open scoped Topology

namespace LGT.OneLink

variable {b s u K : ℝ}

/-! ### The equation for `K` -/

theorem mfL_zero (hu : 0 < u) (hb : b < 1) (hb0 : 0 ≤ b) : mfL b u 0 ≤ 0 := by
  have h1 := mfX_pos hb hu le_rfl one_pos
  have h2 : mfY b u 0 = -(b * u) := by unfold mfY; ring
  rw [mfL, h2]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos h1.le (neg_nonpos.mpr (by positivity))) (by positivity)

private theorem tendsto_mfX_mul_mfY_div (hu : 0 < u) :
    Tendsto (fun K ↦ mfX b u K * mfY b u K / mfR u K ^ 2) (𝓝[<] 1) (𝓝 (4 * u ^ 2)) := by
  have cR : Continuous (mfR u) := by unfold mfR; fun_prop
  have cX : Continuous (mfX b u) := by unfold mfX; fun_prop
  have cY : Continuous (mfY b u) := by unfold mfY; fun_prop
  have hR : mfR u 1 = 2 * u := by unfold mfR; ring
  have hX : mfX b u 1 = 4 * u ^ 2 := by unfold mfX; rw [hR]; ring
  have hY : mfY b u 1 = 4 * u ^ 2 := by unfold mfY; rw [hX]; ring
  have hR2 : mfR u 1 ^ 2 ≠ 0 := by rw [hR]; positivity
  have hc : ContinuousAt (fun K ↦ mfX b u K * mfY b u K / mfR u K ^ 2) 1 :=
    (cX.mul cY).continuousAt.div (cR.pow 2).continuousAt hR2
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  rwa [hX, hY, hR, show 4 * u ^ 2 * (4 * u ^ 2) / (2 * u) ^ 2 = 4 * u ^ 2 by
    field_simp; ring] at h

theorem tendsto_mfL_one (hu : 0 < u) : Tendsto (mfL b u) (𝓝[<] 1) atTop := by
  have h1 := tendsto_mfX_mul_mfY_div (b := b) hu
  have h2 : Tendsto (fun K : ℝ ↦ (1 - K ^ 2) ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun K : ℝ ↦ (1 - K ^ 2) ^ 2) 1 := by fun_prop
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using this
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with K hK
      have : 0 < 1 - K ^ 2 := by nlinarith [hK.1, hK.2]
      exact mem_Ioi.mpr (by positivity)
  refine ((h1.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp h2))).congr fun K ↦ ?_
  rw [Function.comp_apply, mfL, mul_comm ((1 - K ^ 2) ^ 2), ← div_div,
    div_eq_mul_inv _ ((1 - K ^ 2) ^ 2)]

theorem exists_mfL_eq (hb : b < 1) (hb0 : 0 ≤ b) (hu : 0 < u) (hs : 0 < s) :
    ∃ K, 0 < K ∧ K < 1 ∧ mfL b u K = s := by
  obtain ⟨K1, h1, h2⟩ := (((tendsto_mfL_one (b := b) hu).eventually_gt_atTop s).and
    (Ioo_mem_nhdsLT one_pos)).exists
  have hc : ContinuousOn (mfL b u) (Icc 0 K1) := fun K hK ↦
    (hasDerivAt_mfL hu hK.1 (hK.2.trans_lt h2.2)).continuousAt.continuousWithinAt
  obtain ⟨K, hK, e⟩ := intermediate_value_Icc h2.1.le hc
    ⟨(mfL_zero hu hb hb0).trans hs.le, h1.le⟩
  refine ⟨K, lt_of_le_of_ne hK.1 ?_, hK.2.trans_lt h2.2, e⟩
  rintro rfl
  linarith [mfL_zero hu hb hb0]

/-- The solution `K` of `L(b, u, K) = s`. -/
noncomputable def solK (b s u : ℝ) : ℝ :=
  open Classical in if h : ∃ K, 0 < K ∧ K < 1 ∧ mfL b u K = s then h.choose else 0

theorem solK_spec (hb : b < 1) (hb0 : 0 ≤ b) (hu : 0 < u) (hs : 0 < s) :
    0 < solK b s u ∧ solK b s u < 1 ∧ mfL b u (solK b s u) = s := by
  have h := exists_mfL_eq hb hb0 hu hs
  rw [solK, dite_eq_left h]
  exact h.choose_spec

theorem solK_eq (hb : b < 1) (hb0 : 0 ≤ b) (hu : 0 < u) (hs : 0 < s) (h0 : 0 < K) (h1 : K < 1)
    (h : mfL b u K = s) : solK b s u = K := by
  obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
  exact (strictMonoOn_mfL hb hu).injOn ⟨k0.le, k1⟩ ⟨h0.le, h1⟩ (hk.trans h.symm)

theorem mfY_solK_pos (hb : b < 1) (hb0 : 0 ≤ b) (hu : 0 < u) (hs : 0 < s) :
    0 < mfY b u (solK b s u) := by
  obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
  rw [← mfL_pos_iff hb hu k0.le k1, hk]
  exact hs

/-! ### Analyticity in parameters -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {fb fs fu fK : E → ℝ} {p₀ : E}

theorem analyticAt_mfL (hb : AnalyticAt ℝ fb p₀) (hu : AnalyticAt ℝ fu p₀)
    (hK : AnalyticAt ℝ fK p₀) (hu0 : 0 < fu p₀) (h0 : 0 ≤ fK p₀) (h1 : fK p₀ < 1) :
    AnalyticAt ℝ (fun p ↦ mfL (fb p) (fu p) (fK p)) p₀ := by
  have h5 := mfR_pos hu0 h0 h1
  have h6 : 0 < 1 - fK p₀ ^ 2 := by nlinarith
  have a1 : AnalyticAt ℝ (fun p ↦ mfX (fb p) (fu p) (fK p) * mfY (fb p) (fu p) (fK p)) p₀ := by
    unfold mfY mfX mfR; fun_prop
  have a2 : AnalyticAt ℝ (fun p ↦ (1 - fK p ^ 2) ^ 2 * mfR (fu p) (fK p) ^ 2) p₀ := by
    unfold mfR; fun_prop
  have a3 : (1 - fK p₀ ^ 2) ^ 2 * mfR (fu p₀) (fK p₀) ^ 2 ≠ 0 := by positivity
  exact a1.div a2 a3

theorem analyticAt_mfM (hb : AnalyticAt ℝ fb p₀) (hu : AnalyticAt ℝ fu p₀)
    (hK : AnalyticAt ℝ fK p₀) (hu0 : 0 < fu p₀) (h0 : 0 ≤ fK p₀) (h1 : fK p₀ < 1)
    (hX : 0 < mfX (fb p₀) (fu p₀) (fK p₀)) (hY : 0 < mfY (fb p₀) (fu p₀) (fK p₀)) :
    AnalyticAt ℝ (fun p ↦ mfM (fb p) (fu p) (fK p)) p₀ := by
  have h5 := mfR_pos hu0 h0 h1
  have ha : 0 < 1 + fK p₀ := by positivity
  have a1 : AnalyticAt ℝ (fun p ↦ mfR (fu p) (fK p)) p₀ := by unfold mfR; fun_prop
  have a2 : AnalyticAt ℝ (fun p ↦ mfX (fb p) (fu p) (fK p)) p₀ := by unfold mfX mfR; fun_prop
  have a3 : AnalyticAt ℝ (fun p ↦ mfY (fb p) (fu p) (fK p)) p₀ := by
    unfold mfY mfX mfR; fun_prop
  have a4 : AnalyticAt ℝ (fun p ↦ 1 + fK p) p₀ := by fun_prop
  have lg {f : E → ℝ} (hf : AnalyticAt ℝ f p₀) (h : 0 < f p₀) :
      AnalyticAt ℝ (fun p ↦ Real.log (f p)) p₀ := (analyticAt_log h).comp hf
  unfold mfM
  exact (((hu.mul (((lg a1 h5).sub (lg hu hu0)).sub (lg a4 ha))).sub analyticAt_const).add
    ((analyticAt_const.mul hK).div a4 ha.ne')).add
      (((lg a2 hX).sub (lg a3 hY)).div analyticAt_const two_ne_zero)

/-- The solution `K` is analytic in the parameters. -/
theorem analyticAt_solK [CompleteSpace E] (hb : AnalyticAt ℝ fb p₀) (hs : AnalyticAt ℝ fs p₀)
    (hu : AnalyticAt ℝ fu p₀) (hb1 : fb p₀ < 1) (hb0 : ∀ᶠ p in 𝓝 p₀, 0 ≤ fb p)
    (hs0 : 0 < fs p₀) (hu0 : 0 < fu p₀) :
    AnalyticAt ℝ (fun p ↦ solK (fb p) (fs p) (fu p)) p₀ := by
  have e1 := hb.continuousAt.eventually_lt_const hb1
  have e2 := hs.continuousAt.eventually_const_lt hs0
  have e3 := hu.continuousAt.eventually_const_lt hu0
  obtain ⟨k0, k1, hk⟩ := solK_spec hb1 hb0.self_of_nhds hu0 hs0
  have hcont : ContinuousAt (fun p ↦ solK (fb p) (fs p) (fu p)) p₀ := by
    refine continuousAt_of_strictMonoOn (G := fun p ↦ mfL (fb p) (fu p)) (c := fs) isOpen_Ioo
      ⟨k0, k1⟩ ?_ ?_ hs.continuousAt (fun x hx ↦
        (analyticAt_mfL hb hu analyticAt_const hu0 hx.1.le hx.2).continuousAt) ?_
    · filter_upwards [hb0, e1, e2, e3] with p a1 a2 a3 a4
      obtain ⟨c0, c1, -⟩ := solK_spec a2 a1 a4 a3
      exact ⟨c0, c1⟩
    · filter_upwards [e1, e3] with p a2 a4
      exact (strictMonoOn_mfL a2 a4).mono Ioo_subset_Ico_self
    · filter_upwards [hb0, e1, e2, e3] with p a1 a2 a3 a4 using (solK_spec a2 a1 a4 a3).2.2
  refine analyticAt_of_implicit (G := fun z : E × ℝ ↦ mfL (fb z.1) (fu z.1) z.2 - fs z.1)
    (f := fun p ↦ solK (fb p) (fs p) (fu p)) ?_
    (mfLK_pos hb1 hu0 k0.le k1).ne' ((hasDerivAt_mfL (b := fb p₀) hu0 k0.le k1).sub_const (fs p₀))
    hcont ?_
  · have b1 : AnalyticAt ℝ (fun z : E × ℝ ↦ fb z.1) (p₀, solK (fb p₀) (fs p₀) (fu p₀)) :=
      AnalyticAt.comp (g := fb) hb analyticAt_fst
    have b2 : AnalyticAt ℝ (fun z : E × ℝ ↦ fu z.1) (p₀, solK (fb p₀) (fs p₀) (fu p₀)) :=
      AnalyticAt.comp (g := fu) hu analyticAt_fst
    have b3 : AnalyticAt ℝ (fun z : E × ℝ ↦ fs z.1) (p₀, solK (fb p₀) (fs p₀) (fu p₀)) :=
      AnalyticAt.comp (g := fs) hs analyticAt_fst
    exact (analyticAt_mfL b1 b2 analyticAt_snd hu0 k0.le k1).sub b3
  · filter_upwards [hb0, e1, e2, e3] with p a1 a2 a3 a4
    exact sub_eq_zero.mpr (solK_spec a2 a1 a4 a3).2.2

end Analytic

/-! ### The chemical potential as a function of the density -/

/-- `μ` as a function of the density `u` at fixed `b` and `s = α² / 4`. -/
noncomputable def mfMuOf (b s u : ℝ) : ℝ := mfM b u (solK b s u)

/-- The chain rule for a function of two variables. -/
private theorem hasDerivAt_comp₂ {F : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {a Fa Fk k' : ℝ}
    (hF : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ F z.1 z.2) (a, k a))
    (h1 : HasDerivAt (fun x ↦ F x (k a)) Fa a) (h2 : HasDerivAt (F a) Fk (k a))
    (hk : HasDerivAt k k' a) : HasDerivAt (fun x ↦ F x (k x)) (Fa + Fk * k') a := by
  set F' := fderiv ℝ (fun z : ℝ × ℝ ↦ F z.1 z.2) (a, k a)
  have hF' : HasFDerivAt (fun z : ℝ × ℝ ↦ F z.1 z.2) F' (a, k a) := hF.hasFDerivAt
  have e1 : F' (1, 0) = Fa :=
    (show HasDerivAt (fun x ↦ F x (k a)) (F' (1, 0)) a from
      HasFDerivAt.comp_hasDerivAt (f := fun x ↦ (x, k a)) a hF'
        (HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a (k a)))).unique h1
  have e2 : F' (0, 1) = Fk :=
    (show HasDerivAt (F a) (F' (0, 1)) (k a) from
      HasFDerivAt.comp_hasDerivAt (f := fun y ↦ (a, y)) (k a) hF'
        (HasDerivAt.prodMk (hasDerivAt_const (k a) a) (hasDerivAt_id (k a)))).unique h2
  have h3 := HasFDerivAt.comp_hasDerivAt (f := fun x ↦ (x, k x)) a hF'
    (HasDerivAt.prodMk (hasDerivAt_id a) hk)
  refine h3.congr_deriv ?_
  have : ((1 : ℝ), k') = (1, 0) + k' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  change F' (1, k') = _
  rw [this, map_add, map_smul, e1, e2, smul_eq_mul, mul_comm]

private theorem differentiableAt_mfL (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ mfL b z.1 z.2) (u, K) :=
  (analyticAt_mfL (fb := fun _ : ℝ × ℝ ↦ b) (fu := fun z ↦ z.1) (fK := fun z ↦ z.2)
    (p₀ := (u, K)) analyticAt_const analyticAt_fst analyticAt_snd hu h0 h1).differentiableAt

private theorem differentiableAt_mfM (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1)
    (hX : 0 < mfX b u K) (hY : 0 < mfY b u K) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ mfM b z.1 z.2) (u, K) :=
  (analyticAt_mfM (fb := fun _ : ℝ × ℝ ↦ b) (fu := fun z ↦ z.1) (fK := fun z ↦ z.2)
    (p₀ := (u, K)) analyticAt_const analyticAt_fst analyticAt_snd hu h0 h1 hX hY).differentiableAt

theorem hasDerivAt_mfMuOf (hb : b < 1) (hb0 : 0 ≤ b) (hu : 0 < u) (hs : 0 < s) :
    HasDerivAt (mfMuOf b s) (mfSlope b u (solK b s u)) u := by
  obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
  have hY := mfY_solK_pos hb hb0 hu hs
  have hX := mfX_pos hb hu k0.le k1
  have hLK := mfLK_pos hb hu k0.le k1
  have hK : HasDerivAt (solK b s) (deriv (solK b s) u) u :=
    (analyticAt_solK (fb := fun _ ↦ b) (fs := fun _ ↦ s) (fu := fun u ↦ u) analyticAt_const
      analyticAt_const analyticAt_id hb (Eventually.of_forall fun _ ↦ hb0) hs
        hu).differentiableAt.hasDerivAt
  have h1 := hasDerivAt_comp₂ (F := mfL b) (differentiableAt_mfL hu k0.le k1)
    (hasDerivAt_mfL_u hu k0.le k1) (hasDerivAt_mfL hu k0.le k1) hK
  have h2 : HasDerivAt (fun x ↦ mfL b x (solK b s x)) 0 u :=
    (hasDerivAt_const u s).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hu] with x hx using (solK_spec hb hb0 hx hs).2.2)
  have h3 := h1.unique h2
  have h4 : deriv (solK b s) u = -(mfLu b u (solK b s u) / mfLK b u (solK b s u)) := by
    field_simp; linarith
  have h5 := hasDerivAt_comp₂ (F := mfM b) (differentiableAt_mfM hu k0.le k1 hX hY)
    (hasDerivAt_mfM_u hu k0.le k1 hX hY) (hasDerivAt_mfM hu k0.le k1 hX hY) hK
  refine h5.congr_deriv ?_
  rw [h4, mfSlope]; ring

theorem strictMonoOn_mfMu (hb : b < 1) (hb0 : 0 ≤ b) (hs : 0 < s) :
    StrictMonoOn (mfMuOf b s) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun u hu ↦
    (hasDerivAt_mfMuOf hb hb0 hu hs).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  obtain ⟨k0, k1, -⟩ := solK_spec hb hb0 hu hs
  rw [(hasDerivAt_mfMuOf hb hb0 hu hs).deriv]
  exact mfSlope_pos hb (by linarith) hu k0.le k1 (mfY_solK_pos hb hb0 hu hs)

/-! ### Comparison with the one-link integral -/

/-- `-ψ'(u)` in the parameter `K`. -/
noncomputable def nuK (u K : ℝ) : ℝ :=
  u * (Real.log (mfR u K) - Real.log u - Real.log (1 + K)) - Real.log K / 2 - 1 + 2 * K / (1 + K)

theorem couplingK_eq (h0 : 0 ≤ K) (h1 : K < 1) :
    couplingK u K = K * mfR u K ^ 2 / (1 - K ^ 2) ^ 2 := by
  have h2 := sub_pos.mpr h1
  have e : 1 - K ^ 2 = (1 - K) * (1 + K) := by ring
  rw [couplingK, e]; unfold mfR; field_simp

theorem slopeF_eq_nuK {h : ℝ} (hh : 0 < h) (hu : 0 < u) :
    slopeF h u = -nuK u (paramK h u) := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hu
  have hK := paramK_pos hh hu
  have h5 := mfR_pos hu k0 k1
  have hb1 := sub_pos.mpr k1
  rw [couplingK_eq k0 k1] at hk
  have e : 1 - paramK h u ^ 2 = (1 - paramK h u) * (1 + paramK h u) := by ring
  have h1 : 2 * Real.log (h / 2) = Real.log (paramK h u) + 2 * Real.log (mfR u (paramK h u)) -
      2 * (Real.log (1 - paramK h u) + Real.log (1 + paramK h u)) := by
    have h2 : h ^ 2 / 4 = (h / 2) ^ 2 := by ring
    have h3 := congrArg Real.log (hk.trans h2)
    rw [Real.log_div (by positivity) (by rw [e]; positivity), Real.log_mul hK.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, e, Real.log_mul hb1.ne' (by positivity)] at h3
    push_cast at h3
    linarith
  rw [slopeF, nuK]
  change _ - (1 + u) * Real.log (mfR u (paramK h u)) - _ = _
  linear_combination h1 / 2

theorem mfM_eq (b u K : ℝ) : mfM b u K =
    nuK u K + (Real.log (mfX b u K) + Real.log K - Real.log (mfY b u K)) / 2 := by
  rw [mfM, nuK]; ring

theorem nuK_le_mfM (hb : b < 1) (hb0 : 0 ≤ b) (hu : 0 < u) (h0 : 0 < K) (h1 : K < 1)
    (hY : 0 < mfY b u K) : nuK u K ≤ mfM b u K := by
  have hX := mfX_pos hb hu h0.le h1
  have h2 : mfY b u K ≤ mfX b u K * K := by
    have : 0 ≤ b * u * (1 - K ^ 2) ^ 2 := by positivity
    unfold mfY; linarith
  have h3 := Real.log_le_log hY h2
  rw [Real.log_mul hX.ne' h0.ne'] at h3
  rw [mfM_eq]; linarith

theorem antitoneOn_nuK (hu : 0 < u) : AntitoneOn (nuK u) (Ioo 0 1) := by
  have hd (K : ℝ) (hK : K ∈ Ioo (0 : ℝ) 1) : HasDerivAt (nuK u)
      (-(((1 - K) ^ 3 + u * (1 + K) ^ 3) / (2 * K * (1 + K) ^ 2 * mfR u K))) K := by
    have h5 := mfR_pos hu hK.1.le hK.2
    have h0 := hK.1
    have ha : 0 < 1 + K := by linarith
    have a := (hasDerivAt_id K).const_add 1
    have := ((((((hasDerivAt_mfR_K.log h5.ne').sub_const (Real.log u)).sub
      (a.log ha.ne')).const_mul u).sub ((Real.hasDerivAt_log h0.ne').div_const 2)).sub_const 1).add
      (((hasDerivAt_id K).const_mul 2).div a ha.ne')
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    unfold mfR; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    (fun K hK ↦ (hd K hK).continuousAt.continuousWithinAt)
    (fun K hK ↦ (hd K (interior_subset hK)).differentiableAt.differentiableWithinAt) fun K hK ↦ ?_
  have hK' := interior_subset hK
  rw [(hd K hK').deriv]
  have h5 := mfR_pos hu hK'.1.le hK'.2
  have h0 := hK'.1
  have := sub_pos.mpr hK'.2
  exact neg_nonpos.mpr (by positivity)

/-- `1 - b ≤ X / R² ≤ 1`. -/
theorem mfX_ge (hb0 : 0 ≤ b) (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) :
    (1 - b) * mfR u K ^ 2 ≤ mfX b u K := by
  have h2 := sub_pos.mpr h1
  have : mfX b u K = (1 - b) * mfR u K ^ 2 +
      b * (u * (1 + K) * ((1 - K) ^ 2 + u * (1 + K))) := by unfold mfX mfR; ring
  rw [this]
  linarith [show 0 ≤ b * (u * (1 + K) * ((1 - K) ^ 2 + u * (1 + K))) by positivity]

/-- `L` in terms of `T = h² / 4` and `γ' = X / R²`. -/
theorem mfL_eq (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) : mfL b u K =
    mfX b u K / mfR u K ^ 2 * (couplingK u K * (mfX b u K / mfR u K ^ 2) - b * u) := by
  have h5 := mfR_pos hu h0 h1
  have h6 : 0 < 1 - K ^ 2 := by nlinarith
  rw [couplingK_eq h0 h1, mfL, mfY]
  field_simp

theorem mfL_ge (hb : b < 1) (hb0 : 0 ≤ b) (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1)
    (hY : 0 ≤ (1 - b) * couplingK u K - b * u) :
    (1 - b) * ((1 - b) * couplingK u K - b * u) ≤ mfL b u K := by
  have h5 := mfR_pos hu h0 h1
  have h2 : 1 - b ≤ mfX b u K / mfR u K ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact mfX_ge hb0 hu h0 h1
  have h3 : 0 ≤ couplingK u K := by rw [couplingK]; positivity
  have h4 := sub_pos.mpr hb
  rw [mfL_eq hu h0 h1]
  refine mul_le_mul h2 ?_ hY (h4.le.trans h2)
  have := mul_le_mul_of_nonneg_left h2 h3
  linarith

/-! ### Large densities -/

theorem tendsto_solK_atTop (hb : b < 1) (hb0 : 0 ≤ b) (hs : 0 < s) :
    Tendsto (solK b s) atTop (𝓝[>] 0) := by
  have hb1 := sub_pos.mpr hb
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with u hu
      exact ha.trans (solK_spec hb hb0 hu hs).1
    · -- a value `ε < a`, `ε < 1` where `L > s` for large `u`
      obtain ⟨ε, e0, e1⟩ : ∃ ε, 0 < ε ∧ ε < min a 1 := exists_between (lt_min ha one_pos)
      have hlim : Tendsto (fun u : ℝ ↦ u * ((1 - b) * ε * u - b)) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _
          (tendsto_id.const_mul_atTop (by positivity)))
      filter_upwards [eventually_gt_atTop 0, hlim.eventually_gt_atTop (s / (1 - b))] with u hu h2
      have hε1 : ε < 1 := e1.trans_le (min_le_right _ _)
      have h3 : ε * u ^ 2 ≤ couplingK u ε := by
        have h6 : 0 < 1 - ε ^ 2 := by nlinarith
        rw [couplingK_eq e0.le hε1, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ e0.le
        rw [le_div_iff₀ (by positivity)]
        have h7 : u ≤ mfR u ε := by unfold mfR; nlinarith
        have h8 : (1 - ε ^ 2) ^ 2 ≤ 1 := by
          refine pow_le_one₀ h6.le ?_; nlinarith
        calc u ^ 2 * (1 - ε ^ 2) ^ 2 ≤ u ^ 2 * 1 := by gcongr
          _ ≤ mfR u ε ^ 2 := by rw [mul_one]; gcongr
      have h4 : u * ((1 - b) * ε * u - b) ≤ (1 - b) * couplingK u ε - b * u := by
        have := mul_le_mul_of_nonneg_left h3 hb1.le
        linarith [show u * ((1 - b) * ε * u - b) = (1 - b) * (ε * u ^ 2) - b * u by ring]
      have h5 : 0 < s / (1 - b) := by positivity
      have h6 := mfL_ge hb hb0 hu e0.le hε1 (h5.le.trans (h2.le.trans h4))
      have h7 : s < mfL b u ε := by
        rw [div_lt_iff₀ hb1] at h2
        have := mul_le_mul_of_nonneg_left h4 hb1.le
        linarith
      obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
      rw [← hk] at h7
      exact (((strictMonoOn_mfL hb hu).lt_iff_lt ⟨k0.le, k1⟩ ⟨e0.le, hε1⟩).mp h7).trans
        (e1.trans_le (min_le_left _ _))
  · filter_upwards [eventually_gt_atTop 0] with u hu using (solK_spec hb hb0 hu hs).1

theorem tendsto_mfMu_atTop (hb : b < 1) (hb0 : 0 ≤ b) (hs : 0 < s) :
    Tendsto (mfMuOf b s) atTop atTop := by
  have h1 : Tendsto (fun u ↦ -(Real.log (solK b s u)) / 2 - 1) atTop atTop := by
    have := (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp (tendsto_solK_atTop hb hb0 hs))).atTop_div_const two_pos
    exact tendsto_atTop_add_const_right _ (-1) this
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with u hu
  obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
  refine le_trans ?_ (nuK_le_mfM hb hb0 hu k0 k1 (mfY_solK_pos hb hb0 hu hs))
  have h2 : 0 ≤ Real.log (mfR u (solK b s u)) - Real.log u - Real.log (1 + solK b s u) := by
    rw [sub_sub, ← Real.log_mul hu.ne' (by positivity), sub_nonneg]
    refine Real.log_le_log (by positivity) ?_
    unfold mfR; linarith
  have h3 := mul_nonneg hu.le h2
  have h4 : 0 ≤ 2 * solK b s u / (1 + solK b s u) := by positivity
  rw [nuK]; linarith

/-! ### Small densities -/

/-- The critical line as a function that is visibly continuous at `h = 1`. -/
theorem muC_eq_min {h : ℝ} (hh : 0 < h) : muC h =
    Real.log ((1 + √(1 - min h 1 ^ 2)) / min h 1) - √(1 - min h 1 ^ 2) := by
  rw [muC]
  split_ifs with h1
  · rw [min_eq_left h1.le]
  · rw [min_eq_right (not_lt.mp h1)]; simp

theorem continuousAt_muC {h : ℝ} (hh : 0 < h) : ContinuousAt muC h := by
  have h0 : 0 < min h 1 := lt_min hh one_pos
  have h1 : ContinuousAt (fun h : ℝ ↦ min h 1) h := by fun_prop
  have h2 : ContinuousAt (fun h : ℝ ↦ √(1 - min h 1 ^ 2)) h :=
    (continuousAt_const.sub (h1.pow 2)).sqrt
  have h3 : ContinuousAt (fun h : ℝ ↦ Real.log ((1 + √(1 - min h 1 ^ 2)) / min h 1) -
      √(1 - min h 1 ^ 2)) h :=
    (((continuousAt_const.add h2).div h1 h0.ne').log (div_pos
      (show (0 : ℝ) < 1 + √(1 - min h 1 ^ 2) by positivity) h0).ne').sub h2
  refine h3.congr ?_
  filter_upwards [Ioi_mem_nhds hh] with y hy using (muC_eq_min hy).symm

theorem paramK_mono {h h' : ℝ} (hh : 0 ≤ h) (hle : h ≤ h') (hu : 0 < u) :
    paramK h u ≤ paramK h' u := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hu
  obtain ⟨j0, j1, hj⟩ := paramK_spec h' hu
  by_contra hlt
  have := couplingK_lt hu j0 (not_le.mp hlt) k1
  rw [hk, hj] at this
  nlinarith [hh]

theorem slopeF_mono {h h' : ℝ} (hh : 0 < h) (hle : h ≤ h') (hu : 0 < u) :
    slopeF h u ≤ slopeF h' u := by
  have hh' := hh.trans_le hle
  rw [slopeF_eq_nuK hh hu, slopeF_eq_nuK hh' hu, neg_le_neg_iff]
  exact antitoneOn_nuK hu ⟨paramK_pos hh hu, (paramK_spec h hu).2.1⟩
    ⟨paramK_pos hh' hu, (paramK_spec h' hu).2.1⟩ (paramK_mono hh.le hle hu)

theorem muC_antitone {h h' : ℝ} (hh : 0 < h) (hle : h ≤ h') : muC h' ≤ muC h := by
  have h1 := le_of_tendsto_of_tendsto (tendsto_slopeF hh) (tendsto_slopeF (hh.trans_le hle)) (by
    filter_upwards [self_mem_nhdsWithin] with u hu using slopeF_mono hh hle hu)
  linarith

/-- The coupling `h` with `h² / 4 = T` at the solution. -/
noncomputable def solH (b s u : ℝ) : ℝ := 2 * √(couplingK u (solK b s u))

theorem solH_spec (hb : b < 1) (hb0 : 0 ≤ b) (hu : 0 < u) (hs : 0 < s) :
    0 < solH b s u ∧ solH b s u ^ 2 / 4 = couplingK u (solK b s u) ∧
      paramK (solH b s u) u = solK b s u := by
  obtain ⟨k0, k1, -⟩ := solK_spec hb hb0 hu hs
  have h2 := sub_pos.mpr k1
  have h3 : 0 < couplingK u (solK b s u) := by rw [couplingK]; positivity
  have h4 : solH b s u ^ 2 / 4 = couplingK u (solK b s u) := by
    rw [solH, mul_pow, Real.sq_sqrt h3.le]; ring
  exact ⟨by unfold solH; positivity, h4, paramK_eq hu k0.le k1 h4.symm⟩

/-- For small densities the coupling `h` is below every value above `2 √s / (1 - b)`. -/
theorem eventually_solH_lt (hb : b < 1) (hb0 : 0 ≤ b) (hs : 0 < s) {h : ℝ}
    (hh : 2 * √s / (1 - b) < h) : ∀ᶠ u in 𝓝[>] 0, solH b s u < h := by
  have hb1 := sub_pos.mpr hb
  have hh0 : 0 < h := lt_of_le_of_lt (by positivity) hh
  have h1 : s < (1 - b) * ((1 - b) * (h ^ 2 / 4)) := by
    rw [div_lt_iff₀ hb1] at hh
    have := pow_lt_pow_left₀ hh (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hs.le] at this
    nlinarith
  have h2 : Tendsto (fun u : ℝ ↦ (1 - b) * ((1 - b) * (h ^ 2 / 4) - b * u)) (𝓝[>] 0)
      (𝓝 ((1 - b) * ((1 - b) * (h ^ 2 / 4)))) := by
    have hc : Continuous fun u : ℝ ↦ (1 - b) * ((1 - b) * (h ^ 2 / 4) - b * u) := by fun_prop
    have := hc.tendsto 0
    rw [mul_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually_const_lt h1, self_mem_nhdsWithin] with u h3 hu
  obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
  obtain ⟨H0, H1, H2⟩ := solH_spec hb hb0 hu hs
  by_contra hle
  have h4 : h ^ 2 / 4 ≤ couplingK u (solK b s u) := by
    rw [← H1]
    have := pow_le_pow_left₀ hh0.le (not_lt.mp hle) 2
    linarith
  have h5 : (1 - b) * (h ^ 2 / 4) - b * u ≤ (1 - b) * couplingK u (solK b s u) - b * u := by
    gcongr
  have h6 : 0 < (1 - b) * (h ^ 2 / 4) - b * u := by
    by_contra h7
    have := mul_nonpos_of_nonneg_of_nonpos hb1.le (not_lt.mp h7)
    linarith
  have h7 := mfL_ge hb hb0 hu k0.le k1 (h6.le.trans h5)
  rw [hk] at h7
  have := mul_le_mul_of_nonneg_left h5 hb1.le
  linarith

/-- For small densities the coupling `h` is above every value `< 1` below `2 √s / (1 - b)`. -/
theorem eventually_lt_solH (hb : b < 1) (hb0 : 0 ≤ b) (hs : 0 < s) {h : ℝ} (hh0 : 0 < h)
    (h1 : h < 1) (hh : h < 2 * √s / (1 - b)) : ∀ᶠ u in 𝓝[>] 0, h < solH b s u := by
  have hb1 := sub_pos.mpr hb
  obtain ⟨q0, q1⟩ := paramK₀_lt_one hh0 h1
  have h2 : (1 - b) * (h ^ 2 / 4 * (1 - b)) < s := by
    rw [lt_div_iff₀ hb1] at hh
    have := pow_lt_pow_left₀ hh (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, Real.sq_sqrt hs.le] at this
    nlinarith
  have hx : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hK := tendsto_paramK hh0
  -- `X / R² → 1 - b`
  have h3 : Tendsto (fun u ↦ mfX b u (paramK h u) / mfR u (paramK h u) ^ 2) (𝓝[>] 0)
      (𝓝 (1 - b)) := by
    have hq := sub_pos.mpr q1
    have hc : ContinuousAt (fun z : ℝ × ℝ ↦ mfX b z.1 z.2 / mfR z.1 z.2 ^ 2) (0, paramK₀ h) := by
      have c1 : Continuous fun z : ℝ × ℝ ↦ mfX b z.1 z.2 := by unfold mfX mfR; fun_prop
      have c2 : Continuous fun z : ℝ × ℝ ↦ mfR z.1 z.2 ^ 2 := by unfold mfR; fun_prop
      have hR : mfR 0 (paramK₀ h) = 1 - paramK₀ h := by unfold mfR; ring
      have hR2 : mfR 0 (paramK₀ h) ^ 2 ≠ 0 := by rw [hR]; positivity
      exact c1.continuousAt.div c2.continuousAt hR2
    have e : mfX b 0 (paramK₀ h) / mfR 0 (paramK₀ h) ^ 2 = 1 - b := by
      unfold mfX mfR; field_simp; ring
    have := hc.tendsto.comp (hx.prodMk_nhds hK)
    simp only [e] at this
    exact this
  have h4 : Tendsto (fun u ↦ mfL b u (paramK h u)) (𝓝[>] 0)
      (𝓝 ((1 - b) * (h ^ 2 / 4 * (1 - b)))) := by
    have h5 := h3.mul ((h3.const_mul (h ^ 2 / 4)).sub (hx.const_mul b))
    rw [mul_zero, sub_zero] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨k0, k1, hk⟩ := paramK_spec h hu
    rw [mfL_eq hu k0 k1, hk]
  filter_upwards [h4.eventually_lt_const h2, self_mem_nhdsWithin] with u h5 hu
  obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
  obtain ⟨j0, j1, hj⟩ := paramK_spec h hu
  obtain ⟨H0, H1, H2⟩ := solH_spec hb hb0 hu hs
  rw [← hk] at h5
  have h6 := ((strictMonoOn_mfL hb hu).lt_iff_lt ⟨j0, j1⟩ ⟨k0.le, k1⟩).mp h5
  by_contra hle
  have := paramK_mono H0.le (not_lt.mp hle) hu
  rw [H2] at this
  linarith

/-- **The critical surface**: the limit of `μ` at density zero. -/
theorem tendsto_mfMu_zero (hb : b < 1) (hb0 : 0 ≤ b) (hs : 0 < s) :
    Tendsto (mfMuOf b s) (𝓝[>] 0) (𝓝 (muC (2 * √s / (1 - b)))) := by
  have hb1 := sub_pos.mpr hb
  set c := 2 * √s / (1 - b) with hc
  have hc0 : 0 < c := by positivity
  have hx : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  rw [tendsto_order]
  constructor
  · -- below: `μ(u) ≥ -ψ'(u) > μ_c(h(u))`
    intro a ha
    obtain ⟨h, h1, h2⟩ : ∃ h, a < muC h ∧ c < h :=
      ((((continuousAt_muC hc0).eventually_const_lt ha).filter_mono
        (nhdsWithin_le_nhds (s := Ioi c))).and self_mem_nhdsWithin).exists
    filter_upwards [eventually_solH_lt hb hb0 hs h2, self_mem_nhdsWithin] with u h3 hu
    obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
    obtain ⟨H0, H1, H2⟩ := solH_spec hb hb0 hu hs
    have h4 := nuK_le_mfM hb hb0 hu k0 k1 (mfY_solK_pos hb hb0 hu hs)
    have h5 := slopeF_lt H0 hu
    rw [slopeF_eq_nuK H0 hu, H2] at h5
    have h6 := muC_antitone H0 h3.le
    rw [mfMuOf]; linarith
  · intro a ha
    -- a coupling `h < min c 1` with `μ_c(h) < a`
    have hm : muC (min c 1) = muC c := by
      rw [muC_eq_min hc0, muC_eq_min (lt_min hc0 one_pos), min_eq_left (min_le_right c 1)]
    have hm0 : 0 < min c 1 := lt_min hc0 one_pos
    rw [← hm] at ha
    obtain ⟨h, ⟨h1, h2⟩, h3⟩ : ∃ h, (muC h < a ∧ 0 < h) ∧ h < min c 1 :=
      ((((continuousAt_muC hm0).eventually_lt_const ha).and (Ioi_mem_nhds hm0)).filter_mono
        (nhdsWithin_le_nhds (s := Iio (min c 1))) |>.and self_mem_nhdsWithin).exists
    have h4 : Tendsto (fun u : ℝ ↦ -slopeF h u -
        Real.log (1 - b * u / ((1 - b) * (h ^ 2 / 4))) / 2) (𝓝[>] 0) (𝓝 (muC h)) := by
      have h5 : ContinuousAt
          (fun u : ℝ ↦ Real.log (1 - b * u / ((1 - b) * (h ^ 2 / 4))) / 2) 0 := by
        refine (ContinuousAt.log (by fun_prop) ?_).div_const 2
        simp
      have h6 := h5.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [mul_zero, zero_div, sub_zero, Real.log_one] at h6
      simpa using (tendsto_slopeF h2).neg.sub h6
    have h7 : Tendsto (fun u : ℝ ↦ 1 - b * u / ((1 - b) * (h ^ 2 / 4))) (𝓝[>] 0) (𝓝 1) := by
      have hcn : Continuous fun u : ℝ ↦ 1 - b * u / ((1 - b) * (h ^ 2 / 4)) := by fun_prop
      have := (hcn.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    filter_upwards [h4.eventually_lt_const h1, h7.eventually_const_lt one_pos,
      eventually_lt_solH hb hb0 hs h2 (h3.trans_le (min_le_right _ _))
        (h3.trans_le (min_le_left _ _)), self_mem_nhdsWithin] with u g1 g2 g3 hu
    obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
    obtain ⟨H0, H1, H2⟩ := solH_spec hb hb0 hu hs
    have hY := mfY_solK_pos hb hb0 hu hs
    have hX := mfX_pos hb hu k0.le k1
    have hR := mfR_pos hu k0.le k1
    have g4 := slopeF_mono h2 g3.le hu
    rw [slopeF_eq_nuK H0 hu, H2] at g4
    set K := solK b s u
    -- `Y ≥ K X (1 - b u / ((1 - b) T))`
    have hT : h ^ 2 / 4 ≤ couplingK u K := by
      rw [← H1]
      have := pow_le_pow_left₀ h2.le g3.le 2
      linarith
    have g5 : mfX b u K * K * (1 - b * u / ((1 - b) * (h ^ 2 / 4))) ≤ mfY b u K := by
      have h6 : 0 < 1 - K ^ 2 := by nlinarith
      have hT0 : 0 < h ^ 2 / 4 := by positivity
      have e1 : (1 - b) * (h ^ 2 / 4) * (1 - K ^ 2) ^ 2 ≤ K * mfX b u K := by
        rw [couplingK_eq k0.le k1, le_div_iff₀ (by positivity)] at hT
        have := mul_le_mul_of_nonneg_left hT hb1.le
        have := mul_le_mul_of_nonneg_left (mfX_ge (b := b) hb0 hu k0.le k1) k0.le
        nlinarith
      have e2 : (1 - K ^ 2) ^ 2 ≤ K * mfX b u K / ((1 - b) * (h ^ 2 / 4)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have e3 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hb0 (le_of_lt hu))
      have e4 : mfX b u K * K * (1 - b * u / ((1 - b) * (h ^ 2 / 4))) =
          K * mfX b u K - b * u * (K * mfX b u K / ((1 - b) * (h ^ 2 / 4))) := by ring
      rw [e4, mfY]; linarith
    have g6 := Real.log_le_log (mul_pos (mul_pos hX k0) g2) g5
    rw [Real.log_mul (mul_pos hX k0).ne' g2.ne', Real.log_mul hX.ne' k0.ne'] at g6
    rw [mfMuOf, mfM_eq]
    linarith

/-- **The density.** A density `u > 0` with chemical potential `μ` exists exactly above the critical
surface `μ = μ_c(2 √s / (1 - b))`, `s = α² / 4`; it is unique by `LGT.OneLink.strictMonoOn_mfMu`. -/
theorem exists_density_iff (hb : b < 1) (hb0 : 0 ≤ b) (hs : 0 < s) (μ : ℝ) :
    (∃ u, 0 < u ∧ mfMuOf b s u = μ) ↔ muC (2 * √s / (1 - b)) < μ := by
  have hm := strictMonoOn_mfMu hb hb0 hs
  have h0 := tendsto_mfMu_zero hb hb0 hs
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 : muC (2 * √s / (1 - b)) ≤ mfMuOf b s (u / 2) := by
      refine le_of_tendsto h0 ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < u / 2)] with y hy
      exact (hm hy.1 (by exact half_pos hu) hy.2).le
    exact h1.trans_lt (hm (half_pos hu) hu (half_lt_self hu))
  · intro h
    obtain ⟨u1, h1, h2⟩ := ((h0.eventually_lt_const h).and self_mem_nhdsWithin).exists
    obtain ⟨u2, h3, h4⟩ := (((tendsto_mfMu_atTop hb hb0 hs).eventually_gt_atTop μ).and
      (eventually_ge_atTop u1)).exists
    have hc : ContinuousOn (mfMuOf b s) (Icc u1 u2) := fun x hx ↦
      (hasDerivAt_mfMuOf hb hb0 (lt_of_lt_of_le h2 hx.1) hs).continuousAt.continuousWithinAt
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc h4 hc ⟨h1.le, h3.le⟩
    exact ⟨u, lt_of_lt_of_le h2 hu.1, e⟩

end LGT.OneLink
