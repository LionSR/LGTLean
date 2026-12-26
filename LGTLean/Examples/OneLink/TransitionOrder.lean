/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.CriticalLine
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The third-order transition of the `SU(N)` one-link integral

At fixed `0 < h < 1` let `F(μ)` be the large-`N` free energy of the `SU(N)` one-link integral of
arXiv:2008.00773 for `μ > 0`, and `μ_c` the critical value (`LGT.OneLink.muC`). The source states:
"One finds a third order phase transition along the critical line" (Section 3), and "the third
derivative of the free energy is infinite on the critical line" (Summary). Proved here:

* `F' (μ) = x₀(μ)`, the maximizing charge density `LGT.OneLink.chargeDensity`, which is zero for
  `μ ≤ μ_c` (`LGT.OneLink.hasDerivAt_freeEnergy`);
* `F'' (μ) = LGT.OneLink.susceptibility h μ` for every `μ > 0`, zero for `μ ≤ μ_c`
  (`LGT.OneLink.hasDerivAt_chargeDensity`), and `F''` is continuous
  (`LGT.OneLink.continuousAt_susceptibility`);
* the difference quotient of `F''` at `μ_c` tends to `+∞` from the right
  (`LGT.OneLink.tendsto_third_right`) and is zero on the left (`LGT.OneLink.third_left`).

So the first two derivatives are continuous across the critical line and the third is infinite on
one side: the first derivative that fails to be continuous is the third.
-/

open Filter Set

open scoped Topology

namespace LGT.OneLink

variable {h : ℝ}

/-- The charge density `x₀(μ)`: the solution of the saddle-point equation `ψ'(x) = -μ`, or zero if
there is none. -/
noncomputable def chargeDensity (h m : ℝ) : ℝ :=
  open Classical in if H : ∃ x, 0 < x ∧ slopeF h x = -m then H.choose else 0

theorem chargeDensity_of_le (hh : 0 < h) {m : ℝ} (hm : m ≤ muC h) : chargeDensity h m = 0 := by
  rw [chargeDensity, dite_eq_right]
  rintro ⟨x, hx, e⟩
  linarith [slopeF_lt hh hx]

theorem chargeDensity_spec (hh : 0 < h) {m : ℝ} (hm : muC h < m) :
    0 < chargeDensity h m ∧ slopeF h (chargeDensity h m) = -m := by
  have H := exists_slopeF_eq hh hm
  rw [chargeDensity, dite_eq_left H]
  exact H.choose_spec

theorem chargeDensity_nonneg (hh : 0 < h) (m : ℝ) : 0 ≤ chargeDensity h m := by
  rcases le_or_gt m (muC h) with h1 | h1
  · exact (chargeDensity_of_le hh h1).ge
  · exact (chargeDensity_spec hh h1).1.le

theorem continuousAt_chargeDensity (hh : 0 < h) (m : ℝ) : ContinuousAt (chargeDensity h) m := by
  rw [ContinuousAt, tendsto_order]
  have hanti := slopeF_strictAnti hh
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with h0 | h0
    · exact Eventually.of_forall fun y ↦ h0.trans_le (chargeDensity_nonneg hh y)
    · have hm : muC h < m := by
        by_contra hle
        rw [chargeDensity_of_le hh (not_lt.mp hle)] at ha
        linarith
      obtain ⟨p0, p1⟩ := chargeDensity_spec hh hm
      -- a point between `a` and `x₀(m)`
      let b : ℝ := (a + chargeDensity h m) / 2
      have hb0 : 0 < b := by simp only [b]; linarith
      have hab : a < b := by simp only [b]; linarith
      have hbm : b < chargeDensity h m := by simp only [b]; linarith
      have h1 : -m < slopeF h b := p1 ▸ hanti hb0 p0 hbm
      filter_upwards [Ioi_mem_nhds hm, Ioi_mem_nhds (by linarith : -slopeF h b < m)] with y hy hy'
      obtain ⟨q0, q1⟩ := chargeDensity_spec hh hy
      have h2 : slopeF h (chargeDensity h y) < slopeF h b := by
        rw [q1]; linarith [mem_Ioi.mp hy']
      exact hab.trans ((hanti.lt_iff_gt q0 hb0).mp h2)
  · intro b hb
    have hb0 : 0 < b := (chargeDensity_nonneg hh m).trans_lt hb
    have h1 : slopeF h b < -m := by
      rcases le_or_gt m (muC h) with h2 | h2
      · linarith [slopeF_lt hh hb0]
      · obtain ⟨p0, p1⟩ := chargeDensity_spec hh h2
        exact p1 ▸ hanti p0 hb0 hb
    filter_upwards [Iio_mem_nhds (by linarith : m < -slopeF h b)] with y hy
    rcases le_or_gt y (muC h) with h2 | h2
    · rw [chargeDensity_of_le hh h2]; exact hb0
    · obtain ⟨q0, q1⟩ := chargeDensity_spec hh h2
      have h3 : slopeF h b < slopeF h (chargeDensity h y) := by
        rw [q1]; linarith [mem_Iio.mp hy]
      exact (hanti.lt_iff_gt hb0 q0).mp h3

/-- The supporting line of the convex function `F`. -/
theorem freeEnergy_support (hh : 0 < h) {m m' : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m') :
    freeEnergy h m + (m' - m) * chargeDensity h m ≤ freeEnergy h m' := by
  rcases le_or_gt m (muC h) with h1 | h1
  · rw [chargeDensity_of_le hh h1, mul_zero, add_zero,
      freeEnergy_eq_of_le hh (by rwa [abs_of_nonneg hm])]
    exact freeEnergy_zero_le hh m'
  · obtain ⟨p0, p1⟩ := chargeDensity_spec hh h1
    have h2 := le_freeEnergy hh m' p0
    rw [freeEnergy_eq_of_slope hh p0 (by rwa [abs_of_nonneg hm]), abs_of_nonneg hm]
    rw [abs_of_nonneg hm'] at h2
    linarith

/-- **First derivative**: `F'(μ) = x₀(μ)`. -/
theorem hasDerivAt_freeEnergy (hh : 0 < h) {m : ℝ} (hm : 0 < m) :
    HasDerivAt (freeEnergy h) (chargeDensity h m) m := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 := (continuousAt_chargeDensity hh m).eventually (Metric.ball_mem_nhds _ hc)
  filter_upwards [h1, Ioi_mem_nhds hm] with y hy hy0
  have a1 := freeEnergy_support hh hm.le (le_of_lt hy0)
  have a2 := freeEnergy_support hh (le_of_lt hy0) hm.le
  have a3 : |chargeDensity h y - chargeDensity h m| ≤ c := by
    have hy' : dist (chargeDensity h y) (chargeDensity h m) < c := hy
    rw [Real.dist_eq] at hy'
    exact hy'.le
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc freeEnergy h y - freeEnergy h m - (y - m) * chargeDensity h m
      ≤ (y - m) * (chargeDensity h y - chargeDensity h m) := by linarith
    _ ≤ |y - m| * |chargeDensity h y - chargeDensity h m| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ c * |y - m| := by rw [mul_comm]; gcongr

/-! ### The curvature at small charge -/

/-- `ψ''(x) = log x + O(1)` as `x → 0`, for `h < 1`. -/
private theorem tendsto_curvF_sub_log (hh : 0 < h) (h1 : h < 1) :
    ∃ c, Tendsto (fun x ↦ curvF h x - Real.log x) (𝓝[>] 0) (𝓝 c) := by
  have hK := tendsto_paramK hh
  obtain ⟨q0, q1⟩ := paramK₀_lt_one hh h1
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t2 := (hK.const_add 1).log (by positivity)
  have t3 := ((hK.const_sub 1).add (hx.mul (hK.const_add 1))).log
    (by rw [zero_mul, add_zero]; exact (sub_pos.mpr q1).ne')
  exact ⟨_, (t2.sub t3).congr fun x ↦ by rw [curvF]; ring⟩

private theorem eventually_curvF_bounds (hh : 0 < h) (h1 : h < 1) :
    ∀ᶠ x in 𝓝[>] 0, 2 * Real.log x ≤ curvF h x ∧ curvF h x ≤ Real.log x / 2 := by
  obtain ⟨c, hc⟩ := tendsto_curvF_sub_log hh h1
  have hl : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  filter_upwards [hc.eventually_lt_const (lt_add_one c), hc.eventually_const_lt (sub_one_lt c),
    hl.eventually_le_atBot (c - 1), hl.eventually_le_atBot (-2 * (c + 1))] with x a1 a2 a3 a4
  constructor <;> linarith

private theorem exists_curvF_bounds (hh : 0 < h) (h1 : h < 1) : ∃ δ > 0, δ < 1 ∧
    ∀ x, 0 < x → x < δ → 2 * Real.log x ≤ curvF h x ∧ curvF h x ≤ Real.log x / 2 := by
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_curvF_bounds hh h1)
  refine ⟨min δ (1 / 2), lt_min hδ one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one,
    fun x hx hxδ ↦ hs ⟨hx, hxδ.trans_le (min_le_left _ _)⟩⟩

/-- If `f → 0` at `0` and `f' ≤ 0` on `(0, δ)` then `f ≤ 0` on `(0, δ)`. -/
private theorem nonpos_of_deriv {f f' : ℝ → ℝ} {δ : ℝ} (hf : ∀ x ∈ Ioo 0 δ, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo 0 δ, f' x ≤ 0) (hlim : Tendsto f (𝓝[>] 0) (𝓝 0)) {x : ℝ}
    (hx : x ∈ Ioo 0 δ) : f x ≤ 0 := by
  have hanti : AntitoneOn f (Ioo 0 δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 δ)
      (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ ?_) fun y hy ↦ ?_
    · rw [interior_Ioo] at hy; exact (hf y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hy; rw [(hf y hy).deriv]; exact hf' y hy
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
  exact hanti ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2.le

private theorem tendsto_mul_log_zero' : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using this

/-- Two-sided bounds for `-ψ'(x) - μ_c`, the distance from the critical line at which the charge
density is `x`. -/
private theorem slope_bounds (hh : 0 < h) (h1 : h < 1) : ∃ δ > 0, δ < 1 ∧ ∀ x, 0 < x → x < δ →
    (2 * Real.log x ≤ curvF h x ∧ curvF h x ≤ Real.log x / 2) ∧
    (x - x * Real.log x) / 2 ≤ -slopeF h x - muC h ∧
    -slopeF h x - muC h ≤ 2 * (x - x * Real.log x) := by
  obtain ⟨δ, hδ, hδ1, hb⟩ := exists_curvF_bounds hh h1
  refine ⟨δ, hδ, hδ1, fun x hx hxδ ↦ ⟨hb x hx hxδ, ?_, ?_⟩⟩
  all_goals
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hS := ((tendsto_slopeF hh).neg.sub_const (muC h))
    rw [neg_neg, sub_self] at hS
    have hB := hid.sub tendsto_mul_log_zero'
    rw [sub_zero] at hB
    have dB (y : ℝ) (hy : 0 < y) : HasDerivAt (fun x ↦ x - x * Real.log x) (-Real.log y) y :=
      ((hasDerivAt_id y).sub (Real.hasDerivAt_mul_log hy.ne')).congr_deriv (by ring)
    have dS (y : ℝ) (hy : 0 < y) : HasDerivAt (fun x ↦ -slopeF h x - muC h) (-curvF h y) y :=
      (hasDerivAt_slopeF hh hy).neg.sub_const _
  · have h2 := nonpos_of_deriv (δ := δ)
      (f := fun x ↦ (x - x * Real.log x) / 2 - (-slopeF h x - muC h))
      (fun y hy ↦ ((dB y hy.1).div_const 2).sub (dS y hy.1))
      (fun y hy ↦ by have := (hb y hy.1 hy.2).2; linarith)
      (by simpa using (hB.div_const 2).sub hS) ⟨hx, hxδ⟩
    linarith
  · have h2 := nonpos_of_deriv (δ := δ)
      (f := fun x ↦ (-slopeF h x - muC h) - 2 * (x - x * Real.log x))
      (fun y hy ↦ (dS y hy.1).sub ((dB y hy.1).const_mul 2))
      (fun y hy ↦ by have := (hb y hy.1 hy.2).1; linarith)
      (by simpa using hS.sub (hB.const_mul 2)) ⟨hx, hxδ⟩
    linarith

/-! ### The second derivative -/

/-- The second derivative of the free energy in `μ`: `-1 / ψ''(x₀(μ))` beyond the critical line, and
zero before it. -/
noncomputable def susceptibility (h m : ℝ) : ℝ :=
  open Classical in if m ≤ muC h then 0 else (-curvF h (chargeDensity h m))⁻¹

private theorem tendsto_density_right (hh : 0 < h) :
    Tendsto (chargeDensity h) (𝓝[>] muC h) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := (continuousAt_chargeDensity hh (muC h)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (muC h)))
    rwa [chargeDensity_of_le hh le_rfl] at this
  · filter_upwards [self_mem_nhdsWithin] with m hm using (chargeDensity_spec hh hm).1

/-- **Second derivative**: `F''(μ)` exists for every `μ`, also on the critical line, and is zero
for `μ ≤ μ_c`. -/
theorem hasDerivAt_chargeDensity (hh : 0 < h) (h1 : h < 1) (m : ℝ) :
    HasDerivAt (chargeDensity h) (susceptibility h m) m := by
  rcases lt_trichotomy m (muC h) with hm | rfl | hm
  · rw [susceptibility, ite_eq_left hm.le]
    refine (hasDerivAt_const m (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hm] with y hy using chargeDensity_of_le hh (le_of_lt hy)
  · -- on the critical line
    rw [susceptibility, ite_eq_left le_rfl, hasDerivAt_iff_tendsto_slope,
      ← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
    have h0 := chargeDensity_of_le hh (le_refl (muC h))
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, h0, chargeDensity_of_le hh (le_of_lt hy)]
      simp
    · obtain ⟨δ, hδ, hδ1, hb⟩ := slope_bounds hh h1
      have hd := tendsto_density_right hh
      have hlog : Tendsto (fun x : ℝ ↦ 2 * (1 - Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun x : ℝ ↦ 1 - Real.log x) (𝓝[>] 0) atTop :=
          tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp
            Real.tendsto_log_nhdsGT_zero)
        simpa using (tendsto_inv_atTop_zero.comp h2).const_mul 2
      refine squeeze_zero' ?_ ?_ (hlog.comp hd)
      · filter_upwards [self_mem_nhdsWithin] with y hy
        rw [slope_def_field, h0, sub_zero]
        exact div_nonneg (chargeDensity_nonneg hh y) (sub_nonneg.mpr (le_of_lt hy))
      · filter_upwards [self_mem_nhdsWithin, hd (Ioo_mem_nhdsGT hδ)] with y hy hyδ
        have hy' : muC h < y := hy
        obtain ⟨p0, p1⟩ := chargeDensity_spec hh hy'
        have h2 := (hb _ p0 hyδ.2).2.1
        rw [p1, neg_neg] at h2
        have h3 : Real.log (chargeDensity h y) < 0 := Real.log_neg p0 (hyδ.2.trans hδ1)
        rw [slope_def_field, h0, sub_zero, Function.comp_apply, ← div_eq_mul_inv,
          div_le_div_iff₀ (sub_pos.mpr hy') (by linarith)]
        linarith
  · rw [susceptibility, ite_eq_right (not_le.mpr hm)]
    obtain ⟨p0, p1⟩ := chargeDensity_spec hh hm
    have h2 := HasDerivAt.of_local_left_inverse (f := fun x ↦ -slopeF h x)
      (g := chargeDensity h) (a := m) (continuousAt_chargeDensity hh m)
      (hasDerivAt_slopeF hh p0).neg (neg_ne_zero.mpr (curvF_neg p0).ne) (by
        filter_upwards [Ioi_mem_nhds hm] with y hy
        rw [(chargeDensity_spec hh hy).2, neg_neg])
    exact h2

private theorem tendsto_inv_curvF (hh : 0 < h) (h1 : h < 1) :
    Tendsto (fun x ↦ (-curvF h x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp ?_
  have h2 : Tendsto (fun x : ℝ ↦ -(Real.log x / 2)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.atBot_div_const two_pos)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [eventually_curvF_bounds hh h1] with x hx
  linarith [hx.2]

/-- The second derivative of the free energy is continuous in `μ`, also on the critical line. -/
theorem continuousAt_susceptibility (hh : 0 < h) (h1 : h < 1) (m : ℝ) :
    ContinuousAt (susceptibility h) m := by
  rcases lt_trichotomy m (muC h) with hm | rfl | hm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hm] with y hy
    rw [susceptibility, ite_eq_left (le_of_lt hy)]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun y hy ↦ ?_) ?_
      · rw [susceptibility, ite_eq_left (mem_Iic.mp hy)]
      · rw [susceptibility, ite_eq_left le_rfl]
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      have e : susceptibility h (muC h) = 0 := by rw [susceptibility, ite_eq_left le_rfl]
      rw [e]
      refine ((tendsto_inv_curvF hh h1).comp (tendsto_density_right hh)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [susceptibility, ite_eq_right (not_le.mpr hy), Function.comp_apply]
  · obtain ⟨p0, p1⟩ := chargeDensity_spec hh hm
    obtain ⟨k0, k1, -⟩ := paramK_spec h p0
    have hc : ContinuousAt (curvF h) (chargeDensity h m) := by
      have hK := continuousAt_paramK (h := h) p0
      have hb : 0 < 1 - paramK h (chargeDensity h m) := sub_pos.mpr k1
      have a1 : chargeDensity h m ≠ 0 := p0.ne'
      have a2 : 1 + paramK h (chargeDensity h m) ≠ 0 := by positivity
      have a3 : (1 - paramK h (chargeDensity h m)) +
          chargeDensity h m * (1 + paramK h (chargeDensity h m)) ≠ 0 := by positivity
      unfold curvF
      exact ((Real.continuousAt_log a1).add ((continuousAt_const.add hK).log a2)).sub
        (((continuousAt_const.sub hK).add (continuousAt_id.mul (continuousAt_const.add hK))).log a3)
    have h2 := (ContinuousAt.comp (f := chargeDensity h) hc
      (continuousAt_chargeDensity hh m)).neg.inv₀ (neg_ne_zero.mpr (curvF_neg p0).ne)
    refine h2.congr ?_
    filter_upwards [Ioi_mem_nhds hm] with y hy
    rw [susceptibility, ite_eq_right (not_le.mpr hy)]
    rfl

/-! ### The third derivative -/

/-- Before the critical line the second derivative is constant. -/
theorem third_left {m : ℝ} (hm : m < muC h) :
    (susceptibility h m - susceptibility h (muC h)) / (m - muC h) = 0 := by
  rw [susceptibility, susceptibility, ite_eq_left hm.le, ite_eq_left le_rfl, sub_zero, zero_div]

/-- **The third derivative is infinite on the critical line**: the difference quotient of `F''`
from the right tends to `+∞`. -/
theorem tendsto_third_right (hh : 0 < h) (h1 : h < 1) :
    Tendsto (fun m ↦ (susceptibility h m - susceptibility h (muC h)) / (m - muC h))
      (𝓝[>] muC h) atTop := by
  obtain ⟨δ, hδ, hδ1, hb⟩ := slope_bounds hh h1
  have hd := tendsto_density_right hh
  -- `4 |log x| (x - x log x) → 0`
  have hlim : Tendsto (fun x : ℝ ↦ (-2 * Real.log x) * (2 * (x - x * Real.log x)))
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h2 := tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) one_half_pos
      have h3 := ((tendsto_mul_log_zero'.const_mul (-4)).add ((h2.pow 2).const_mul 4))
      have e : (-4 * 0 + 4 * 0 ^ 2 : ℝ) = 0 := by norm_num
      rw [e] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : (0 : ℝ) < x := hx
      have h4 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx'.le]; norm_num
      rw [mul_pow, h4]
      ring
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
      have h2 : Real.log x < 0 := Real.log_neg hx.1 hx.2
      have h3 : 0 < x - x * Real.log x := by nlinarith [hx.1]
      have h4 : 0 < -2 * Real.log x * (2 * (x - x * Real.log x)) :=
        mul_pos (by linarith) (by linarith)
      exact h4
  have h2 := (tendsto_inv_nhdsGT_zero.comp hlim).comp hd
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [self_mem_nhdsWithin, hd (Ioo_mem_nhdsGT hδ)] with m hm hmδ
  have hm' : muC h < m := hm
  obtain ⟨p0, p1⟩ := chargeDensity_spec hh hm'
  obtain ⟨⟨c1, c2⟩, -, c3⟩ := hb _ p0 hmδ.2
  rw [p1, neg_neg] at c3
  have h4 := curvF_neg (h := h) p0
  have h5 : 0 < m - muC h := sub_pos.mpr hm'
  rw [susceptibility, susceptibility, ite_eq_right (not_le.mpr hm'), ite_eq_left le_rfl, sub_zero,
    div_eq_mul_inv, ← mul_inv, Function.comp_apply, Function.comp_apply]
  refine inv_anti₀ (mul_pos (by linarith) h5) ?_
  exact mul_le_mul (by linarith) c3 h5.le (by linarith)

end LGT.OneLink
