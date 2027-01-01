/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.ChargeSlope

/-!
# The critical line of the `SU(N)` one-link integral

The large-`N` free energy of the `SU(N)` one-link integral of arXiv:2008.00773 is
`F(h, μ) = sup_{x > 0} (|μ| x + ψ(x))` (`LGT.OneLink.tendsto_log_sunSeries`). The slope `ψ'(x)`
tends to `-μ_c(h)` as `x → 0`, where (`LGT.OneLink.muC`, `LGT.OneLink.tendsto_slopeF`)
`μ_c(h) = log ((1 + √(1 - h²)) / h) - √(1 - h²)` for `h < 1` and `μ_c(h) = 0` for `h ≥ 1`: equation
`critical_line` of the source. Hence

* for `|μ| ≤ μ_c(h)` the free energy is that of `U(N)` (`LGT.OneLink.freeEnergy_eq_of_le`);
* for `|μ| > μ_c(h)` it is larger (`LGT.OneLink.freeEnergy_lt_of_lt`), and the maximum is attained
  at a unique `x > 0` (`LGT.OneLink.exists_slopeF_eq`);
* for `h ≥ 1` the two groups differ at every `μ ≠ 0`.

The `U(N)` value is the Gross–Witten–Wadia free energy, `h² / 4` for `h ≤ 1` and
`h - ½ log h - ¾` for `h ≥ 1` (`LGT.OneLink.freeEnergy_zero_of_lt`,
`LGT.OneLink.freeEnergy_zero_of_ge`).
-/

open Filter Set

open scoped Topology

namespace LGT.OneLink

variable {h : ℝ}

/-! ### The parameter as `x → 0` -/

/-- The limit of `K` as `x → 0`: `((1 - √(1 - h²)) / h)²` for `h < 1`, and `1` for `h ≥ 1`. -/
noncomputable def paramK₀ (h : ℝ) : ℝ := if h < 1 then ((1 - √(1 - h ^ 2)) / h) ^ 2 else 1

/-- The critical value of `μ`, equation `critical_line` of arXiv:2008.00773; zero for `h ≥ 1`. -/
noncomputable def muC (h : ℝ) : ℝ :=
  if h < 1 then Real.log ((1 + √(1 - h ^ 2)) / h) - √(1 - h ^ 2) else 0

private theorem paramK₀_props (hh : 0 < h) (h1 : h < 1) :
    0 < paramK₀ h ∧ paramK₀ h < 1 ∧ paramK₀ h / (1 + paramK₀ h) ^ 2 = h ^ 2 / 4 ∧
      1 + paramK₀ h = 2 / (1 + √(1 - h ^ 2)) := by
  have hr0 : 0 < 1 - h ^ 2 := by nlinarith
  have hr : 0 < √(1 - h ^ 2) := Real.sqrt_pos.mpr hr0
  have hr2 : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hr0.le
  have hr1 : √(1 - h ^ 2) < 1 := by nlinarith [sq_nonneg h, pow_pos hh 2]
  rw [paramK₀, ite_eq_left h1]
  set r := √(1 - h ^ 2) with hrdef
  have e : ((1 - r) / h) ^ 2 = (1 - r) / (1 + r) := by
    rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(1 - r)) * hr2
  have hb : 0 < 1 - r := sub_pos.mpr hr1
  rw [e]
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith), ?_, by field_simp; ring⟩
  have e2 : 1 + (1 - r) / (1 + r) = 2 / (1 + r) := by field_simp; ring
  rw [e2]
  field_simp
  linear_combination (-4 : ℝ) * hr2

theorem paramK₀_lt_one (hh : 0 < h) (h1 : h < 1) : 0 < paramK₀ h ∧ paramK₀ h < 1 :=
  ⟨(paramK₀_props hh h1).1, (paramK₀_props hh h1).2.1⟩

theorem paramK₀_le_one (hh : 0 < h) : 0 < paramK₀ h ∧ paramK₀ h ≤ 1 := by
  by_cases h1 : h < 1
  · exact ⟨(paramK₀_props hh h1).1, (paramK₀_props hh h1).2.1.le⟩
  · rw [paramK₀, ite_eq_right h1]; exact ⟨one_pos, le_rfl⟩

private theorem ratio_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    a / (1 + a) ^ 2 < b / (1 + b) ^ 2 := by
  have hb0 : 0 < b := ha.trans_lt hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : a * b < 1 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr h1)]

theorem tendsto_paramK (hh : 0 < h) : Tendsto (paramK h) (𝓝[>] 0) (𝓝 (paramK₀ h)) := by
  obtain ⟨p0, p1⟩ := paramK₀_le_one hh
  have hs : paramK₀ h / (1 + paramK₀ h) ^ 2 ≤ h ^ 2 / 4 := by
    by_cases h1 : h < 1
    · exact (paramK₀_props hh h1).2.2.1.le
    · rw [paramK₀, ite_eq_right h1]
      have := not_lt.mp h1
      norm_num
      nlinarith
  rw [tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with y hy using h0.trans_le (paramK_spec h hy).1
    · have ha1 : a < 1 := ha.trans_le p1
      have hc : ContinuousAt (fun y ↦ couplingK y a) 0 := by unfold couplingK; fun_prop
      have e : couplingK 0 a = a / (1 + a) ^ 2 := by rw [couplingK]; field_simp; ring
      have h2 : couplingK 0 a < h ^ 2 / 4 := by rw [e]; exact (ratio_lt h0 ha p1).trans_le hs
      filter_upwards [self_mem_nhdsWithin,
        (hc.eventually_lt_const h2).filter_mono nhdsWithin_le_nhds] with y hy h3
      obtain ⟨j0, j1, hj⟩ := paramK_spec h hy
      by_contra hle
      rcases (not_lt.mp hle).eq_or_lt with e | hlt
      · rw [← e, hj] at h3; exact lt_irrefl _ h3
      · exact absurd ((couplingK_lt hy j0 hlt ha1).trans h3) (by rw [hj]; exact lt_irrefl _)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    obtain ⟨j0, j1, hj⟩ := paramK_spec h hy'
    by_cases h1 : h < 1
    · obtain ⟨-, q1, q2, -⟩ := paramK₀_props hh h1
      by_contra hle
      have h4 := ratio_lt p0.le (hb.trans_le (not_lt.mp hle)) j1.le
      rw [q2, ← hj, couplingK] at h4
      have hb' : 0 < 1 - paramK h y := sub_pos.mpr j1
      have h5 : paramK h y / (1 + paramK h y) ^ 2 ≤
          paramK h y * (1 / (1 + paramK h y) + y / (1 - paramK h y)) ^ 2 := by
        rw [div_eq_mul_one_div, ← one_div_pow]
        have : 0 ≤ y / (1 - paramK h y) := by positivity
        gcongr
        linarith
      linarith
    · rw [paramK₀, ite_eq_right h1] at hb
      exact j1.trans hb

/-- `x / (1 - K) → h / (2 √K₀) - 1 / (1 + K₀)`. -/
private theorem tendsto_ratio (hh : 0 < h) : Tendsto (fun x ↦ x / (1 - paramK h x)) (𝓝[>] 0)
    (𝓝 (h / 2 / √(paramK₀ h) - 1 / (1 + paramK₀ h))) := by
  obtain ⟨p0, p1⟩ := paramK₀_le_one hh
  have hK := tendsto_paramK hh
  have h1 := ((Real.continuous_sqrt.tendsto _).comp hK)
  have h2 := (tendsto_const_nhds (x := h / 2)).div h1 (Real.sqrt_pos.mpr p0).ne'
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).div (hK.const_add 1) (by positivity)
  refine (h2.sub h3).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have := sum_eq_of_param hh hx
  simp only [Pi.div_apply, Function.comp_apply]
  linarith

/-- `x log x` tends to `0` from the right. -/
theorem tendsto_mul_log_zero : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using this

private theorem tendsto_id_zero : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- The quantities that enter `ψ` and `ψ'` for `h ≥ 1`. -/
private theorem tendsto_of_ge (hh : 1 ≤ h) :
    Tendsto (paramK h) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun x ↦ x / (1 - paramK h x)) (𝓝[>] 0) (𝓝 ((h - 1) / 2)) ∧
    Tendsto (fun x ↦ x * Real.log (1 - paramK h x)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x ↦ Real.log (((1 - paramK h x) + x * (1 + paramK h x)) / (1 - paramK h x)))
      (𝓝[>] 0) (𝓝 (Real.log h)) := by
  have hh0 : 0 < h := one_pos.trans_le hh
  have hK := tendsto_paramK hh0
  have hR := tendsto_ratio hh0
  have e0 : paramK₀ h = 1 := by rw [paramK₀, ite_eq_right (not_lt.mpr hh)]
  rw [e0] at hK hR
  have e1 : h / 2 / √1 - 1 / (1 + 1) = (h - 1) / 2 := by rw [Real.sqrt_one]; ring
  rw [e1] at hR
  refine ⟨hK, hR, ?_, ?_⟩
  · have h1 : Tendsto (fun x ↦ (1 - paramK h x) * Real.log (1 - paramK h x)) (𝓝[>] 0) (𝓝 0) := by
      have h2 := hK.const_sub 1
      rw [sub_self] at h2
      have := (Real.continuous_mul_log.tendsto 0).comp h2
      rw [zero_mul] at this
      exact this
    have h3 := hR.mul h1
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : 1 - paramK h x ≠ 0 := (sub_pos.mpr (paramK_spec h hx).2.1).ne'
    field_simp
  · have h1 := (hR.mul (hK.const_add 1)).const_add 1
    have e2 : 1 + (h - 1) / 2 * (1 + 1) = h := by ring
    rw [e2] at h1
    refine ((Real.continuousAt_log hh0.ne').tendsto.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : 1 - paramK h x ≠ 0 := (sub_pos.mpr (paramK_spec h hx).2.1).ne'
    rw [Function.comp_apply]
    congr 1
    field_simp

/-- **The slope of the exponent at zero charge is `-μ_c(h)`.** -/
theorem tendsto_slopeF (hh : 0 < h) : Tendsto (slopeF h) (𝓝[>] 0) (𝓝 (-muC h)) := by
  by_cases h1 : h < 1
  · obtain ⟨q0, q1, q2, q3⟩ := paramK₀_props hh h1
    have hK := tendsto_paramK hh
    have b0 : (1 - paramK₀ h) ≠ 0 := (sub_pos.mpr q1).ne'
    have b1 : (1 + paramK₀ h) ≠ 0 := by positivity
    have t1 := (hK.const_sub 1).log b0
    have t2 := (hK.const_add 1).log b1
    have t3 := ((hK.const_sub 1).add (tendsto_id_zero.mul (hK.const_add 1))).log
      (by rw [zero_mul, add_zero]; exact b0)
    have t4 := (hK.const_mul 2).div (hK.const_add 1) b1
    have t := (((((tendsto_mul_log_zero.const_add (Real.log (h / 2) + 1)).add t1).add
      ((tendsto_id_zero.const_add 1).mul t2)).sub
        ((tendsto_id_zero.const_add 1).mul t3))).sub t4
    have e : Real.log (h / 2) + 1 + 0 + Real.log (1 - paramK₀ h) +
        (1 + 0) * Real.log (1 + paramK₀ h) -
        (1 + 0) * Real.log (1 - paramK₀ h + 0 * (1 + paramK₀ h)) -
        2 * paramK₀ h / (1 + paramK₀ h) = -muC h := by
      have hr0 : 0 ≤ √(1 - h ^ 2) := Real.sqrt_nonneg _
      have e1 : 2 * paramK₀ h / (1 + paramK₀ h) = 1 - √(1 - h ^ 2) := by
        have : paramK₀ h = 2 / (1 + √(1 - h ^ 2)) - 1 := by linarith
        rw [q3, this]; field_simp; ring
      rw [e1, muC, ite_eq_left h1, q3, zero_mul, add_zero, Real.log_div hh.ne' two_ne_zero,
        Real.log_div two_ne_zero (by positivity), Real.log_div (by positivity) hh.ne']
      ring_nf
    rw [e] at t
    exact t
  · have h1' := not_lt.mp h1
    obtain ⟨hK, hR, hL, hC⟩ := tendsto_of_ge h1'
    have t2 := (hK.const_add 1).log (by norm_num)
    have t4 := (hK.const_mul 2).div (hK.const_add 1) (by norm_num)
    have t := ((((tendsto_mul_log_zero.const_add (Real.log (h / 2) + 1)).sub hL).add
      ((tendsto_id_zero.const_add 1).mul t2)).sub ((tendsto_id_zero.const_add 1).mul hC)).sub t4
    have e : Real.log (h / 2) + 1 + 0 - 0 + (1 + 0) * Real.log (1 + 1) -
        (1 + 0) * Real.log h - 2 * 1 / (1 + 1) = -muC h := by
      rw [muC, ite_eq_right h1, Real.log_div hh.ne' two_ne_zero]
      ring_nf
    rw [e] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    obtain ⟨j0, j1, -⟩ := paramK_spec h hx'
    have hb : 0 < 1 - paramK h x := sub_pos.mpr j1
    have hc : 0 < (1 - paramK h x) + x * (1 + paramK h x) := by positivity
    simp only [Pi.div_apply]
    rw [slopeF, Real.log_div hc.ne' hb.ne']
    ring

/-- `ψ'(x) < -μ_c(h)` for every `x > 0`. -/
theorem slopeF_lt (hh : 0 < h) {x : ℝ} (hx : 0 < x) : slopeF h x < -muC h := by
  have h1 : slopeF h (x / 2) ≤ -muC h := by
    refine ge_of_tendsto (tendsto_slopeF hh) ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < x / 2)] with y hy
    exact ((slopeF_strictAnti hh) (mem_Ioi.mpr hy.1) (mem_Ioi.mpr (by positivity)) hy.2).le
  exact (slopeF_strictAnti hh (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr hx)
    (by linarith)).trans_le h1

theorem muC_nonneg (hh : 0 < h) : 0 ≤ muC h := by
  have h1 : ∀ x > 0, slopeF h x ≤ 0 := fun x hx ↦ by
    have h2 := chargeF_le_tangent hh hx (by linarith : 0 < x + 1)
    have h3 := chargeF_le_tangent hh (by positivity : 0 < x / 2 + x / 2) hx
    by_contra hneg
    -- a positive slope would make `ψ` increase to the left of `x`
    have h4 := chargeF_antitone hh (by positivity : 0 < x / 2) (by linarith : x / 2 ≤ x)
    have h5 := chargeF_le_tangent hh hx (by positivity : 0 < x / 2)
    have : 0 < slopeF h x * (x / 2) := mul_pos (not_le.mp hneg) (by positivity)
    nlinarith
  have h2 := le_of_tendsto (tendsto_slopeF hh)
    (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ h1 x hx)
  linarith

/-! ### The two regimes -/

/-- The slope takes every value below `-μ_c(h)`. -/
theorem exists_slopeF_eq (hh : 0 < h) {m : ℝ} (hm : muC h < m) :
    ∃ x, 0 < x ∧ slopeF h x = -m := by
  -- near zero the slope exceeds `-m`
  obtain ⟨a, ha, ha0⟩ := (((tendsto_slopeF hh).eventually_const_lt
    (neg_lt_neg hm)).and self_mem_nhdsWithin).exists
  have ha0' : (0 : ℝ) < a := ha0
  -- for large `x` it is below `-m`: `ψ'(x) ≤ log (h/2) + 1 + log 2 - log x`
  have hbd (x : ℝ) (hx : 0 < x) : slopeF h x ≤ Real.log (h / 2) + 1 - Real.log x := by
    obtain ⟨j0, j1, -⟩ := paramK_spec h hx
    have hb : 0 < 1 - paramK h x := sub_pos.mpr j1
    have h1 : Real.log (x * (1 + paramK h x)) ≤
        Real.log ((1 - paramK h x) + x * (1 + paramK h x)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul hx.ne' (by positivity)] at h1
    have h2 : Real.log (1 - paramK h x) ≤ 0 := Real.log_nonpos hb.le (by linarith)
    have h3 : 0 ≤ 2 * paramK h x / (1 + paramK h x) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + x)
    rw [slopeF]
    nlinarith
  let b : ℝ := max a (Real.exp (Real.log (h / 2) + 1 + m))
  have hb0 : 0 < b := ha0'.trans_le (le_max_left _ _)
  have hb : slopeF h b ≤ -m := by
    refine (hbd b hb0).trans ?_
    have : Real.log (h / 2) + 1 + m ≤ Real.log b := by
      rw [← Real.log_exp (Real.log (h / 2) + 1 + m)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    linarith
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc' (le_max_left a _) (f := slopeF h)
    (fun x hx ↦ (hasDerivAt_slopeF hh (ha0'.trans_le hx.1)).continuousAt.continuousWithinAt)
    ⟨hb, ha.le⟩
  exact ⟨x, ha0'.trans_le hx.1, e⟩

/-- The maximum of `|μ| x + ψ(x)` is attained where the slope is `-|μ|`. -/
theorem freeEnergy_eq_of_slope (hh : 0 < h) {μ x : ℝ} (hx : 0 < x) (e : slopeF h x = -|μ|) :
    freeEnergy h μ = |μ| * x + chargeF h x := by
  refine le_antisymm ?_ (le_freeEnergy hh μ hx)
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.mpr one_pos⟩⟩
  refine ciSup_le fun y ↦ ?_
  have h1 := chargeF_le_tangent hh hx y.2
  rw [e] at h1
  linarith

theorem chargeF_le_zero (hh : 0 < h) {x : ℝ} (hx : 0 < x) : chargeF h x ≤ freeEnergy h 0 := by
  simpa using le_freeEnergy hh 0 hx

theorem freeEnergy_zero_le (hh : 0 < h) (μ : ℝ) : freeEnergy h 0 ≤ freeEnergy h μ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.mpr one_pos⟩⟩
  refine ciSup_le fun y ↦ ?_
  have hy : (0 : ℝ) < y := y.2
  have h1 := le_freeEnergy hh μ hy
  have : 0 ≤ |μ| * y := by positivity
  simp only [abs_zero, zero_mul, zero_add]
  linarith

/-- **The `U(N)` regime.** For `|μ| ≤ μ_c(h)` the `SU(N)` free energy is that of `U(N)`. -/
theorem freeEnergy_eq_of_le (hh : 0 < h) {μ : ℝ} (hμ : |μ| ≤ muC h) :
    freeEnergy h μ = freeEnergy h 0 := by
  refine le_antisymm ?_ (freeEnergy_zero_le hh μ)
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.mpr one_pos⟩⟩
  refine ciSup_le fun x ↦ ?_
  have hx : (0 : ℝ) < x := x.2
  -- compare with charges `y → 0`
  have hlim : Tendsto (fun y : ℝ ↦ |μ| * y + freeEnergy h 0) (𝓝[>] 0) (𝓝 (freeEnergy h 0)) := by
    have := (tendsto_id_zero.const_mul |μ|).add_const (freeEnergy h 0)
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  have h1 := chargeF_le_tangent hh hy.1 hx
  have h2 := slopeF_lt hh hy.1
  have h3 := chargeF_le_zero hh hy.1
  have h4 : 0 ≤ (x : ℝ) - y := by linarith [hy.2]
  have h5 : slopeF h y * (x - y) ≤ -|μ| * (x - y) :=
    mul_le_mul_of_nonneg_right (by linarith) h4
  linarith

/-- **Beyond the critical line** the `SU(N)` free energy is larger than that of `U(N)`. -/
theorem freeEnergy_lt_of_lt (hh : 0 < h) {μ : ℝ} (hμ : muC h < |μ|) :
    freeEnergy h 0 < freeEnergy h μ := by
  let m : ℝ := (muC h + |μ|) / 2
  have hm : muC h < m := by simp only [m]; linarith
  have hm2 : m < |μ| := by simp only [m]; linarith
  have hm0 : 0 ≤ m := (muC_nonneg hh).trans hm.le
  obtain ⟨z, hz, e⟩ := exists_slopeF_eq hh hm
  have h1 : freeEnergy h 0 ≤ chargeF h z + m * z := by
    have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.mpr one_pos⟩⟩
    refine ciSup_le fun y ↦ ?_
    have hy : (0 : ℝ) < y := y.2
    have h2 := chargeF_le_tangent hh hz hy
    rw [e] at h2
    have : 0 ≤ m * y := by positivity
    simp only [abs_zero, zero_mul, zero_add]
    linarith
  have h2 := le_freeEnergy hh μ hz
  have h3 : m * z < |μ| * z := by gcongr
  linarith

/-- The two free energies agree exactly on `|μ| ≤ μ_c(h)`. -/
theorem freeEnergy_eq_iff (hh : 0 < h) (μ : ℝ) :
    freeEnergy h μ = freeEnergy h 0 ↔ |μ| ≤ muC h :=
  ⟨fun e ↦ not_lt.mp fun hlt ↦ (freeEnergy_lt_of_lt hh hlt).ne' e, freeEnergy_eq_of_le hh⟩

/-! ### The `U(N)` value -/

/-- The `U(N)` free energy is the limit of the exponent at zero charge. -/
theorem tendsto_chargeF (hh : 0 < h) :
    Tendsto (chargeF h) (𝓝[>] 0) (𝓝 (freeEnergy h 0)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.mpr one_pos⟩⟩
    obtain ⟨⟨z, hz⟩, hz'⟩ := exists_lt_of_lt_ciSup ha
    simp only [abs_zero, zero_mul, zero_add] at hz'
    have hz0 : 0 < z := hz
    filter_upwards [Ioo_mem_nhdsGT hz0] with y hy
    exact hz'.trans_le (chargeF_antitone hh hy.1 hy.2.le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with y hy using (chargeF_le_zero hh hy).trans_lt hb

private theorem tendsto_weightF : Tendsto weightF (𝓝[>] 0) (𝓝 0) := by
  have h1 := (((tendsto_id_zero.const_mul (3 / 2)).sub
    ((((tendsto_id_zero.const_add 1).pow 2).mul ((tendsto_id_zero.const_add 1).log
      (by norm_num))).div_const 2))).add ((tendsto_id_zero.mul tendsto_mul_log_zero).div_const 2)
  simp only [mul_zero, add_zero, Real.log_one, zero_div, sub_zero] at h1
  refine h1.congr fun x ↦ ?_
  rw [weightF]; ring

private theorem tendsto_charge_log (h : ℝ) :
    Tendsto (fun x : ℝ ↦ x * Real.log (h / 2) + weightF x) (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_id_zero.mul_const (Real.log (h / 2))).add tendsto_weightF
  simpa using this

/-- The strong-coupling phase of the Gross–Witten–Wadia model. -/
theorem freeEnergy_zero_of_lt (hh : 0 < h) (h1 : h < 1) : freeEnergy h 0 = h ^ 2 / 4 := by
  obtain ⟨q0, q1, q2, -⟩ := paramK₀_props hh h1
  have hK := tendsto_paramK hh
  have b0 : (1 - paramK₀ h) ≠ 0 := (sub_pos.mpr q1).ne'
  have b1 : (1 + paramK₀ h) ≠ 0 := by positivity
  have hx := tendsto_id_zero
  have t1 := (hK.const_sub 1).log b0
  have t2 := (hK.const_add 1).log b1
  have t3 := (((hK.const_sub 1).add (hx.mul (hK.const_add 1))).div (hx.const_add 1)
    (by norm_num)).log (by rw [zero_mul, add_zero, add_zero, div_one]; exact b0)
  have t := (((((((hx.const_mul 2).const_add 1).mul t1).add
    (((hx.pow 2).add (hx.const_mul 2)).mul t2)).sub
      (((hx.const_add 1).pow 2).mul t3)).div_const 2).add
    (hK.div ((hK.const_add 1).pow 2) (pow_ne_zero 2 b1))).add
    (((hx.const_mul 2).mul hK).div (hK.const_sub 1) b0) |>.sub
      ((hx.mul hK).div (hK.const_add 1) b1)
  have t' := (tendsto_charge_log h).add t
  have h2 := tendsto_nhds_unique (tendsto_chargeF hh) t'
  rw [h2, ← q2]
  norm_num

/-- The weak-coupling phase of the Gross–Witten–Wadia model. -/
theorem freeEnergy_zero_of_ge (hh : 1 ≤ h) :
    freeEnergy h 0 = h - Real.log h / 2 - 3 / 4 := by
  obtain ⟨hK, hR, hL, hC⟩ := tendsto_of_ge hh
  have hh0 : 0 < h := one_pos.trans_le hh
  have hx := tendsto_id_zero
  have t2 := (hK.const_add 1).log (by norm_num)
  have t5 := (hx.const_add 1).log (by norm_num)
  have t := ((((((hx.pow 2).add (hx.const_mul 2)).mul t2).sub (hx.mul hL)).sub
      (((hx.const_add 1).pow 2).mul (hC.sub t5))).div_const 2).add
    (hK.div ((hK.const_add 1).pow 2) (by norm_num)) |>.add
    ((hR.mul hK).const_mul 2) |>.sub ((hx.mul hK).div (hK.const_add 1) (by norm_num))
  have t' := (tendsto_charge_log h).add t
  have e : (0 : ℝ) + ((((0 ^ 2 + 2 * 0) * Real.log (1 + 1) - 0 * 0 -
      (1 + 0) ^ 2 * (Real.log h - Real.log (1 + 0))) / 2 + 1 / (1 + 1) ^ 2 +
      2 * ((h - 1) / 2 * 1)) - 0 * 1 / (1 + 1)) = h - Real.log h / 2 - 3 / 4 := by
    simp only [add_zero, Real.log_one]; ring
  rw [e] at t'
  refine tendsto_nhds_unique (tendsto_chargeF hh0) (t'.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0 : ℝ) < x := hx
  obtain ⟨j0, j1, -⟩ := paramK_spec h hx'
  have hb : 0 < 1 - paramK h x := sub_pos.mpr j1
  have hc : 0 < (1 - paramK h x) + x * (1 + paramK h x) := by positivity
  simp only [Pi.div_apply]
  rw [chargeF, limitF, Real.log_div hc.ne' hb.ne', Real.log_div hc.ne' (by positivity)]
  ring

end LGT.OneLink
