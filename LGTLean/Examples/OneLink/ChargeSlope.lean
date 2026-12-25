/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.FreeEnergy
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The exponent of a charge: slope and curvature

For `h > 0` and `x > 0` let `ψ(x) = x log (h/2) + f(x) + Φ(h, x)` be the exponent
`LGT.OneLink.chargeF` of the charge `q = x N` in the `SU(N)` one-link integral of arXiv:2008.00773,
and `K` the parameter of the coupling (`LGT.OneLink.paramK`). Then
`ψ'(x) = log (h/2) + 1 + x log x + log (1 - K) + (1 + x) log (1 + K)`
`- (1 + x) log ((1 - K) + x (1 + K)) - 2 K / (1 + K)` (`LGT.OneLink.hasDerivAt_chargeF`) and
`ψ''(x) = log (x (1 + K) / ((1 - K) + x (1 + K))) < 0` (`LGT.OneLink.hasDerivAt_slopeF`).
The equation `ψ'(x) = -|μ|` is the saddle-point equation `saddle_eq_sun1` of the source.
-/

open Filter Set

open scoped Topology

namespace LGT.OneLink

variable {h x : ℝ}

theorem couplingK_lt {K K' : ℝ} (hx : 0 < x) (h0 : 0 ≤ K) (hlt : K < K') (h1 : K' < 1) :
    couplingK x K < couplingK x K' :=
  strictMonoOn_couplingK hx h1 ⟨h0, hlt.le⟩ ⟨h0.trans hlt.le, le_rfl⟩ hlt

theorem paramK_eq (hx : 0 < x) {K : ℝ} (h0 : 0 ≤ K) (h1 : K < 1)
    (hK : couplingK x K = h ^ 2 / 4) : paramK h x = K := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hx
  rcases lt_trichotomy (paramK h x) K with hlt | heq | hlt
  · exact absurd (hk.trans hK.symm) (couplingK_lt hx k0 hlt h1).ne
  · exact heq
  · exact absurd (hK.trans hk.symm) (couplingK_lt hx h0 hlt k1).ne

theorem paramK_pos (hh : 0 < h) (hx : 0 < x) : 0 < paramK h x := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hx
  refine lt_of_le_of_ne k0 fun h0 ↦ ?_
  rw [← h0, couplingK_zero] at hk
  have : 0 < h ^ 2 / 4 := by positivity
  linarith

theorem continuousAt_paramK (hx : 0 < x) : ContinuousAt (paramK h) x := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hx
  have hc (a : ℝ) (ha : a < 1) : ContinuousAt (fun y ↦ couplingK y a) x := by
    unfold couplingK; fun_prop
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with h0 | h0
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact h0.trans_le (paramK_spec h hy).1
    · have h2 : couplingK x a < h ^ 2 / 4 := hk ▸ couplingK_lt hx h0 ha k1
      filter_upwards [Ioi_mem_nhds hx, (hc a (ha.trans k1)).eventually_lt_const h2] with y hy h3
      obtain ⟨j0, j1, hj⟩ := paramK_spec h hy
      by_contra hle
      rcases (not_lt.mp hle).eq_or_lt with e | hlt
      · rw [← e, hj] at h3; exact lt_irrefl _ h3
      · exact absurd ((couplingK_lt hy j0 hlt (ha.trans k1)).trans h3)
          (by rw [hj]; exact lt_irrefl _)
  · intro b hb
    rcases le_or_gt 1 b with h0 | h0
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (paramK_spec h hy).2.1.trans_le h0
    · have h2 : h ^ 2 / 4 < couplingK x b := hk ▸ couplingK_lt hx k0 hb h0
      filter_upwards [Ioi_mem_nhds hx, (hc b h0).eventually_const_lt h2] with y hy h3
      obtain ⟨j0, j1, hj⟩ := paramK_spec h hy
      by_contra hle
      rcases (not_lt.mp hle).eq_or_lt with e | hlt
      · rw [e, hj] at h3; exact lt_irrefl _ h3
      · exact absurd (h3.trans (couplingK_lt hy (k0.trans hb.le) hlt j1))
          (by rw [hj]; exact lt_irrefl _)

/-- `x` as a function of `K` at fixed `h`. -/
noncomputable def chargeOfK (h K : ℝ) : ℝ := (1 - K) * (h / 2 / √K - 1 / (1 + K))

theorem sum_eq_of_param (hh : 0 < h) (hx : 0 < x) :
    1 / (1 + paramK h x) + x / (1 - paramK h x) = h / 2 / √(paramK h x) := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hx
  have hK := paramK_pos hh hx
  have hb : 0 < 1 - paramK h x := sub_pos.mpr k1
  have hs : 0 < √(paramK h x) := Real.sqrt_pos.mpr hK
  rw [eq_div_iff hs.ne']
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt k0, mul_comm, ← couplingK, hk]
  ring

theorem chargeOfK_paramK (hh : 0 < h) (hx : 0 < x) : chargeOfK h (paramK h x) = x := by
  have hb : 0 < 1 - paramK h x := sub_pos.mpr (paramK_spec h hx).2.1
  rw [chargeOfK, ← sum_eq_of_param hh hx]
  field_simp
  ring

/-- The derivative of `K` in `x` at fixed `h`. -/
noncomputable def paramK' (h x : ℝ) : ℝ :=
  -(2 * paramK h x * (1 + paramK h x) ^ 2 * (1 - paramK h x)) /
    ((1 - paramK h x) ^ 3 + x * (1 + paramK h x) ^ 3)

theorem hasDerivAt_paramK (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (paramK h) (paramK' h x) x := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hx
  have hK := paramK_pos hh hx
  have hsum := sum_eq_of_param hh hx
  have hcont := continuousAt_paramK (h := h) hx
  have hinv : ∀ᶠ y in 𝓝 x, chargeOfK h (paramK h y) = y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using chargeOfK_paramK hh hy
  rw [paramK']
  obtain ⟨K, hKe⟩ : ∃ K, K = paramK h x := ⟨_, rfl⟩
  rw [← hKe] at k0 k1 hk hK hsum ⊢
  have hb : 0 < 1 - K := sub_pos.mpr k1
  have hs : 0 < √K := Real.sqrt_pos.mpr hK
  have hd : 0 < (1 - K) ^ 3 + x * (1 + K) ^ 3 := by positivity
  have ha : 1 + K ≠ 0 := by positivity
  have h1 : HasDerivAt (chargeOfK h)
      (-1 * (h / 2 / √K - 1 / (1 + K)) +
        (1 - K) * (-(h / 2 * (1 / (2 * √K))) / √K ^ 2 - -1 / (1 + K) ^ 2)) K := by
    have a1 : HasDerivAt (fun K : ℝ ↦ 1 - K) (-1) K := (hasDerivAt_id K).const_sub 1
    have a2 : HasDerivAt (fun K : ℝ ↦ 1 + K) 1 K := (hasDerivAt_id K).const_add 1
    have a3 := (hasDerivAt_const K (h / 2)).div (Real.hasDerivAt_sqrt hK.ne') hs.ne'
    have a4 := (hasDerivAt_const K (1 : ℝ)).div a2 ha
    refine (a1.mul (a3.sub a4)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.div_apply]
    ring
  have e : -1 * (h / 2 / √K - 1 / (1 + K)) +
      (1 - K) * (-(h / 2 * (1 / (2 * √K))) / √K ^ 2 - -1 / (1 + K) ^ 2) =
      -(((1 - K) ^ 3 + x * (1 + K) ^ 3) / (2 * K * (1 + K) ^ 2 * (1 - K))) := by
    have e1 : -(h / 2 * (1 / (2 * √K))) / √K ^ 2 = -(h / 2 / √K) / (2 * K) := by
      rw [Real.sq_sqrt k0]; field_simp
    rw [e1, ← hsum]
    field_simp
    ring
  rw [e] at h1
  have h2 := HasDerivAt.of_local_left_inverse (f := chargeOfK h) (g := paramK h) (a := x)
    hcont (by rwa [← hKe]) (by
      have : 0 < ((1 - K) ^ 3 + x * (1 + K) ^ 3) / (2 * K * (1 + K) ^ 2 * (1 - K)) := by positivity
      linarith |> fun h : -(((1 - K) ^ 3 + x * (1 + K) ^ 3) /
        (2 * K * (1 + K) ^ 2 * (1 - K))) < 0 ↦ h.ne) hinv
  refine h2.congr_deriv ?_
  rw [inv_neg, inv_div, neg_div]

/-- `ψ'(x)`. -/
noncomputable def slopeF (h x : ℝ) : ℝ :=
  Real.log (h / 2) + 1 + x * Real.log x + Real.log (1 - paramK h x) +
    (1 + x) * Real.log (1 + paramK h x) -
    (1 + x) * Real.log ((1 - paramK h x) + x * (1 + paramK h x)) -
    2 * paramK h x / (1 + paramK h x)

/-- `ψ''(x)`. -/
noncomputable def curvF (h x : ℝ) : ℝ :=
  Real.log x + Real.log (1 + paramK h x) -
    Real.log ((1 - paramK h x) + x * (1 + paramK h x))

theorem hasDerivAt_chargeF (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (chargeF h) (slopeF h x) x := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hx
  have hK := paramK_pos hh hx
  have dK := hasDerivAt_paramK hh hx
  have hb : 0 < 1 - paramK h x := sub_pos.mpr k1
  have ha : 0 < 1 + paramK h x := by positivity
  have hx1 : 0 < 1 + x := by positivity
  have hc : 0 < (1 - paramK h x) + x * (1 + paramK h x) := by positivity
  have hd : 0 < (1 - paramK h x) ^ 3 + x * (1 + paramK h x) ^ 3 := by positivity
  have dx := hasDerivAt_id x
  have da := dK.const_add 1
  have db := dK.const_sub 1
  have dx1 := dx.const_add 1
  have dc := (db.add (dx.mul da)).div dx1 hx1.ne'
  have hc' : ((1 - paramK h x) + x * (1 + paramK h x)) / (1 + x) ≠ 0 := by positivity
  have d1 := (dx.mul_const (Real.log (h / 2))).add
    ((((dx.const_mul (3 / 2)).sub (((dx1.pow 2).mul (dx1.log hx1.ne')).div_const 2))).add
      (((dx.pow 2).mul (dx.log hx.ne')).div_const 2))
  have d2 := (((((dx.const_mul 2).const_add 1).mul (db.log hb.ne')).add
    (((dx.pow 2).add (dx.const_mul 2)).mul (da.log ha.ne'))).sub
      ((dx1.pow 2).mul (dc.log hc'))).div_const 2
  have d3 := ((d2.add (dK.div (da.pow 2) (pow_ne_zero 2 ha.ne'))).add
    (((dx.const_mul 2).mul dK).div db hb.ne')).sub ((dx.mul dK).div da ha.ne')
  refine ((d1.add d3).congr_deriv ?_)
  have hl : Real.log (((1 - paramK h x) + x * (1 + paramK h x)) / (1 + x)) =
      Real.log ((1 - paramK h x) + x * (1 + paramK h x)) - Real.log (1 + x) :=
    Real.log_div hc.ne' hx1.ne'
  simp only [slopeF, paramK', id, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, hl]
  clear d1 d2 d3 dc da db dK dx dx1 hk hl
  generalize Real.log (h / 2) = l₁
  generalize Real.log (1 - paramK h x) = l₂
  generalize Real.log (1 + paramK h x) = l₃
  generalize Real.log ((1 - paramK h x) + x * (1 + paramK h x)) = l₄
  generalize Real.log (1 + x) = l₅
  generalize Real.log x = l₆
  generalize paramK h x = K at *
  field_simp
  ring

theorem hasDerivAt_slopeF (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (slopeF h) (curvF h x) x := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hx
  have hK := paramK_pos hh hx
  have dK := hasDerivAt_paramK hh hx
  have hb : 0 < 1 - paramK h x := sub_pos.mpr k1
  have ha : 0 < 1 + paramK h x := by positivity
  have hc : 0 < (1 - paramK h x) + x * (1 + paramK h x) := by positivity
  have hd : 0 < (1 - paramK h x) ^ 3 + x * (1 + paramK h x) ^ 3 := by positivity
  have dx := hasDerivAt_id x
  have da := dK.const_add 1
  have db := dK.const_sub 1
  have dx1 := dx.const_add 1
  have dc := db.add (dx.mul da)
  have d1 := ((((dx.mul (dx.log hx.ne')).const_add (Real.log (h / 2) + 1)).add
    (db.log hb.ne')).add (dx1.mul (da.log ha.ne'))).sub (dx1.mul (dc.log hc.ne'))
  have d2 := d1.sub ((dK.const_mul 2).div da ha.ne')
  refine d2.congr_deriv ?_
  simp only [curvF, paramK', id, Pi.add_apply, Pi.mul_apply]
  clear d1 d2 dc da db dK dx dx1 hk
  generalize Real.log (1 + paramK h x) = l₃
  generalize Real.log ((1 - paramK h x) + x * (1 + paramK h x)) = l₄
  generalize Real.log x = l₆
  generalize paramK h x = K at *
  field_simp
  ring

theorem curvF_neg (hx : 0 < x) : curvF h x < 0 := by
  obtain ⟨k0, k1, -⟩ := paramK_spec h hx
  have hb : 0 < 1 - paramK h x := sub_pos.mpr k1
  have ha : 0 < 1 + paramK h x := by positivity
  rw [curvF, ← Real.log_mul hx.ne' ha.ne', sub_neg]
  exact Real.log_lt_log (by positivity) (by linarith)

/-- `ψ'` is strictly decreasing: `ψ` is strictly concave. -/
theorem slopeF_strictAnti (hh : 0 < h) : StrictAntiOn (slopeF h) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx ↦
    (hasDerivAt_slopeF hh hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_slopeF hh hx).deriv]
  exact curvF_neg hx

/-- The tangent-line bound for the concave function `ψ`. -/
theorem chargeF_le_tangent (hh : 0 < h) {y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    chargeF h y ≤ chargeF h x + slopeF h x * (y - x) := by
  have hcont (a b : ℝ) (ha : 0 < a) : ContinuousOn (chargeF h) (Icc a b) := fun z hz ↦
    (hasDerivAt_chargeF hh (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  rcases lt_trichotomy x y with hlt | rfl | hlt
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (chargeF h) (slopeF h) hlt (hcont x y hx)
      fun z hz ↦ hasDerivAt_chargeF hh (hx.trans hz.1)
    have h1 := (slopeF_strictAnti hh hx (hx.trans hc.1) hc.1).le
    rw [e, div_le_iff₀ (sub_pos.mpr hlt)] at h1
    linarith
  · simp
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (chargeF h) (slopeF h) hlt (hcont y x hy)
      fun z hz ↦ hasDerivAt_chargeF hh (hy.trans hz.1)
    have h1 := (slopeF_strictAnti hh (hy.trans hc.1) hx hc.2).le
    rw [e, le_div_iff₀ (sub_pos.mpr hlt)] at h1
    linarith

end LGT.OneLink
