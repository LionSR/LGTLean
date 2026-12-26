/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.MeanFieldSolve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# No further transition above the critical surface of the `SU(N)` Polyakov-loop model

arXiv:2111.00474 obtains the free energy of the `SU(N)` Polyakov-loop model at large `N` as the
value of the effective action `Seff_2` at a translation invariant saddle point. For the action
`S_g(ρ) = b ρ²` and above the critical surface `critical_line` the source knows it near the
surface and for large couplings, and says of the region in between: "Though we could not prove it
analytically we think the transition from the regime described by Eq. (`Fren_sun_small_h`) to the
regime described by (`Fren_sun_large_beta`) is smooth and is not accompanied by any phase
transition."

**The free energy.** The saddle points have imaginary `ω` and `s`. With `ω = -i η`, `A = i s + t`,
`B = i s - t` the effective action is the real function `LGT.OneLink.mfAction` `b ρ² + α ρ cosh η
+ (μ - η) u - ρ (A + B) + u log A + f(u) + Φ(u, A B)`, where `Φ(u, h² / 4)` is the large-`N` limit
of `N⁻² log H_N(h, u N)`, proved in `LGT.OneLink.tendsto_log_realH`. This replaces the power
series `P(u, r)` of the source, whose sum it is for `0 < u < 1` and small `h`
(`LGT.OneLink.tendsto_log_seriesH_rpow`). A saddle point is a critical point with `ρ, u, A, B > 0`
(`LGT.OneLink.IsSaddle`), and the free energy is the value there (`LGT.OneLink.saddleEnergy`).
That this value is the limit of `N⁻² log Z` per site is the source's large-`N` argument and is not
proved here for `b > 0`; at `b = 0` it is the limit for the Haar integral over `SU(N)`
(`LGT.OneLink.saddleEnergy_zero`, `LGT.OneLink.tendsto_log_integral_SU`).

**Results**, for `0 ≤ b < 1` and `α > 0`:

* a saddle point with `u > 0` exists exactly for `μ > μ_c(α / (1 - b))`, the critical surface
  (`LGT.OneLink.exists_isSaddle_iff`), and is unique (`LGT.OneLink.IsSaddle.unique`);
* above the critical surface the free energy is real analytic jointly in `(b, α, μ)` for
  `0 < b < 1` (`LGT.OneLink.analyticAt_saddleEnergy`) and in `(α, μ)` at fixed `0 ≤ b < 1`
  (`LGT.OneLink.analyticAt_saddleEnergy_fixed`): there is no further phase transition of any order.
-/

open Filter Set

open scoped Topology

namespace LGT.OneLink

variable {b α μ ρ η u A B K : ℝ}

/-- The effective action `Seff_2` of arXiv:2111.00474 for `S_g(ρ) = b ρ²` at `ω = -i η`,
`i s + t = A`, `i s - t = B`. -/
noncomputable def mfAction (b α μ ρ η u A B : ℝ) : ℝ :=
  b * ρ ^ 2 + α * ρ * Real.cosh η + (μ - η) * u - ρ * (A + B) + u * Real.log A +
    weightF u + limitF u (paramK (2 * √(A * B)) u)

/-- A saddle point with positive density: all five partial derivatives vanish. -/
structure IsSaddle (b α μ ρ η u A B : ℝ) : Prop where
  ρ_pos : 0 < ρ
  u_pos : 0 < u
  A_pos : 0 < A
  B_pos : 0 < B
  dρ : HasDerivAt (fun x ↦ mfAction b α μ x η u A B) 0 ρ
  dη : HasDerivAt (fun x ↦ mfAction b α μ ρ x u A B) 0 η
  du : HasDerivAt (fun x ↦ mfAction b α μ ρ η x A B) 0 u
  dA : HasDerivAt (fun x ↦ mfAction b α μ ρ η u x B) 0 A
  dB : HasDerivAt (fun x ↦ mfAction b α μ ρ η u A x) 0 B

/-! ### The partial derivatives -/

theorem couplingK'_pos (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) : 0 < couplingK' u K := by
  have h2 := sub_pos.mpr h1
  have e : couplingK' u K = (1 / (1 + K) + u / (1 - K)) *
      ((1 - K) / (1 + K) ^ 2 + u * (1 + K) / (1 - K) ^ 2) := by
    unfold couplingK'; field_simp; ring
  rw [e]; positivity

/-- `∂Φ/∂T = γ` at `T = h² / 4`. -/
theorem hasDerivAt_limitF_param (hu : 0 < u) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun T ↦ limitF u (paramK (2 * √T) u)) (limitL u (paramK (2 * √T) u)) T := by
  have hs {T : ℝ} (hT : 0 < T) : 0 < paramK (2 * √T) u ∧ paramK (2 * √T) u < 1 ∧
      couplingK u (paramK (2 * √T) u) = T := by
    obtain ⟨-, k1, hk⟩ := paramK_spec (2 * √T) hu
    refine ⟨paramK_pos (by positivity) hu, k1, hk.trans ?_⟩
    rw [mul_pow, Real.sq_sqrt hT.le]; ring
  obtain ⟨k0, k1, hk⟩ := hs hT
  have hmono : StrictMonoOn (couplingK u) (Ioo 0 1) := fun x hx y hy hxy ↦
    couplingK_lt hu hx.1.le hxy hy.2
  have hc : ContinuousAt (fun T ↦ paramK (2 * √T) u) T := by
    refine continuousAt_of_strictMonoOn (G := fun _ ↦ couplingK u) (c := id) isOpen_Ioo ⟨k0, k1⟩ ?_
      (Eventually.of_forall fun _ ↦ hmono) continuousAt_id (fun _ _ ↦ continuousAt_const) ?_
    · filter_upwards [Ioi_mem_nhds hT] with x hx using ⟨(hs hx).1, (hs hx).2.1⟩
    · filter_upwards [Ioi_mem_nhds hT] with x hx using (hs hx).2.2
  have h1 : HasDerivAt (fun T ↦ paramK (2 * √T) u) (couplingK' u (paramK (2 * √T) u))⁻¹ T := by
    refine HasDerivAt.of_local_left_inverse (f := couplingK u) hc (hasDerivAt_couplingK k0.le k1)
      (couplingK'_pos hu k0.le k1).ne' ?_
    filter_upwards [Ioi_mem_nhds hT] with x hx using (hs hx).2.2
  have h2 := HasDerivAt.comp T (hasDerivAt_limitF hu k0.le k1) h1
  refine h2.congr_deriv ?_
  rw [mul_assoc, mul_inv_cancel₀ (couplingK'_pos hu k0.le k1).ne', mul_one]

theorem hasDerivAt_action_ρ :
    HasDerivAt (fun x ↦ mfAction b α μ x η u A B) (2 * b * ρ + α * Real.cosh η - (A + B)) ρ := by
  have h := hasDerivAt_id ρ
  have := ((((((h.pow 2).const_mul b).add ((h.const_mul α).mul_const (Real.cosh η))).add_const
    ((μ - η) * u)).sub (h.mul_const (A + B))).add_const (u * Real.log A)).add_const
      (weightF u) |>.add_const (limitF u (paramK (2 * √(A * B)) u))
  refine this.congr_deriv ?_
  simp only [id]; push_cast; ring

theorem hasDerivAt_action_η :
    HasDerivAt (fun x ↦ mfAction b α μ ρ x u A B) (α * ρ * Real.sinh η - u) η := by
  have := (((((((Real.hasDerivAt_cosh η).const_mul (α * ρ)).const_add (b * ρ ^ 2)).add
    (((hasDerivAt_id η).const_sub μ).mul_const u)).sub_const (ρ * (A + B))).add_const
      (u * Real.log A)).add_const (weightF u)).add_const (limitF u (paramK (2 * √(A * B)) u))
  refine this.congr_deriv ?_
  ring

theorem hasDerivAt_action_u (hu : 0 < u) (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (fun x ↦ mfAction b α μ ρ η x A B)
      (μ - η + Real.log A + slopeF (2 * √(A * B)) u - Real.log (√(A * B))) u := by
  have hh : 0 < 2 * √(A * B) := by positivity
  have h1 := hasDerivAt_chargeF hh hu
  have h2 := (((h1.sub ((hasDerivAt_id u).mul_const (Real.log (√(A * B))))).add
    ((hasDerivAt_id u).const_mul (μ - η))).add ((hasDerivAt_id u).mul_const (Real.log A))).add_const
      (b * ρ ^ 2 + α * ρ * Real.cosh η - ρ * (A + B))
  refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  have e : 2 * √(A * B) / 2 = √(A * B) := by ring
  simp only [mfAction, chargeF, id, e, Pi.add_apply, Pi.sub_apply]
  ring

theorem hasDerivAt_action_A (hu : 0 < u) (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (fun x ↦ mfAction b α μ ρ η u x B)
      (-ρ + u / A + B * limitL u (paramK (2 * √(A * B)) u)) A := by
  have h1 := HasDerivAt.comp (h := fun x ↦ x * B) A (hasDerivAt_limitF_param hu (mul_pos hA hB))
    ((hasDerivAt_id A).mul_const B)
  have h2 := ((((((hasDerivAt_id A).add_const B).const_mul ρ).const_sub
    (b * ρ ^ 2 + α * ρ * Real.cosh η + (μ - η) * u)).add
      ((Real.hasDerivAt_log hA.ne').const_mul u)).add_const (weightF u)).add h1
  refine h2.congr_deriv ?_
  rw [div_eq_mul_inv]; ring

theorem hasDerivAt_action_B (hu : 0 < u) (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (fun x ↦ mfAction b α μ ρ η u A x)
      (-ρ + A * limitL u (paramK (2 * √(A * B)) u)) B := by
  have h1 := HasDerivAt.comp (h := fun x ↦ A * x) B (hasDerivAt_limitF_param hu (mul_pos hA hB))
    ((hasDerivAt_id B).const_mul A)
  have h2 := (((((hasDerivAt_id B).const_add A).const_mul ρ).const_sub
    (b * ρ ^ 2 + α * ρ * Real.cosh η + (μ - η) * u)).add_const (u * Real.log A)).add_const
      (weightF u) |>.add h1
  refine h2.congr_deriv ?_
  ring

/-! ### The saddle point in the parameter `K` -/

theorem limitR_eq (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) :
    limitR u K = limitL u K * couplingK u K := by
  have h2 := sub_pos.mpr h1
  have h3 : 0 < 1 / (1 + K) + u / (1 - K) := by positivity
  unfold limitR limitL couplingK
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  field_simp

theorem mfX_div (hu : 0 < u) (h0 : 0 ≤ K) (h1 : K < 1) :
    mfX b u K / mfR u K ^ 2 = 1 - b * limitL u K := by
  have h2 := sub_pos.mpr h1
  have h5 := mfR_pos hu h0 h1
  have e : 1 / (1 + K) + u / (1 - K) = mfR u K / ((1 + K) * (1 - K)) := by
    unfold mfR; field_simp
  rw [limitL, e, mfX]
  field_simp

/-- `ρ` in the parameter `K`. -/
noncomputable def sadρ (u K : ℝ) : ℝ := √(limitR u K * (limitR u K + u) / couplingK u K)

/-- `A` in the parameter `K`. -/
noncomputable def sadA (u K : ℝ) : ℝ := (limitR u K + u) / sadρ u K

/-- `B` in the parameter `K`. -/
noncomputable def sadB (u K : ℝ) : ℝ := limitR u K / sadρ u K

/-- `η` in the parameter `K`. -/
noncomputable def sadη (b α u K : ℝ) : ℝ := Real.log (2 * (sadA u K - b * sadρ u K) / α)

theorem limitR_pos (hu : 0 < u) (h0 : 0 < K) (h1 : K < 1) : 0 < limitR u K := by
  have h2 := sub_pos.mpr h1
  unfold limitR; positivity

theorem couplingK_pos (hu : 0 < u) (h0 : 0 < K) (h1 : K < 1) : 0 < couplingK u K := by
  have h2 := sub_pos.mpr h1
  unfold couplingK; positivity

theorem sadρ_pos (hu : 0 < u) (h0 : 0 < K) (h1 : K < 1) : 0 < sadρ u K := by
  have := limitR_pos hu h0 h1
  have := couplingK_pos hu h0 h1
  unfold sadρ; positivity

theorem sadA_mul_sadB (hu : 0 < u) (h0 : 0 < K) (h1 : K < 1) :
    sadA u K * sadB u K = couplingK u K := by
  have h2 := limitR_pos hu h0 h1
  have h3 := couplingK_pos hu h0 h1
  have h4 : sadρ u K ^ 2 = limitR u K * (limitR u K + u) / couplingK u K :=
    Real.sq_sqrt (by positivity)
  rw [sadA, sadB, div_mul_div_comm, ← sq, h4]
  field_simp

/-- The factors of `L`. -/
theorem sad_factors (hu : 0 < u) (h0 : 0 < K) (h1 : K < 1) :
    (sadA u K - b * sadρ u K = sadA u K * (mfX b u K / mfR u K ^ 2)) ∧
    (sadB u K - b * sadρ u K = sadB u K * (mfY b u K / (K * mfR u K ^ 2))) := by
  have h2 := limitR_pos hu h0 h1
  have h3 := couplingK_pos hu h0 h1
  have h4 := sadρ_pos hu h0 h1
  have h5 := mfR_pos hu h0.le h1
  have h6 : sadρ u K ^ 2 * couplingK u K = limitR u K * (limitR u K + u) := by
    rw [sadρ, Real.sq_sqrt (by positivity)]; field_simp
  have h7 := limitR_eq hu h0.le h1
  have hA : sadA u K * sadρ u K = limitR u K + u := div_mul_cancel₀ _ h4.ne'
  have hB : sadB u K * sadρ u K = limitR u K := div_mul_cancel₀ _ h4.ne'
  have hAB := sadA_mul_sadB hu h0 h1
  have hA0 : 0 < sadA u K := by unfold sadA; positivity
  have hB0 : 0 < sadB u K := by unfold sadB; positivity
  constructor
  · rw [mfX_div hu h0.le h1]
    -- `ρ = A γ`
    have : sadρ u K = sadA u K * limitL u K := by
      apply mul_left_cancel₀ hB0.ne'
      rw [hB, ← mul_assoc, mul_comm (sadB u K), hAB, h7]; ring
    linear_combination (-b) * this
  · have h8 : mfY b u K / (K * mfR u K ^ 2) = 1 - b * limitL u K - b * u / couplingK u K := by
      have h9 : 0 < 1 - K ^ 2 := by nlinarith
      rw [← mfX_div hu h0.le h1, couplingK_eq h0.le h1, mfY]
      field_simp
    have : sadρ u K = sadB u K * (limitL u K + u / couplingK u K) := by
      apply mul_left_cancel₀ hA0.ne'
      rw [hA, ← mul_assoc, hAB, h7]; field_simp
    rw [h8]
    linear_combination (-b) * this

/-- **The saddle-point equations** in the parameter `K`. -/
theorem isSaddle_iff (hb : b < 1) (hα : 0 < α) :
    IsSaddle b α μ ρ η u A B ↔ ∃ K, 0 < u ∧ 0 < K ∧ K < 1 ∧ 0 < mfY b u K ∧
      mfL b u K = α ^ 2 / 4 ∧ mfM b u K = μ ∧
      ρ = sadρ u K ∧ η = sadη b α u K ∧ A = sadA u K ∧ B = sadB u K := by
  constructor
  · intro S
    have hu := S.u_pos
    have hρ := S.ρ_pos
    have hA := S.A_pos
    have hB := S.B_pos
    have hAB : 0 < A * B := by positivity
    have e1 := S.dρ.unique hasDerivAt_action_ρ
    have e2 := S.dη.unique hasDerivAt_action_η
    have e3 := S.du.unique (hasDerivAt_action_u hu hA hB)
    have e4 := S.dA.unique (hasDerivAt_action_A hu hA hB)
    have e5 := S.dB.unique (hasDerivAt_action_B hu hA hB)
    have hh : 0 < 2 * √(A * B) := by positivity
    obtain ⟨-, k1, hk⟩ := paramK_spec (2 * √(A * B)) hu
    have k0 := paramK_pos hh hu
    have hT : couplingK u (paramK (2 * √(A * B)) u) = A * B := by
      rw [hk, mul_pow, Real.sq_sqrt hAB.le]; ring
    rw [slopeF_eq_nuK hh hu] at e3
    set K := paramK (2 * √(A * B)) u
    have hR := limitR_eq hu k0.le k1
    rw [hT] at hR
    have hR0 := limitR_pos hu k0 k1
    have r1 : ρ * A = limitR u K + u := by
      rw [hR]; field_simp at e4; linarith
    have r2 : ρ * B = limitR u K := by rw [hR]; linear_combination B * e5
    have r3 : ρ = sadρ u K := by
      have : limitR u K * (limitR u K + u) / (A * B) = ρ ^ 2 := by
        rw [← r1, ← r2]; field_simp
      rw [sadρ, hT, this, Real.sqrt_sq hρ.le]
    have r4 : A = sadA u K := by rw [sadA, ← r3, ← r1]; field_simp
    have r5 : B = sadB u K := by rw [sadB, ← r3, ← r2]; field_simp
    obtain ⟨f1, f2⟩ := sad_factors (b := b) hu k0 k1
    rw [← r3, ← r4] at f1
    rw [← r3, ← r5] at f2
    -- `α e^{± η}`
    have r6 : α * Real.sinh η = A - B := by
      have : ρ * (α * Real.sinh η) = ρ * (A - B) := by linear_combination -e2 - r1 + r2
      exact mul_left_cancel₀ hρ.ne' this
    have r7 : α * Real.exp η = 2 * (A - b * ρ) := by
      rw [← Real.cosh_add_sinh]; linear_combination -e1 + r6
    have r8 : α * Real.exp (-η) = 2 * (B - b * ρ) := by
      rw [← Real.cosh_sub_sinh]; linear_combination -e1 - r6
    have hX := mfX_pos hb hu k0.le k1
    have hR1 := mfR_pos hu k0.le k1
    have hY : 0 < mfY b u K := by
      have h1 : 0 < B * (mfY b u K / (K * mfR u K ^ 2)) := by
        rw [← f2]; linarith [show 0 < α * Real.exp (-η) by positivity]
      have h2 := (mul_pos_iff_of_pos_left hB).mp h1
      exact (div_pos_iff_of_pos_right (by positivity)).mp h2
    refine ⟨K, hu, k0, k1, hY, ?_, ?_, r3, ?_, r4, r5⟩
    · have h1 : α ^ 2 / 4 = (A - b * ρ) * (B - b * ρ) := by
        have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
        linear_combination (-(α ^ 2) / 4) * h2 + (α * Real.exp (-η) / 4) * r7 +
          ((A - b * ρ) / 2) * r8
      have h6 : 0 < 1 - K ^ 2 := by nlinarith
      rw [h1, f1, f2]
      have h2 : A * (mfX b u K / mfR u K ^ 2) * (B * (mfY b u K / (K * mfR u K ^ 2))) =
          couplingK u K * (mfX b u K / mfR u K ^ 2 * (mfY b u K / (K * mfR u K ^ 2))) := by
        rw [hT]; ring
      rw [h2, couplingK_eq k0.le k1, mfL]
      field_simp
    · -- the chemical potential
      have h1 : 2 * η = Real.log (A - b * ρ) - Real.log (B - b * ρ) := by
        have g1 : 0 < A - b * ρ := by linarith [show 0 < α * Real.exp η by positivity]
        have g2 : 0 < B - b * ρ := by linarith [show 0 < α * Real.exp (-η) by positivity]
        have h3 := congrArg Real.log r7
        have h4 := congrArg Real.log r8
        rw [Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul two_ne_zero g1.ne'] at h3
        rw [Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul two_ne_zero g2.ne'] at h4
        linarith
      rw [f1, f2, Real.log_mul hA.ne' (by positivity), Real.log_mul hB.ne' (by positivity),
        Real.log_div hX.ne' (by positivity), Real.log_div hY.ne' (by positivity),
        Real.log_mul k0.ne' (by positivity)] at h1
      rw [Real.log_sqrt hAB.le, Real.log_mul hA.ne' hB.ne'] at e3
      rw [mfM_eq]
      linarith
    · rw [sadη, ← r3, ← r4, ← r7, mul_div_cancel_left₀ _ hα.ne', Real.log_exp]
  · rintro ⟨K, hu, k0, k1, hY, hL, hM, rfl, rfl, rfl, rfl⟩
    have hX := mfX_pos hb hu k0.le k1
    have hR1 := mfR_pos hu k0.le k1
    have hR0 := limitR_pos hu k0 k1
    have hρ := sadρ_pos hu k0 k1
    have hA : 0 < sadA u K := by unfold sadA; positivity
    have hB : 0 < sadB u K := by unfold sadB; positivity
    have hT := sadA_mul_sadB hu k0 k1
    have hT0 := couplingK_pos hu k0 k1
    obtain ⟨f1, f2⟩ := sad_factors (b := b) hu k0 k1
    have hh : 0 < 2 * √(sadA u K * sadB u K) := by positivity
    have hK : paramK (2 * √(sadA u K * sadB u K)) u = K := by
      refine paramK_eq hu k0.le k1 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), hT]; ring
    have r1 : sadA u K * sadρ u K = limitR u K + u := div_mul_cancel₀ _ hρ.ne'
    have r2 : sadB u K * sadρ u K = limitR u K := div_mul_cancel₀ _ hρ.ne'
    have hR := limitR_eq hu k0.le k1
    rw [← hT] at hR
    have g1 : 0 < sadA u K - b * sadρ u K := by rw [f1]; positivity
    have g2 : 0 < sadB u K - b * sadρ u K := by rw [f2]; positivity
    have r7 : α * Real.exp (sadη b α u K) = 2 * (sadA u K - b * sadρ u K) := by
      rw [sadη, Real.exp_log (by positivity)]; field_simp
    have h6 : 0 < 1 - K ^ 2 := by nlinarith
    have h1 : α ^ 2 / 4 = (sadA u K - b * sadρ u K) * (sadB u K - b * sadρ u K) := by
      rw [← hL, f1, f2]
      have h2 : sadA u K * (mfX b u K / mfR u K ^ 2) *
          (sadB u K * (mfY b u K / (K * mfR u K ^ 2))) =
          couplingK u K * (mfX b u K / mfR u K ^ 2 * (mfY b u K / (K * mfR u K ^ 2))) := by
        rw [← hT]; ring
      rw [h2, couplingK_eq k0.le k1, mfL]
      field_simp
    have r8 : α * Real.exp (-sadη b α u K) = 2 * (sadB u K - b * sadρ u K) := by
      have h2 : Real.exp (sadη b α u K) * Real.exp (-sadη b α u K) = 1 := by
        rw [← Real.exp_add]; simp
      apply mul_left_cancel₀ g1.ne'
      linear_combination (-(α * Real.exp (-sadη b α u K)) / 2) * r7 + (α ^ 2 / 2) * h2 + 2 * h1
    have c1 : 2 * (α * Real.cosh (sadη b α u K)) =
        2 * (sadA u K - b * sadρ u K) + 2 * (sadB u K - b * sadρ u K) := by
      rw [Real.cosh_eq, ← r7, ← r8]; ring
    have c2 : 2 * (α * Real.sinh (sadη b α u K)) =
        2 * (sadA u K - b * sadρ u K) - 2 * (sadB u K - b * sadρ u K) := by
      rw [Real.sinh_eq, ← r7, ← r8]; ring
    refine ⟨hρ, hu, hA, hB, ?_, ?_, ?_, ?_, ?_⟩
    · exact hasDerivAt_action_ρ.congr_deriv (by linear_combination c1 / 2)
    · exact hasDerivAt_action_η.congr_deriv (by
        linear_combination (sadρ u K / 2) * c2 + r1 - r2)
    · refine (hasDerivAt_action_u hu hA hB).congr_deriv ?_
      have h3 : 2 * sadη b α u K =
          Real.log (sadA u K - b * sadρ u K) - Real.log (sadB u K - b * sadρ u K) := by
        have h3 := congrArg Real.log r7
        have h4 := congrArg Real.log r8
        rw [Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul two_ne_zero g1.ne'] at h3
        rw [Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul two_ne_zero g2.ne'] at h4
        linarith
      rw [f1, f2, Real.log_mul hA.ne' (by positivity), Real.log_mul hB.ne' (by positivity),
        Real.log_div hX.ne' (by positivity), Real.log_div hY.ne' (by positivity),
        Real.log_mul k0.ne' (by positivity)] at h3
      rw [slopeF_eq_nuK hh hu, hK, Real.log_sqrt (by positivity), Real.log_mul hA.ne' hB.ne', ← hM,
        mfM_eq]
      linarith
    · refine (hasDerivAt_action_A hu hA hB).congr_deriv ?_
      rw [hK]
      apply mul_left_cancel₀ hA.ne'
      field_simp
      linear_combination -r1 - hR
    · refine (hasDerivAt_action_B hu hA hB).congr_deriv ?_
      rw [hK]
      apply mul_left_cancel₀ hB.ne'
      linear_combination -r2 - hR

/-- A saddle point is determined by its density `u`, the solution of `μ(u) = μ`. -/
theorem isSaddle_iff_density (hb : b < 1) (hb0 : 0 ≤ b) (hα : 0 < α) :
    IsSaddle b α μ ρ η u A B ↔ 0 < u ∧ mfMuOf b (α ^ 2 / 4) u = μ ∧
      ρ = sadρ u (solK b (α ^ 2 / 4) u) ∧ η = sadη b α u (solK b (α ^ 2 / 4) u) ∧
      A = sadA u (solK b (α ^ 2 / 4) u) ∧ B = sadB u (solK b (α ^ 2 / 4) u) := by
  have hs : 0 < α ^ 2 / 4 := by positivity
  rw [isSaddle_iff hb hα]
  constructor
  · rintro ⟨K, hu, k0, k1, hY, hL, hM, h1, h2, h3, h4⟩
    obtain rfl := solK_eq hb hb0 hu hs k0 k1 hL
    exact ⟨hu, hM, h1, h2, h3, h4⟩
  · rintro ⟨hu, hM, h1, h2, h3, h4⟩
    obtain ⟨k0, k1, hk⟩ := solK_spec hb hb0 hu hs
    exact ⟨_, hu, k0, k1, mfY_solK_pos hb hb0 hu hs, hk, hM, h1, h2, h3, h4⟩

/-- **The critical surface**: a saddle point with positive density exists exactly for
`μ > μ_c(α / (1 - b))`. For `α < 1 - b` this is equation `critical_line` of arXiv:2111.00474 with
`ρ₀ = α / (2 (1 - b))`. -/
theorem exists_isSaddle_iff (hb : b < 1) (hb0 : 0 ≤ b) (hα : 0 < α) :
    (∃ ρ η u A B, IsSaddle b α μ ρ η u A B) ↔ muC (α / (1 - b)) < μ := by
  have hs : 0 < α ^ 2 / 4 := by positivity
  have e : 2 * √(α ^ 2 / 4) = α := by
    rw [show α ^ 2 / 4 = (α / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  have h := exists_density_iff hb hb0 hs μ
  rw [e] at h
  rw [← h]
  constructor
  · rintro ⟨ρ, η, u, A, B, S⟩
    obtain ⟨hu, hM, -⟩ := (isSaddle_iff_density hb hb0 hα).mp S
    exact ⟨u, hu, hM⟩
  · rintro ⟨u, hu, hM⟩
    exact ⟨_, _, u, _, _, (isSaddle_iff_density hb hb0 hα).mpr ⟨hu, hM, rfl, rfl, rfl, rfl⟩⟩

/-- The saddle point is unique. -/
theorem IsSaddle.unique {ρ' η' u' A' B' : ℝ} (hb : b < 1) (hb0 : 0 ≤ b) (hα : 0 < α)
    (S : IsSaddle b α μ ρ η u A B) (S' : IsSaddle b α μ ρ' η' u' A' B') :
    ρ = ρ' ∧ η = η' ∧ u = u' ∧ A = A' ∧ B = B' := by
  obtain ⟨hu, hM, h1, h2, h3, h4⟩ := (isSaddle_iff_density hb hb0 hα).mp S
  obtain ⟨hu', hM', h1', h2', h3', h4'⟩ := (isSaddle_iff_density hb hb0 hα).mp S'
  obtain rfl := (strictMonoOn_mfMu hb hb0 (by positivity)).injOn hu hu' (hM.trans hM'.symm)
  exact ⟨h1.trans h1'.symm, h2.trans h2'.symm, rfl, h3.trans h3'.symm, h4.trans h4'.symm⟩

/-- **The free energy** above the critical surface: the effective action at the saddle point. The
value is zero by convention if there is no saddle point with positive density. -/
noncomputable def saddleEnergy (b α μ : ℝ) : ℝ :=
  open Classical in
  if h : ∃ z : ℝ × ℝ × ℝ × ℝ × ℝ, IsSaddle b α μ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 then
    mfAction b α μ h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2.1 h.choose.2.2.2.2
  else 0

theorem IsSaddle.saddleEnergy_eq (hb : b < 1) (hb0 : 0 ≤ b) (hα : 0 < α)
    (S : IsSaddle b α μ ρ η u A B) : saddleEnergy b α μ = mfAction b α μ ρ η u A B := by
  have h : ∃ z : ℝ × ℝ × ℝ × ℝ × ℝ, IsSaddle b α μ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 :=
    ⟨(ρ, η, u, A, B), S⟩
  rw [saddleEnergy, dite_eq_left h]
  obtain ⟨h1, h2, h3, h4, h5⟩ := IsSaddle.unique hb hb0 hα h.choose_spec S
  rw [h1, h2, h3, h4, h5]

/-! ### Analyticity -/

/-- The density `u > 0` with `μ(u) = μ`. -/
noncomputable def solU (b s μ : ℝ) : ℝ :=
  open Classical in if h : ∃ u, 0 < u ∧ mfMuOf b s u = μ then h.choose else 0

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {fb fs fα fμ : E → ℝ} {p₀ : E}

/-- The density is analytic in the couplings. -/
theorem analyticAt_solU (hb : AnalyticAt ℝ fb p₀) (hs : AnalyticAt ℝ fs p₀)
    (hμ : AnalyticAt ℝ fμ p₀) (hb1 : fb p₀ < 1) (hb0 : ∀ᶠ p in 𝓝 p₀, 0 ≤ fb p)
    (hs0 : 0 < fs p₀) (hc : muC (2 * √(fs p₀) / (1 - fb p₀)) < fμ p₀) :
    (∀ᶠ p in 𝓝 p₀, 0 < solU (fb p) (fs p) (fμ p) ∧
      mfMuOf (fb p) (fs p) (solU (fb p) (fs p) (fμ p)) = fμ p) ∧
    AnalyticAt ℝ (fun p ↦ solU (fb p) (fs p) (fμ p)) p₀ := by
  have e1 := hb.continuousAt.eventually_lt_const hb1
  have e2 := hs.continuousAt.eventually_const_lt hs0
  have hb1' := sub_pos.mpr hb1
  -- the critical surface is continuous
  have e3 : ∀ᶠ p in 𝓝 p₀, muC (2 * √(fs p) / (1 - fb p)) < fμ p := by
    have h1 : ContinuousAt (fun p ↦ 2 * √(fs p) / (1 - fb p)) p₀ :=
      (continuousAt_const.mul hs.continuousAt.sqrt).div
        (continuousAt_const.sub hb.continuousAt) hb1'.ne'
    have h2 : ContinuousAt (fun p ↦ muC (2 * √(fs p) / (1 - fb p))) p₀ :=
      ContinuousAt.comp (g := muC) (continuousAt_muC (by positivity)) h1
    exact h2.eventually_lt hμ.continuousAt hc
  have hspec : ∀ᶠ p in 𝓝 p₀, 0 < solU (fb p) (fs p) (fμ p) ∧
      mfMuOf (fb p) (fs p) (solU (fb p) (fs p) (fμ p)) = fμ p := by
    filter_upwards [hb0, e1, e2, e3] with p a1 a2 a3 a4
    have h := (exists_density_iff a2 a1 a3 (fμ p)).mpr a4
    rw [solU, dite_eq_left h]
    exact h.choose_spec
  refine ⟨hspec, ?_⟩
  obtain ⟨u0, hu0⟩ := hspec.self_of_nhds
  have b0 := hb0.self_of_nhds
  set U := solU (fb p₀) (fs p₀) (fμ p₀) with hU
  have hz (x : ℝ) (hx : 0 < x) : AnalyticAt ℝ
      (fun z : E × ℝ ↦ mfMuOf (fb z.1) (fs z.1) z.2) (p₀, x) := by
    have b1 : AnalyticAt ℝ (fun z : E × ℝ ↦ fb z.1) (p₀, x) :=
      AnalyticAt.comp (g := fb) hb analyticAt_fst
    have b3 : AnalyticAt ℝ (fun z : E × ℝ ↦ fs z.1) (p₀, x) :=
      AnalyticAt.comp (g := fs) hs analyticAt_fst
    have b2 : AnalyticAt ℝ (fun z : E × ℝ ↦ z.2) (p₀, x) := analyticAt_snd
    have b4 : ∀ᶠ z : E × ℝ in 𝓝 (p₀, x), 0 ≤ fb z.1 :=
      (continuousAt_fst (p := (p₀, x))).eventually hb0
    have b5 := analyticAt_solK b1 b3 b2 hb1 b4 hs0 hx
    obtain ⟨k0, k1, -⟩ := solK_spec hb1 b0 hx hs0
    exact analyticAt_mfM b1 b2 b5 hx k0.le k1 (mfX_pos hb1 hx k0.le k1)
      (mfY_solK_pos hb1 b0 hx hs0)
  have hcont : ContinuousAt (fun p ↦ solU (fb p) (fs p) (fμ p)) p₀ := by
    refine continuousAt_of_strictMonoOn (I := Ioi 0) (G := fun p ↦ mfMuOf (fb p) (fs p)) (c := fμ)
      isOpen_Ioi u0 (hspec.mono fun p h ↦ h.1) ?_ hμ.continuousAt (fun x hx ↦ ?_)
      (hspec.mono fun p h ↦ h.2)
    · filter_upwards [hb0, e1, e2] with p a1 a2 a3 using strictMonoOn_mfMu a2 a1 a3
    · have h1 : ContinuousAt (fun p : E ↦ (p, x)) p₀ := by fun_prop
      exact ContinuousAt.comp (g := fun z : E × ℝ ↦ mfMuOf (fb z.1) (fs z.1) z.2)
        (f := fun p : E ↦ (p, x)) (hz x hx).continuousAt h1
  obtain ⟨k0, k1, -⟩ := solK_spec hb1 b0 u0 hs0
  refine analyticAt_of_implicit (G := fun z : E × ℝ ↦ mfMuOf (fb z.1) (fs z.1) z.2 - fμ z.1)
    (f := fun p ↦ solU (fb p) (fs p) (fμ p))
    ((hz U u0).sub (AnalyticAt.comp (g := fμ) hμ analyticAt_fst))
    (mfSlope_pos hb1 (by linarith) u0 k0.le k1 (mfY_solK_pos hb1 b0 u0 hs0)).ne'
    ((hasDerivAt_mfMuOf hb1 b0 u0 hs0).sub_const (fμ p₀)) hcont
    (hspec.mono fun p h ↦ sub_eq_zero.mpr h.2)

/-- **No further transition.** Above the critical surface the free energy is real analytic in the
couplings: if `b`, `α`, `μ` are analytic functions of a parameter `p`, `0 ≤ b < 1`, `α > 0` and
`μ > μ_c(α / (1 - b))` at `p₀`, then `p ↦ F(b, α, μ)` is analytic at `p₀`. -/
theorem analyticAt_saddleEnergy_comp (hb : AnalyticAt ℝ fb p₀) (hα : AnalyticAt ℝ fα p₀)
    (hμ : AnalyticAt ℝ fμ p₀) (hb1 : fb p₀ < 1) (hb0 : ∀ᶠ p in 𝓝 p₀, 0 ≤ fb p)
    (hα0 : 0 < fα p₀) (hc : muC (fα p₀ / (1 - fb p₀)) < fμ p₀) :
    AnalyticAt ℝ (fun p ↦ saddleEnergy (fb p) (fα p) (fμ p)) p₀ := by
  have hs : AnalyticAt ℝ (fun p ↦ fα p ^ 2 / 4) p₀ := (hα.pow 2).div_const
  have hs0 : 0 < fα p₀ ^ 2 / 4 := by positivity
  have e : 2 * √(fα p₀ ^ 2 / 4) = fα p₀ := by
    rw [show fα p₀ ^ 2 / 4 = (fα p₀ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  obtain ⟨hspec, hU⟩ := analyticAt_solU hb hs hμ hb1 hb0 hs0 (by rwa [e])
  have b0 := hb0.self_of_nhds
  set U : E → ℝ := fun p ↦ solU (fb p) (fα p ^ 2 / 4) (fμ p) with hUdef
  have hU0 : 0 < U p₀ := hspec.self_of_nhds.1
  set K : E → ℝ := fun p ↦ solK (fb p) (fα p ^ 2 / 4) (U p) with hKdef
  have hK : AnalyticAt ℝ K p₀ := analyticAt_solK hb hs hU hb1 hb0 hs0 hU0
  obtain ⟨k0, k1, -⟩ := solK_spec hb1 b0 hU0 hs0
  change 0 < K p₀ at k0
  change K p₀ < 1 at k1
  have hY : 0 < mfY (fb p₀) (U p₀) (K p₀) := mfY_solK_pos hb1 b0 hU0 hs0
  have hX := mfX_pos hb1 hU0 k0.le k1
  -- the free energy near `p₀`
  have heq : ∀ᶠ p in 𝓝 p₀, fb p * sadρ (U p) (K p) ^ 2 +
      fα p * sadρ (U p) (K p) * Real.cosh (sadη (fb p) (fα p) (U p) (K p)) +
      (fμ p - sadη (fb p) (fα p) (U p) (K p)) * U p -
      sadρ (U p) (K p) * (sadA (U p) (K p) + sadB (U p) (K p)) +
      U p * Real.log (sadA (U p) (K p)) + weightF (U p) + limitF (U p) (K p) =
        saddleEnergy (fb p) (fα p) (fμ p) := by
    filter_upwards [hspec, hb0, hb.continuousAt.eventually_lt_const hb1,
      hα.continuousAt.eventually_const_lt hα0] with p ⟨a1, a2⟩ a3 a4 a5
    have S := (isSaddle_iff_density (ρ := _) (η := _) (A := _) (B := _) a4 a3 a5).mpr
      ⟨a1, a2, rfl, rfl, rfl, rfl⟩
    rw [S.saddleEnergy_eq a4 a3 a5, mfAction]
    obtain ⟨j0, j1, -⟩ := solK_spec a4 a3 a1 (show 0 < fα p ^ 2 / 4 by positivity)
    have hT := sadA_mul_sadB a1 j0 j1
    have hT0 := couplingK_pos a1 j0 j1
    have : paramK (2 * √(sadA (U p) (K p) * sadB (U p) (K p))) (U p) = K p := by
      refine paramK_eq a1 j0.le j1 ?_
      rw [mul_pow, Real.sq_sqrt (by rw [hT]; exact hT0.le), hT]; ring
    rw [this]
  refine AnalyticAt.congr ?_ heq
  -- all pieces are analytic
  have lg {f : E → ℝ} (hf : AnalyticAt ℝ f p₀) (h : 0 < f p₀) :
      AnalyticAt ℝ (fun p ↦ Real.log (f p)) p₀ := (analyticAt_log h).comp hf
  have h2 := sub_pos.mpr k1
  have a1 : AnalyticAt ℝ (fun p ↦ 1 + K p) p₀ := analyticAt_const.add hK
  have a2 : AnalyticAt ℝ (fun p ↦ 1 - K p) p₀ := analyticAt_const.sub hK
  have a3 : AnalyticAt ℝ (fun p ↦ 1 + U p) p₀ := analyticAt_const.add hU
  have p1 : 0 < 1 + K p₀ := by positivity
  have p3 : 0 < 1 + U p₀ := by positivity
  have hR : AnalyticAt ℝ (fun p ↦ limitR (U p) (K p)) p₀ :=
    (hK.div (a1.pow 2) (pow_pos p1 2).ne').add ((hU.mul hK).div a2 h2.ne')
  have hR0 := limitR_pos hU0 k0 k1
  have hT : AnalyticAt ℝ (fun p ↦ couplingK (U p) (K p)) p₀ :=
    hK.mul (((analyticAt_const.div a1 p1.ne').add (hU.div a2 h2.ne')).pow 2)
  have hT0 := couplingK_pos hU0 k0 k1
  have hρ0 := sadρ_pos hU0 k0 k1
  have hρ : AnalyticAt ℝ (fun p ↦ sadρ (U p) (K p)) p₀ := by
    have h3 : AnalyticAt ℝ (fun p ↦ limitR (U p) (K p) * (limitR (U p) (K p) + U p) /
        couplingK (U p) (K p)) p₀ := (hR.mul (hR.add hU)).div hT hT0.ne'
    exact (h3.contDiffAt.sqrt (by positivity)).analyticAt
  have hA : AnalyticAt ℝ (fun p ↦ sadA (U p) (K p)) p₀ := (hR.add hU).div hρ hρ0.ne'
  have hB : AnalyticAt ℝ (fun p ↦ sadB (U p) (K p)) p₀ := hR.div hρ hρ0.ne'
  have hA0 : 0 < sadA (U p₀) (K p₀) := by unfold sadA; positivity
  have hη : AnalyticAt ℝ (fun p ↦ sadη (fb p) (fα p) (U p) (K p)) p₀ := by
    refine lg ((analyticAt_const.mul (hA.sub (hb.mul hρ))).div hα hα0.ne') ?_
    have hR1 := mfR_pos hU0 k0.le k1
    change 0 < 2 * (sadA (U p₀) (K p₀) - fb p₀ * sadρ (U p₀) (K p₀)) / fα p₀
    rw [(sad_factors hU0 k0 k1).1]
    positivity
  have hch : AnalyticAt ℝ (fun p ↦ Real.cosh (sadη (fb p) (fα p) (U p) (K p))) p₀ :=
    (Real.contDiff_cosh.contDiffAt.analyticAt).comp hη
  have hw : AnalyticAt ℝ (fun p ↦ weightF (U p)) p₀ :=
    ((analyticAt_const.mul hU).sub (((a3.pow 2).mul (lg a3 p3)).div_const)).add
      (((hU.pow 2).mul (lg hU hU0)).div_const)
  have hF : AnalyticAt ℝ (fun p ↦ limitF (U p) (K p)) p₀ := by
    have h4 : AnalyticAt ℝ (fun p ↦ ((1 - K p) + U p * (1 + K p)) / (1 + U p)) p₀ :=
      (a2.add (hU.mul a1)).div a3 p3.ne'
    have h5 : 0 < ((1 - K p₀) + U p₀ * (1 + K p₀)) / (1 + U p₀) := by positivity
    exact (((((((analyticAt_const.add (analyticAt_const.mul hU)).mul (lg a2 h2)).add
      (((hU.pow 2).add (analyticAt_const.mul hU)).mul (lg a1 p1))).sub
        ((a3.pow 2).mul (lg h4 h5))).div_const).add (hK.div (a1.pow 2) (pow_pos p1 2).ne')).add
          (((analyticAt_const.mul hU).mul hK).div a2 h2.ne')).sub ((hU.mul hK).div a1 p1.ne')
  exact (((((hb.mul (hρ.pow 2)).add ((hα.mul hρ).mul hch)).add ((hμ.sub hη).mul hU)).sub
    (hρ.mul (hA.add hB))).add (hU.mul (lg hA hA0))).add hw |>.add hF

end Analytic

/-- The free energy is jointly analytic in `(b, α, μ)` above the critical surface, `0 < b < 1`. -/
theorem analyticAt_saddleEnergy (hb0 : 0 < b) (hb : b < 1) (hα : 0 < α)
    (hμ : muC (α / (1 - b)) < μ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ saddleEnergy z.1 z.2.1 z.2.2) (b, α, μ) :=
  analyticAt_saddleEnergy_comp (fb := fun z : ℝ × ℝ × ℝ ↦ z.1) (fα := fun z ↦ z.2.1)
    (fμ := fun z ↦ z.2.2) analyticAt_fst
    (AnalyticAt.comp (g := Prod.fst) analyticAt_fst analyticAt_snd)
    (AnalyticAt.comp (g := Prod.snd) analyticAt_snd analyticAt_snd) hb
    (((continuousAt_fst (p := (b, α, μ))).eventually_const_lt hb0).mono fun _ h ↦ le_of_lt h) hα hμ

/-- At fixed `0 ≤ b < 1` the free energy is jointly analytic in `(α, μ)` above the critical line;
the case `b = 0` is the one-link integral. -/
theorem analyticAt_saddleEnergy_fixed (hb0 : 0 ≤ b) (hb : b < 1) (hα : 0 < α)
    (hμ : muC (α / (1 - b)) < μ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ ↦ saddleEnergy b z.1 z.2) (α, μ) :=
  analyticAt_saddleEnergy_comp (fb := fun _ : ℝ × ℝ ↦ b) (fα := fun z ↦ z.1)
    (fμ := fun z ↦ z.2) analyticAt_const analyticAt_fst analyticAt_snd hb
    (Eventually.of_forall fun _ ↦ hb0) hα hμ

/-- At `b = 0` the free energy is that of the one-link integral over `SU(N)` with `h = α`. -/
theorem saddleEnergy_zero (hα : 0 < α) (hμ : muC α < μ) :
    saddleEnergy 0 α μ = freeEnergy α μ := by
  obtain ⟨ρ, η, u, A, B, S⟩ := (exists_isSaddle_iff (b := 0) one_pos le_rfl hα).mpr
    (by rwa [sub_zero, div_one])
  have hμ0 : 0 < μ := (muC_nonneg hα).trans_lt hμ
  have hu := S.u_pos
  have hA := S.A_pos
  have hB := S.B_pos
  have hAB : 0 < A * B := by positivity
  have e1 := S.dρ.unique hasDerivAt_action_ρ
  have e2 := S.dη.unique hasDerivAt_action_η
  have e3 := S.du.unique (hasDerivAt_action_u hu hA hB)
  have e4 := S.dA.unique (hasDerivAt_action_A hu hA hB)
  have e5 := S.dB.unique (hasDerivAt_action_B hu hA hB)
  have r1 : ρ * (A - B) = u := by
    field_simp at e4
    linear_combination e4 - B * e5
  have r6 : α * Real.sinh η = A - B := by
    have : ρ * (α * Real.sinh η) = ρ * (A - B) := by linear_combination -e2 - r1
    exact mul_left_cancel₀ S.ρ_pos.ne' this
  have r7 : α * Real.exp η = 2 * A := by
    rw [← Real.cosh_add_sinh]; linear_combination -e1 + r6
  have r8 : α * Real.exp (-η) = 2 * B := by
    rw [← Real.cosh_sub_sinh]; linear_combination -e1 - r6
  have hT : A * B = (α / 2) ^ 2 := by
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-(α * Real.exp (-η)) / 4) * r7 - (A / 2) * r8 + (α ^ 2 / 4) * h2
  have hs : √(A * B) = α / 2 := by rw [hT, Real.sqrt_sq (by positivity)]
  have hh : 2 * √(A * B) = α := by rw [hs]; ring
  have hη : η = Real.log A - Real.log (α / 2) := by
    have h3 : Real.exp η = A / (α / 2) := by field_simp; linarith
    rw [← Real.log_div hA.ne' (by positivity), ← h3, Real.log_exp]
  rw [hh, hs] at e3
  have hslope : slopeF α u = -|μ| := by rw [abs_of_pos hμ0]; linarith
  rw [S.saddleEnergy_eq one_pos le_rfl hα, freeEnergy_eq_of_slope hα hu hslope, abs_of_pos hμ0,
    mfAction, chargeF, hh]
  linear_combination (-ρ) * e1 - u * hη

end LGT.OneLink
