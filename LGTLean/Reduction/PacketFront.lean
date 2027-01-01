/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ExponentialMoment
import LGTLean.Net.ExponentialTails
import LGTLean.Reduction.PacketVelocity

/-!
# Sharp propagation speed of a Wannier packet

The essential supremum of the absolute group velocity is a threshold.
Beyond every faster cone the probability is exponentially small. Every
slower cone misses a positive fraction even in the limit. The upper bound
also controls distances of order the cube root of time from the front.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT

variable {D : ℕ} {E v : UnitAddTorus (Fin D) → ℝ} {j : Fin D}

/-- Essential maximum of the absolute angular group velocity. -/
def frontSpeed (v : UnitAddTorus (Fin D) → ℝ) : ℝ :=
  essSup (fun t ↦ |v t|) (momentumMeasure D)

theorem IsGroupVelocity.ae_le_frontSpeed (hv : IsGroupVelocity E j v) :
    ∀ᵐ t ∂momentumMeasure D, |v t| ≤ frontSpeed v := by
  obtain ⟨C, hC⟩ := hv.bound
  exact ae_le_essSup ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩

theorem frontSpeed_le {b : ℝ} (h : ∀ᵐ t ∂momentumMeasure D, |v t| ≤ b) :
    frontSpeed v ≤ b :=
  essSup_le_of_ae_le b h (isCoboundedUnder_le_of_le _ (fun _ ↦ abs_nonneg _))

/-- An almost everywhere bound on the speed controls the maximum of the
approximating sine, by following a countable dense set of rotations. -/
theorem IsGroupVelocity.abs_frontSpeed_sub_le (hv : IsGroupVelocity E j v)
    {a C : ℝ} (ha : 0 ≤ a)
    (he : ∀ t, |v t - a * Real.sin (physicalMomentum t j)| ≤ C) : |frontSpeed v - a| ≤ C := by
  refine abs_le.mpr ⟨?_, sub_le_iff_le_add.mpr (frontSpeed_le (Eventually.of_forall fun t ↦ ?_))⟩
  · have hm : ∀ᵐ t ∂momentumMeasure D, ∀ x : ℚ,
        |v (t + momentumShift j x)| ≤ frontSpeed v :=
      ae_all_iff.mpr fun x ↦
        (measurePreserving_add_right _ _).quasiMeasurePreserving.ae hv.ae_le_frontSpeed
    obtain ⟨t, ht⟩ := hm.exists
    have h (r : ℝ) : a * Real.sin (physicalMomentum t j + r) ≤ frontSpeed v + C := by
      refine Rat.denseRange_cast.induction_on (p := fun y ↦
        a * Real.sin (physicalMomentum t j + y) ≤ frontSpeed v + C) r
        (isClosed_le (by fun_prop) continuous_const) fun x ↦ ?_
      have h₁ := (abs_le.mp (he (t + momentumShift j x))).1
      obtain ⟨n, hn⟩ := physicalMomentum_add_shift t j x
      rw [hn, Pi.add_apply, Pi.single_eq_same, mul_comm _ (n j : ℝ),
        Real.sin_add_int_mul_two_pi] at h₁
      linarith [(abs_le.mp (ht x)).2]
    have h₁ := h (Real.pi / 2 - physicalMomentum t j)
    rw [add_sub_cancel, Real.sin_pi_div_two, mul_one] at h₁
    linarith
  · have h₁ := abs_sub_abs_le_abs_sub (v t) (a * Real.sin (physicalMomentum t j))
    rw [abs_mul, abs_of_nonneg ha] at h₁
    linarith [he t, mul_le_of_le_one_right ha (Real.abs_sin_le_one (physicalMomentum t j))]

namespace OneParticleBand

variable {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] [Unique Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)

theorem velocityLaw_wannier {v : UnitAddTorus (Fin D) → ℝ} (hm : Measurable v) :
    (R.velocityLaw (R.wannier.orthonormal.norm_eq_one 0) hm : Measure ℝ) =
      (momentumMeasure D).map v := by
  have h : (fun t ↦ ENNReal.ofReal (‖R.scalarFourier (R.wannier 0) t‖ ^ 2)) =ᵐ[momentumMeasure D]
      (1 : UnitAddTorus (Fin D) → ℝ≥0∞) := by
    filter_upwards [coeFn_mFourierLp 2 (0 : Fin D → ℤ)] with t ht
    rw [R.scalarFourier_wannier, neg_zero, ht, mFourier_norm_apply]
    simp
  rw [velocityLaw, observationLaw, ProbabilityMeasure.coe_mk, withDensity_congr_ae h,
    withDensity_one]

variable [CompleteSpace K]

/-- Law of `zⱼ/u` at time `u` for the initially localized state at the origin. -/
def wannierLaw (j : Fin D) (u : ℝ) : ProbabilityMeasure ℝ :=
  R.scaledPositionLaw (R.wannier.orthonormal.norm_eq_one 0) j u

/-- Every cone strictly slower than the essential maximum misses a positive
fraction of the probability for all sufficiently large times. -/
theorem positive_liminf_outside
    (hv : IsGroupVelocity (fun t ↦ (F t default default).re) j v) {b : ℝ}
    (hb : b < frontSpeed v) :
    0 < liminf (fun u ↦ (R.wannierLaw j u : Measure ℝ) {x | b < |x|}) atTop := by
  have ho : IsOpen {x : ℝ | b < |x|} := isOpen_lt continuous_const continuous_abs
  refine lt_of_lt_of_le ?_ (ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (R.tendsto_scaledPositionLaw (R.wannier.orthonormal.norm_eq_one 0) hv) ho)
  rw [R.velocityLaw_wannier, Measure.map_apply hv.measurable_deriv ho.measurableSet]
  by_contra! hz
  refine hb.not_ge (frontSpeed_le ?_)
  rw [ae_iff]
  simpa only [not_le, Set.preimage_ofPred_eq] using nonpos_iff_eq_zero.mp hz

/-- The exponential moment of position in the Wannier basis is an integral
of the analytically continued energy. -/
theorem hasSum_wannier_exponential {r B : ℝ} {A : UnitAddTorus (Fin D) → ℂ → ℂ}
    (ha : IsAnalyticShift (fun t ↦ (F t default default).re) j r B A)
    {u a : ℝ} (hu : 0 ≤ u) (hab : |a| < r / 2) :
    HasSum (fun z : Fin D → ℤ ↦ Real.exp (2 * a * z j) *
      ‖⟪R.wannier z, R.evolve u (R.wannier 0)⟫_ℂ‖ ^ 2)
      (∫ t, Real.exp (2 * u * (A t (a * Complex.I)).im) ∂momentumMeasure D) := by
  refine (ha.hasSum_exponential hu hab).congr_fun fun z ↦ ?_
  have he := R.inner_wannier_evolve u z
  rw [← R.evolve_eq] at he
  change ⟪R.wannier z, R.evolve u (R.wannier 0)⟫_ℂ = _ at he
  rw [he]

/-- Exponential tails above the front, uniformly for every time and distance. -/
theorem wannierLaw_le_exp (hv : IsGroupVelocity (fun t ↦ (F t default default).re) j v)
    {r B : ℝ} {A : UnitAddTorus (Fin D) → ℂ → ℂ}
    (ha : IsAnalyticShift (fun t ↦ (F t default default).re) j r B A)
    {L : ℝ} (hL : 0 < L) (hc : ∀ t, ∀ s : ℝ, |s| < r / 2 →
      (A t (s * Complex.I)).im - s * v t ≤ L * |s| ^ 3)
    {u d : ℝ} (hu : 0 < u) (hd : 0 < d) :
    (R.wannierLaw j u : Measure ℝ) {x | frontSpeed v + d / u ≤ |x|} ≤
      ENNReal.ofReal (2 * Real.exp (-d * min (r / 4)
        (Real.sqrt (d / (2 * L * u))))) := by
  have hr := ha.pos
  refine observationLaw_le_exp_of_cube (f := fun z ↦ ⟪R.wannier z, R.evolve u (R.wannier 0)⟫_ℂ)
    (x := fun z ↦ (z j : ℝ)) (lintegral_sq_one_basis R.wannier
      ((R.norm_evolve u _).trans (R.wannier.orthonormal.norm_eq_one 0)))
    hu hr (by positivity) hd ?_
  intro a hab
  exact ⟨_, R.hasSum_wannier_exponential ha hu.le hab,
    IsAnalyticShift.exponential_le hv.ae_le_frontSpeed hu.le (fun t ↦ hc t a hab)⟩

/-- The sharp speed `V` for a packet started at one site. The first estimate
also applies to a distance `d` growing sublinearly with time. -/
structure IsSharpFront (j : Fin D) (V r L : ℝ) : Prop where
  speed_pos : 0 < V
  radius_pos : 0 < r
  cubic_pos : 0 < L
  tail : ∀ {u d : ℝ}, 0 < u → 0 < d →
    (R.wannierLaw j u : Measure ℝ) {x | V + d / u ≤ |x|} ≤
      ENNReal.ofReal (2 * Real.exp (-d * min (r / 4)
        (Real.sqrt (d / (2 * L * u)))))
  lower : ∀ {b : ℝ}, b < V →
    0 < liminf (fun u ↦ (R.wannierLaw j u : Measure ℝ) {x | b < |x|}) atTop

/-- Every strictly faster cone has an exponential bound with a positive
rate and prefactor two for all positive times. -/
theorem IsSharpFront.faster {R : OneParticleBand H M s e δ γ c C F}
    {V r L b : ℝ} (h : R.IsSharpFront j V r L) (hb : V < b) :
    ∃ a > 0, ∀ u : ℝ, 0 < u → (R.wannierLaw j u : Measure ℝ) {x | b ≤ |x|} ≤
      ENNReal.ofReal (2 * Real.exp (-a * u)) := by
  have h₁ := h.radius_pos
  have h₂ := h.cubic_pos
  have h₃ := sub_pos.mpr hb
  refine ⟨(b - V) * min (r / 4) (Real.sqrt ((b - V) / (2 * L))),
    by positivity, fun u hu ↦ ?_⟩
  have ht := h.tail hu (mul_pos h₃ hu)
  rw [mul_div_cancel_right₀ _ hu.ne', add_sub_cancel, mul_div_mul_right _ _ hu.ne'] at ht
  exact ht.trans_eq (by congr 3; ring)

theorem isSharpFront (hv : IsGroupVelocity (fun t ↦ (F t default default).re) j v)
    {r B : ℝ} {A : UnitAddTorus (Fin D) → ℂ → ℂ}
    (ha : IsAnalyticShift (fun t ↦ (F t default default).re) j r B A)
    (hB : 0 < B) (hV : 0 < frontSpeed v) :
    R.IsSharpFront j (frontSpeed v) r (4 * B / r ^ 3) := by
  have hr := ha.pos
  have hp : 0 < 4 * B / r ^ 3 := by positivity
  exact ⟨hV, hr, hp, fun hu hd ↦ R.wannierLaw_le_exp hv ha hp (fun t _ hs ↦
    (abs_le.mp (ha.abs_im_sub_le hv t (hs.trans (half_lt_self hr)))).2) hu hd,
    fun hb ↦ R.positive_liminf_outside hv hb⟩

end OneParticleBand

end LGT

end
