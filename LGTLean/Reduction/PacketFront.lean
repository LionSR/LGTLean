/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ExponentialMoment
import LGTLean.Net.ExponentialTails
import LGTLean.Reduction.PacketVelocity

/-!
# The speed of a packet that starts at one lattice site

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`.

Let `Q` have one element, so that `F t` is a real function of the momentum with the angular
derivative `v` in the direction `j`. The vectors `R.wannier z`, `z ∈ ℤ^D`, are the translates of the
vector with constant Fourier transform and form an orthonormal basis of the band. `R.wannierLaw j u`
is the distribution of `z_j / u` for the coefficients of `H u (R.wannier 0)` in this basis. Let
`V = frontSpeed v` be the essential supremum of `|v|`, and suppose that `V > 0`. If `F` has an
analytic continuation in `k_j` to the disc of radius `r`, with increments at most `B > 0`, then with
`L = 4B / r³`, for all `u, d > 0`,

    P(|z_j| ≥ V u + d) ≤ 2 exp(-d min(r/4, √(d / (2 L u)))),

and for every `b < V` the probability of `|z_j| > b u` stays bounded below by a positive number as
`u → ∞`. The first bound follows from the exponential moments `∑_z e^{2 a z_j} |⟪z, H u 0⟫|² = ∫
e^{2u Im F(k + i a)} dk` by optimizing over `a`.

## Main definitions

* `LGT.frontSpeed`, `LGT.OneParticleBand.wannierLaw`, `LGT.OneParticleBand.IsSharpFront`.

## Main results

* `LGT.OneParticleBand.isSharpFront`: both statements.
* `LGT.OneParticleBand.hasSum_wannier_exponential`: the exponential moments.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT

variable {D : ℕ} {E v : UnitAddTorus (Fin D) → ℝ} {j : Fin D}

/-- The essential supremum of `|v|` with respect to the Haar measure on the torus of momenta. -/
def frontSpeed (v : UnitAddTorus (Fin D) → ℝ) : ℝ :=
  essSup (fun t ↦ |v t|) (momentumMeasure D)

/-- Almost everywhere the modulus of the velocity is at most `frontSpeed v`. -/
theorem IsGroupVelocity.ae_le_frontSpeed (hv : IsGroupVelocity E j v) :
    ∀ᵐ t ∂momentumMeasure D, |v t| ≤ frontSpeed v := by
  obtain ⟨C, hC⟩ := hv.bound
  exact ae_le_essSup ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩

theorem frontSpeed_le {b : ℝ} (h : ∀ᵐ t ∂momentumMeasure D, |v t| ≤ b) :
    frontSpeed v ≤ b :=
  essSup_le_of_ae_le b h (isCoboundedUnder_le_of_le _ (fun _ ↦ abs_nonneg _))

/-- If `|v - a sin k_j| ≤ C` everywhere and `a ≥ 0`, then `|frontSpeed v - a| ≤ C`. -/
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

/-- In the state `R.wannier 0` the momentum is uniformly distributed, so its velocity has the
distribution of `v` under the Haar measure. -/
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

/-- The distribution of `z_j / u` at the time `u`, where `z` has the probability
`|⟪R.wannier z, H u (R.wannier 0)⟫|²`. -/
def wannierLaw (j : Fin D) (u : ℝ) : ProbabilityMeasure ℝ :=
  R.scaledPositionLaw (R.wannier.orthonormal.norm_eq_one 0) j u

/-- For every `b < frontSpeed v` the probability of `|z_j / u| > b` has a positive limit inferior as
`u → ∞`. -/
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

/-- The exponential moment of the position: for `|a| < r/2` and `u ≥ 0`, `∑_z e^{2 a z_j}
|⟪R.wannier z, H u (R.wannier 0)⟫|²` is the integral of `e^{2 u Im A t (i a)}` over the torus, with
`A` the analytic continuation of the energy. -/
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

/-- If `Im A t (i s) - s v(t) ≤ L |s|³` for `|s| < r/2`, then for all `u, d > 0` the probability of
`|z_j / u| ≥ V + d/u`, `V = frontSpeed v`, is at most `2 exp(-d min(r/4, √(d / (2 L u))))`. -/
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

/-- The number `V > 0` is the speed of the packet that starts in `R.wannier 0`: the probability of
`|z_j| ≥ V u + d` is at most `2 exp(-d min(r/4, √(d / (2 L u))))` for all `u, d > 0`, and for
`b < V` the probability of `|z_j| > b u` has a positive limit inferior as `u → ∞`. -/
structure IsSharpFront (j : Fin D) (V r L : ℝ) : Prop where
  /-- The speed is positive. -/
  speed_pos : 0 < V
  /-- The radius of analyticity is positive. -/
  radius_pos : 0 < r
  /-- The cubic constant is positive. -/
  cubic_pos : 0 < L
  /-- The probability beyond the distance `d` from the front at `V u`. -/
  tail : ∀ {u d : ℝ}, 0 < u → 0 < d →
    (R.wannierLaw j u : Measure ℝ) {x | V + d / u ≤ |x|} ≤
      ENNReal.ofReal (2 * Real.exp (-d * min (r / 4)
        (Real.sqrt (d / (2 * L * u)))))
  /-- The probability outside a slower cone does not tend to zero. -/
  lower : ∀ {b : ℝ}, b < V →
    0 < liminf (fun u ↦ (R.wannierLaw j u : Measure ℝ) {x | b < |x|}) atTop

/-- For `b > V` there is `a > 0` such that the probability of `|z_j| ≥ b u` is at most `2 e^{-a u}`
for all `u > 0`. -/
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

/-- **The speed of a packet that starts at one site.** If the energy has an analytic continuation in
`k_j` to the disc of radius `r` with increments at most `B > 0`, and `frontSpeed v > 0`, then
`frontSpeed v` is the speed of the packet in the sense of `IsSharpFront`, with the cubic constant
`4B / r³`. -/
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
