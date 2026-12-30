/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.ObservationLaw
import LGTLean.Net.ShrinkingWindows
import LGTLean.Net.VelocityLimit
import LGTLean.Reduction.BallisticBand

/-!
# Weak limit of the position divided by time

For every normalized wave packet the law of `zⱼ/u` in the Wannier basis at
time `u` converges to the law of the group velocity `∂ⱼE` in the initial
momentum distribution. This includes packets with infinite second moment.
-/

open Filter ManyBody Matrix MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] [Unique Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)

theorem inner_wannier_shift (j : Fin D) (r : ℝ) (x : R.space) (z : Fin D → ℤ) :
    ⟪R.wannier z, R.scalarFourier.symm (shiftMomentum j r (R.scalarFourier x))⟫_ℂ =
      Complex.exp (-Complex.I * z j * r) * ⟪R.wannier z, x⟫_ℂ := by
  rw [R.inner_wannier, R.scalarFourier.apply_symm_apply, R.inner_wannier,
    ← siteAmplitude_shift, siteAmplitude, siteAmplitude]
  apply integral_congr_ae
  filter_upwards [shiftMomentum_ae j r (R.scalarFourier x)] with t ht
  rw [ht]

/-- The velocity in the initial momentum distribution. -/
def velocityLaw {x : R.space} (hx : ‖x‖ = 1) {v : UnitAddTorus (Fin D) → ℝ}
    (hv : Measurable v) : ProbabilityMeasure ℝ :=
  observationLaw (momentumMeasure D) (R.scalarFourier x)
    (lintegral_sq_one_of_norm_eq_one (by rw [LinearIsometryEquiv.norm_map, hx])) hv

variable [CompleteSpace K]

omit [Unique Q] in
theorem norm_evolve (u : ℝ) (x : R.space) : ‖R.evolve u x‖ = ‖x‖ := by
  change ‖(R.evolve u x : K)‖ = ‖(x : K)‖
  rw [R.evolve_eq]
  exact (H u).norm_map x

/-- The distribution of the measured site coordinate divided by elapsed time.
The amplitude at site `z` is the overlap with the translate `R.wannier z`. -/
def scaledPositionLaw {x : R.space} (hx : ‖x‖ = 1) (j : Fin D) (u : ℝ) :
    ProbabilityMeasure ℝ :=
  observationLaw Measure.count (fun z ↦ ⟪R.wannier z, R.evolve u x⟫_ℂ)
    (lintegral_sq_one_basis R.wannier ((R.norm_evolve u x).trans hx))
    (measurable_of_countable (fun z ↦ (z j : ℝ) / u))

theorem charFun_scaledPositionLaw {x : R.space} (hx : ‖x‖ = 1) (j : Fin D) (u ξ : ℝ) :
    charFun (R.scaledPositionLaw hx j u) ξ =
      ⟪shiftMomentum j (ξ / u) (R.scalarFourier (R.evolve u x)),
        R.scalarFourier (R.evolve u x)⟫_ℂ := by
  let y := R.evolve u x
  let z := R.scalarFourier.symm (shiftMomentum j (ξ / u) (R.scalarFourier y))
  have he : ⟪shiftMomentum j (ξ / u) (R.scalarFourier y), R.scalarFourier y⟫_ℂ = ⟪z, y⟫_ℂ := by
    rw [← R.scalarFourier.inner_map_map z y, R.scalarFourier.apply_symm_apply]
  rw [scaledPositionLaw, charFun_observationLaw_basis _ ((R.norm_evolve u x).trans hx), he,
    ← R.wannier.tsum_inner_mul_inner]
  refine tsum_congr fun w ↦ ?_
  change _ = ⟪z, R.wannier w⟫_ℂ * ⟪R.wannier w, y⟫_ℂ
  conv_rhs =>
    lhs
    rw [← inner_conj_symm]
  rw [R.inner_wannier_shift, map_mul, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_intCast, map_div₀, Complex.conj_ofReal,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow]
  rw [mul_assoc (Complex.exp _), Complex.conj_mul']
  congr 2
  ring

/-- **The velocity law for all wave packets.** The convergence is weak convergence
of probability measures, with real time tending to infinity. -/
theorem tendsto_scaledPositionLaw {x : R.space} (hx : ‖x‖ = 1)
    {v : UnitAddTorus (Fin D) → ℝ} {j : Fin D}
    (hv : IsGroupVelocity (fun t ↦ (F t default default).re) j v) :
    Tendsto (R.scaledPositionLaw hx j) atTop (𝓝 (R.velocityLaw hx hv.measurable_deriv)) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ProbabilityMeasure.tendsto_of_tendsto_charFun
    (fun ξ ↦ ?_)
  simp only [Function.comp_apply, R.charFun_scaledPositionLaw, velocityLaw,
    charFun_observationLaw (Lp.stronglyMeasurable _).measurable]
  exact (hv.tendsto_inner_shift (R.scalarFourier x) (fun t ↦ R.scalarFourier (R.evolve t x))
    (fun t ↦ R.scalar_evolve t x) ξ).comp hu

/-- **Ballistic spreading** of a scalar band in direction `j`.

Every normalized packet has a limiting distribution of the position divided
by time, with a density. The probability in every strip of width `o(u)` goes
to zero uniformly in the centre of the strip. For a single Wannier state the
second moment is exactly quadratic, with strictly positive coefficient. -/
structure IsBallistic (j : Fin D) (v : UnitAddTorus (Fin D) → ℝ) (speed : ℝ) : Prop where
  velocity : IsGroupVelocity (fun t ↦ (F t default default).re) j v
  density : ∀ {x : R.space} (hx : ‖x‖ = 1),
    (R.velocityLaw hx velocity.measurable_deriv : Measure ℝ) ≪ volume
  limit : ∀ {x : R.space} (hx : ‖x‖ = 1),
    Tendsto (R.scaledPositionLaw hx j) atTop (𝓝 (R.velocityLaw hx velocity.measurable_deriv))
  escape : ∀ {x : R.space} (hx : ‖x‖ = 1) {r : ℝ → ℝ}, Tendsto r atTop (𝓝 0) →
    Tendsto (fun u ↦ ⨆ c : ℝ, (R.scaledPositionLaw hx j u : Measure ℝ)
      (Metric.closedBall c (r u))) atTop (𝓝 0)
  positive : 0 < speed
  rms : speed ^ 2 = ∫ t, v t ^ 2 ∂momentumMeasure D
  moment : ∀ u : ℝ, HasSum (fun z : Fin D → ℤ ↦ (z j : ℝ) ^ 2 *
    ‖⟪(R.wannier z : K), H u (R.wannier 0)⟫_ℂ‖ ^ 2) (u ^ 2 * speed ^ 2)

theorem isBallistic {j : Fin D} {v : UnitAddTorus (Fin D) → ℝ} {speed : ℝ}
    (hv : IsGroupVelocity (fun t ↦ (F t default default).re) j v)
    (hq : QuasiMeasurePreserving v (momentumMeasure D) volume)
    (hs : 0 < speed) (hr : speed ^ 2 = ∫ t, v t ^ 2 ∂momentumMeasure D) :
    R.IsBallistic j v speed := by
  have hμ {x : R.space} (hx : ‖x‖ = 1) :
      (R.velocityLaw hx hv.measurable_deriv : Measure ℝ) ≪ volume :=
    (hq.mono_left (withDensity_absolutelyContinuous _ _)).absolutelyContinuous
  refine ⟨hv, @hμ, fun hx ↦ R.tendsto_scaledPositionLaw hx hv, ?_, hs, hr, fun u ↦ ?_⟩
  · intro x hx r ht
    exact tendsto_sup_measure_shrinking (R.tendsto_scaledPositionLaw hx hv)
      (fun c ↦ hμ hx (measure_singleton c)) ht
  · rw [hr]
    exact R.hasSum_position_sq hv u

end LGT.OneParticleBand

end
