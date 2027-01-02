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
# The limit of position over time for a packet

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`.

Let `Q` have one element, so that `F t` is a real function of the momentum with the derivative `v`
in the direction `j`. The vectors `R.wannier z`, `z ∈ ℤ^D`, are an orthonormal basis of the band,
translates of each other. For a unit vector `x` of the band, `R.scaledPositionLaw hx j u` is the
distribution of `z_j / u` when `z` has the probability `|⟪R.wannier z, H u x⟫|²`. As `u → ∞` it
converges weakly to `R.velocityLaw hx hv`, the distribution of `v(t)` when `t` has the density
`|x̂(t)|²`, for every unit vector `x`, without a condition on its moments. The characteristic
function at `ξ` is the overlap of the Fourier transform of `H u x` with its translate by `ξ / u`.

## Main definitions

* `LGT.OneParticleBand.velocityLaw`, `LGT.OneParticleBand.scaledPositionLaw`,
  `LGT.OneParticleBand.IsBallistic`.

## Main results

* `LGT.OneParticleBand.tendsto_scaledPositionLaw`, `LGT.OneParticleBand.isBallistic`.
-/

open Filter ManyBody Matrix MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] [Unique Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)

/-- A translation of the Fourier transform of `x` by `r` in the direction `j` multiplies the
coefficient `⟪R.wannier z, x⟫` by `e^{-i r z_j}`. -/
theorem inner_wannier_shift (j : Fin D) (r : ℝ) (x : R.space) (z : Fin D → ℤ) :
    ⟪R.wannier z, R.scalarFourier.symm (shiftMomentum j r (R.scalarFourier x))⟫_ℂ =
      Complex.exp (-Complex.I * z j * r) * ⟪R.wannier z, x⟫_ℂ := by
  rw [R.inner_wannier, R.scalarFourier.apply_symm_apply, R.inner_wannier,
    ← siteAmplitude_shift, siteAmplitude, siteAmplitude]
  apply integral_congr_ae
  filter_upwards [shiftMomentum_ae j r (R.scalarFourier x)] with t ht
  rw [ht]

/-- The distribution of `v(t)` when the momentum `t` has the density `|x̂(t)|²`, for a unit vector
`x` with the Fourier transform `x̂`. -/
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

/-- The distribution of `z_j / u` when the site `z` has the probability `|⟪R.wannier z, H u x⟫|²`.
-/
def scaledPositionLaw {x : R.space} (hx : ‖x‖ = 1) (j : Fin D) (u : ℝ) :
    ProbabilityMeasure ℝ :=
  observationLaw Measure.count (fun z ↦ ⟪R.wannier z, R.evolve u x⟫_ℂ)
    (lintegral_sq_one_basis R.wannier ((R.norm_evolve u x).trans hx))
    (measurable_of_countable (fun z ↦ (z j : ℝ) / u))

/-- The characteristic function of `z_j / u` at `ξ` is the scalar product of the Fourier transform
of `H u x` and its translate by `ξ / u` in the direction `j`. -/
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

/-- **The limit of position over time.** For every unit vector of the band, the distribution of
`z_j / u` converges weakly to that of the group velocity as `u → ∞`. -/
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

/-- **Ballistic spreading in the direction `j`** of a band with one level and the group velocity
`v`. For every unit vector of the band, `z_j / u` converges in distribution to the velocity, which
has a density, and the probability that `z_j / u` lies in an interval of length tending to zero
tends to zero, uniformly in the position of the interval. For the vector `R.wannier 0` the second
moment of `z_j` is `speed² u²` at every time. -/
structure IsBallistic (j : Fin D) (v : UnitAddTorus (Fin D) → ℝ) (speed : ℝ) : Prop where
  /-- `v` is the group velocity. -/
  velocity : IsGroupVelocity (fun t ↦ (F t default default).re) j v
  /-- The distribution of the velocity is absolutely continuous. -/
  density : ∀ {x : R.space} (hx : ‖x‖ = 1),
    (R.velocityLaw hx velocity.measurable_deriv : Measure ℝ) ≪ volume
  /-- The distribution of `z_j / u` converges weakly to that of the velocity. -/
  limit : ∀ {x : R.space} (hx : ‖x‖ = 1),
    Tendsto (R.scaledPositionLaw hx j) atTop (𝓝 (R.velocityLaw hx velocity.measurable_deriv))
  /-- Intervals of radius `r u → 0` have a probability that tends to zero, uniformly in their
  centres. -/
  escape : ∀ {x : R.space} (hx : ‖x‖ = 1) {r : ℝ → ℝ}, Tendsto r atTop (𝓝 0) →
    Tendsto (fun u ↦ ⨆ c : ℝ, (R.scaledPositionLaw hx j u : Measure ℝ)
      (Metric.closedBall c (r u))) atTop (𝓝 0)
  /-- The speed is positive. -/
  positive : 0 < speed
  /-- The speed is the root mean square of the velocity over the torus. -/
  rms : speed ^ 2 = ∫ t, v t ^ 2 ∂momentumMeasure D
  /-- The second moment of the position for the initial vector `R.wannier 0`. -/
  moment : ∀ u : ℝ, HasSum (fun z : Fin D → ℤ ↦ (z j : ℝ) ^ 2 *
    ‖⟪(R.wannier z : K), H u (R.wannier 0)⟫_ℂ‖ ^ 2) (u ^ 2 * speed ^ 2)

/-- If `v` is the group velocity, pulls back Lebesgue null sets to null sets, and has the positive
root mean square `speed`, the band spreads ballistically. -/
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
