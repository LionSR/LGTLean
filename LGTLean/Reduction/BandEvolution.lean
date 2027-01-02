/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ScalarMeasure
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Time evolution in an isolated band

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`.

The generator `h` may be unbounded, but its restriction `R.energy` to the band is bounded, and the
evolution in the band is the exponential series `R.evolve t = exp(-i t R.energy)`. This file proves
that it is the restriction of `H t`. If `Q` has one element, the Fourier transform turns
`R.evolve u` into the multiplication by `e^{-iu F(t)}`, and `⟪x, H u x⟫ = ∫ e^{-iuz} dμ(z)` with the
energy distribution `μ = R.energyMeasure x`.

## Main definitions

* `LGT.boundedPropagator`, `LGT.OneParticleBand.evolve`.

## Main results

* `LGT.boundedPropagator_eq`, `LGT.OneParticleBand.evolve_eq`.
* `LGT.OneParticleBand.scalar_evolve`, `LGT.OneParticleBand.inner_evolve`.
-/

open Filter ManyBody Matrix MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT

/-- If a series of functions converges to `F` in `L²` and pointwise to `G`, then `F = G` almost
everywhere. -/
theorem ae_eq_of_hasSum_L2 {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {f : ℕ → Lp ℂ 2 μ} {F : Lp ℂ 2 μ} {g : T → ℕ → ℂ} {G : T → ℂ}
    (hf : HasSum f F) (hg : ∀ t, HasSum (g t) (G t))
    (he : ∀ n, ∀ᵐ t ∂μ, f n t = g t n) : ∀ᵐ t ∂μ, F t = G t := by
  obtain ⟨σ, hσ, h⟩ := (tendstoInMeasure_of_tendsto_Lp hf.tendsto_sum_nat).exists_seq_tendsto_ae
  have hs := ae_all_iff.2 fun n ↦ Lp.coeFn_finsetSum (Finset.range n) f
  filter_upwards [h, hs, ae_all_iff.2 he] with t ht hsum heq
  refine tendsto_nhds_unique ht (((hg t).tendsto_sum_nat.comp hσ.tendsto_atTop).congr fun n ↦ ?_)
  simp only [Function.comp_apply, hsum, Finset.sum_apply, heq]

section Bounded

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The exponential `e^{-itA}` of a bounded operator `A`. -/
def boundedPropagator (A : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-Complex.I * t) • A)

variable [CompleteSpace E]

/-- Let `J` be a bounded map into the space of a unitary group `H` with `(J x, J (A x))` in the
graph of its generator for every `x`, where `A` is bounded. Then `J e^{-itA} = H t J`. -/
theorem boundedPropagator_eq {H : UnitaryFlow K} (J : E →L[ℂ] K) (A : E →L[ℂ] E)
    (h : ∀ x, (J x, J (A x)) ∈ H.generator.graph) (t : ℝ) (x : E) :
    J (boundedPropagator A t x) = H t (J x) := by
  let B := -Complex.I • A
  let f := fun u : ℝ ↦ NormedSpace.exp (u • B) x
  have hd (u : ℝ) : HasDerivAt (fun v ↦ J (f v)) (-Complex.I • J (A (f u))) u := by
    have hv := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B u)
    rw [← map_smul]
    exact (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u hv
  have h₀ (u : ℝ) : HasDerivAt (fun v ↦ H (-v) (J (f v))) 0 u := by
    have hv := UnitaryFlow.hasDerivAt_apply_comp (hd u) (H.mem_graph_generator.mp (h (f u))) (-1)
    simpa using hv
  have he := is_const_of_deriv_eq_zero (fun u ↦ (h₀ u).differentiableAt)
    (fun u ↦ (h₀ u).deriv) t 0
  have he' : f t = boundedPropagator A t x := by
    simp only [f, B, boundedPropagator, ← Complex.coe_smul, smul_smul, mul_comm (t : ℂ)]
  rw [he', show f 0 = x by simp [f], neg_zero, H.map_zero] at he
  rw [← he, H.apply_neg_apply]

/-- If a bounded map `V` into `L²` turns every power of `A` into the multiplication by that power of
a function `m`, it turns `e^{-iuA}` into the multiplication by `e^{-iu m}`. -/
theorem ae_boundedPropagator {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (V : E →L[ℂ] Lp ℂ 2 μ) (A : E →L[ℂ] E) (m : T → ℂ) (u : ℝ) (x : E)
    (hpow : ∀ n : ℕ, ∀ᵐ t ∂μ, V ((A ^ n) x) t = m t ^ n * V x t) :
    ∀ᵐ t ∂μ, V (boundedPropagator A u x) t = Complex.exp (-Complex.I * u * m t) * V x t := by
  let z := -Complex.I * u
  have h := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • A)).mapL
    (ContinuousLinearMap.apply ℂ E x)).mapL V
  have h' (t : T) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z * m t)).mul_right (V x t)
  simp only [← Complex.exp_eq_exp_ℂ] at h'
  refine ae_eq_of_hasSum_L2 h h' fun n ↦ ?_
  let a := (n.factorial : ℂ)⁻¹
  change ∀ᵐ t ∂μ, V (a • ((z • A) ^ n) x) t = (a * (z * m t) ^ n) * V x t
  rw [smul_pow, smul_apply, smul_smul, map_smul]
  filter_upwards [Lp.coeFn_smul (a * z ^ n) (V ((A ^ n) x)), hpow n] with t ht hp
  rw [ht, Pi.smul_apply, smul_eq_mul, hp, mul_pow z (m t)]
  simp only [mul_assoc]

end Bounded

namespace OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)

/-- The time evolution `e^{-it R.energy}` in the band. -/
def evolve (t : ℝ) : R.space →L[ℂ] R.space := boundedPropagator R.energy t

variable [CompleteSpace K]

/-- The evolution in the band is the restriction of the unitary group `H`. -/
theorem evolve_eq (t : ℝ) (x : R.space) : (R.evolve t x : K) = H t x := by
  have : CompleteSpace R.space := R.frame.isolated.closed.completeSpace_coe
  exact boundedPropagator_eq R.space.subtypeL R.energy R.graph t x

variable [Unique Q]

/-- For a band with one level, the evolution multiplies the Fourier transform by `e^{-iu F(t)}`. -/
theorem scalar_evolve (u : ℝ) (x : R.space) : ∀ᵐ t ∂momentumMeasure D,
    R.scalarFourier (R.evolve u x) t =
      Complex.exp (-Complex.I * u * (F t default default).re) * R.scalarFourier x t := by
  have : CompleteSpace R.space := R.frame.isolated.closed.completeSpace_coe
  exact ae_boundedPropagator R.scalarFourier.toLinearIsometry.toContinuousLinearMap R.energy
    (fun t ↦ (F t default default).re) u x (R.scalar_energy_pow x)

/-- For a band with one level, `⟪x, H u x⟫` is the Fourier transform of the energy distribution of
`x`. -/
theorem inner_evolve (u : ℝ) (x : R.space) :
    ⟪(x : K), H u x⟫_ℂ =
      ∫ v : ℝ, Complex.exp (-Complex.I * u * v) ∂R.energyMeasure x := by
  rw [← R.evolve_eq]
  change ⟪x, R.evolve u x⟫_ℂ = _
  exact (R.integral_energyMeasure (φ := fun v ↦ Complex.exp (-Complex.I * u * v)) (by fun_prop)
    (R.scalar_evolve u x)).symm

end OneParticleBand

end LGT

end
