/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandEvolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Decay of one-particle matrix elements

Absolute continuity of the distribution of energies implies that the return
amplitude tends to zero. By polarization this holds against every fixed wave
packet and hence against every fixed vector of the ambient Hilbert space.
-/

open Filter ManyBody Matrix MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT

/-- The Riemann–Lebesgue lemma for a finite, absolutely continuous distribution
of energies with the phase convention `exp(-i t E)`. -/
theorem tendsto_phase_integral {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    Tendsto (fun t : ℝ ↦ ∫ v : ℝ, Complex.exp (-Complex.I * t * v) ∂μ) atTop (𝓝 0) := by
  let g := fun v ↦ ((μ.rnDeriv volume v).toReal : ℂ)
  have h : Tendsto (fun t : ℝ ↦ t / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp h).congr fun t ↦ ?_
  simp only [Function.comp_apply]
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hμ,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _)]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, Complex.real_smul, g]
  conv_rhs => rw [mul_comm]
  congr 2
  push_cast
  field_simp

namespace OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Fintype Q] [DecidableEq Q] [Unique Q]
  {H : UnitaryFlow K} {M : Submodule ℂ K} {s : (Fin D → ℤ) × Q → K}
  {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)
  (hf : QuasiMeasurePreserving (fun t ↦ (F t default default).re) (momentumMeasure D) volume)

include hf

/-- Every wave packet has a vanishing return amplitude. -/
theorem tendsto_return (x : R.space) :
    Tendsto (fun t ↦ ⟪(x : K), H t x⟫_ℂ) atTop (𝓝 0) :=
  (tendsto_phase_integral (R.energyMeasure_absolutelyContinuous hf x)).congr
    fun t ↦ (R.inner_evolve t x).symm

/-- **Weak decay of every wave packet against every fixed test vector.** -/
theorem tendsto_inner_apply (x : R.space) (y : K) :
    Tendsto (fun t ↦ ⟪y, H t x⟫_ℂ) atTop (𝓝 0) := by
  have : CompleteSpace R.space := R.frame.isolated.closed.completeSpace_coe
  let p := R.space.orthogonalProjectionOnto y
  have h (v : R.space) : Tendsto (fun t ↦ ⟪H t v, (v : K)⟫_ℂ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inner_conj_symm, map_zero] using
      (Complex.continuous_conj.tendsto _).comp (R.tendsto_return hf v)
  have hc : Tendsto (fun t ↦ ⟪H t x, (p : K)⟫_ℂ) atTop (𝓝 0) := by
    have h₁ := (h (p + x)).sub (h (p - x))
    have h₂ := (h (p + Complex.I • x)).const_mul Complex.I
    have h₃ := (h (p - Complex.I • x)).const_mul Complex.I
    have hd := ((h₁.add h₂).sub h₃).div_const (4 : ℂ)
    simp only [mul_zero, sub_zero, add_zero, zero_div] at hd
    exact hd.congr fun t ↦ (inner_map_polarization (H t).toLinearMap p x).symm
  have h' : Tendsto (fun t ↦ ⟪(p : K), H t x⟫_ℂ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inner_conj_symm, map_zero] using
      (Complex.continuous_conj.tendsto _).comp hc
  refine h'.congr fun t ↦ ?_
  rw [← R.evolve_eq]
  exact R.space.inner_orthogonalProjectionOnto_eq_of_mem_right (R.evolve t x) y

end OneParticleBand

end LGT

end
