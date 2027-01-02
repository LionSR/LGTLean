/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketWeights
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The energy distribution of a packet

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`. Here `F = A ∘ physicalMomentum`, with
`t ∈ 𝕋^D` read as a momentum in `[0, 2π)^D`, and `IsOrderedBlochSpectrum A E` says that the
continuous functions `E k 0 ≥ E k 1 ≥ …` list the eigenvalues of `A k` with their multiplicities.

For a packet `x` let `w_i(t) = R.packetWeight E x t i` be the squared norm of the component of
`R.fourier x t` in the eigenspace of the `i`-th eigenvalue, divided by its multiplicity, and write
`k(t) ∈ [0, 2π)^D` for the momentum of `t`. The energy distribution of `x` is the measure

    R.packetMeasure E x = ∑_i (image of w_i(t) dt under t ↦ E (k(t)) i)

on `ℝ`. Its total mass is `‖x‖²` and its moments are `∫ zⁿ dμ(z) = ⟪x, hⁿ x⟫`.

## Main definitions

* `LGT.OneParticleBand.packetMeasure`.

## Main results

* `LGT.OneParticleBand.packetMeasure_moment`, `LGT.OneParticleBand.packetMeasure_univ`.
* `LGT.OneParticleBand.integral_packetMeasure`: integrals as integrals over the momenta.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

theorem integrable_packetWeight (hE : IsOrderedBlochSpectrum A E) (x : R.space) (i) :
    Integrable (fun t ↦ R.packetWeight E x t i) (momentumMeasure D) := by
  have hm : MemLp (fun t ↦ R.fourier x t) ((2 : ℕ) : ℝ≥0∞) (momentumMeasure D) := by
    push_cast
    exact Lp.memLp _
  refine (hm.integrable_norm_pow (by decide)).mono'
    (R.aemeasurable_packetWeight hE x i).aestronglyMeasurable ?_
  filter_upwards [R.sum_packetWeight hE x] with t ht
  rw [Real.norm_of_nonneg (R.packetWeight_nonneg x t i), ← ht]
  exact Finset.single_le_sum (fun j _ ↦ R.packetWeight_nonneg x t j) (Finset.mem_univ _)

/-- The energy distribution of the packet `x`: the sum over the levels `i` of the images, under the
energy `E · i`, of the Haar measure with the density `R.packetWeight E x · i`. -/
def packetMeasure (E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ) (x : R.space) : Measure ℝ :=
  ∑ i, Measure.map (fun t ↦ E (physicalMomentum t) i)
    ((momentumMeasure D).withDensity (fun t ↦ ENNReal.ofReal (R.packetWeight E x t i)))

theorem isFiniteMeasure_packetMeasure (hE : IsOrderedBlochSpectrum A E) (x : R.space) :
    IsFiniteMeasure (R.packetMeasure E x) := by
  have hf (i) := isFiniteMeasure_withDensity_ofReal
    (R.integrable_packetWeight hE x i).hasFiniteIntegral
  unfold packetMeasure
  infer_instance

/-- A measurable function is integrable for the energy distribution if and only if its composition
with each level, times the weight of the level, is integrable over the momenta. -/
theorem integrable_packetMeasure_iff (hE : IsOrderedBlochSpectrum A E) (x : R.space)
    {φ : ℝ → ℂ} (hφ : Measurable φ) :
    Integrable φ (R.packetMeasure E x) ↔ ∀ i, Integrable
      (fun t ↦ (R.packetWeight E x t i : ℂ) * φ (E (physicalMomentum t) i))
      (momentumMeasure D) := by
  rw [packetMeasure, integrable_finsetSum_measure]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun i ↦ ?_
  have hi : Measurable (fun t ↦ E (physicalMomentum t) i) :=
    ((continuous_apply i).comp hE.continuous).measurable.comp measurable_physicalMomentum
  rw [integrable_map_measure hφ.aestronglyMeasurable hi.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀'
      (R.aemeasurable_packetWeight hE x i).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (R.packetWeight_nonneg x _ i), Complex.real_smul,
    Function.comp_apply]

/-- The integral of `φ` over the energy distribution is the integral over the momenta of
`∑_i w_i(t) φ(E (k(t)) i)`. -/
theorem integral_packetMeasure (hE : IsOrderedBlochSpectrum A E) (x : R.space)
    {φ : ℝ → ℂ} (hφ : Measurable φ) (hf : Integrable φ (R.packetMeasure E x)) :
    ∫ u, φ u ∂R.packetMeasure E x = ∫ t, ∑ i,
      (R.packetWeight E x t i : ℂ) * φ (E (physicalMomentum t) i) ∂momentumMeasure D := by
  have hi := (R.integrable_packetMeasure_iff hE x hφ).mp hf
  rw [packetMeasure, integral_finsetSum_measure (integrable_finsetSum_measure.mp hf),
    integral_finsetSum _ (fun i _ ↦ hi i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : Measurable (fun t ↦ E (physicalMomentum t) i) :=
    ((continuous_apply i).comp hE.continuous).measurable.comp measurable_physicalMomentum
  rw [integral_map hm.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      (R.aemeasurable_packetWeight hE x i).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (R.packetWeight_nonneg x _ i), Complex.real_smul]

/-- Every continuous function is integrable for the energy distribution. -/
theorem integrable_packetMeasure (hE : IsOrderedBlochSpectrum A E) (x : R.space)
    {φ : ℝ → ℂ} (hφ : Continuous φ) : Integrable φ (R.packetMeasure E x) := by
  rw [packetMeasure, integrable_finsetSum_measure]
  intro i _
  have hi : Measurable (fun t ↦ E (physicalMomentum t) i) :=
    ((continuous_apply i).comp hE.continuous).measurable.comp measurable_physicalMomentum
  rw [integrable_map_measure hφ.aestronglyMeasurable hi.aemeasurable]
  have := isFiniteMeasure_withDensity_ofReal (R.integrable_packetWeight hE x i).hasFiniteIntegral
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : Fin D → ℝ)) (b := fun _ ↦ 2 * Real.pi))
    |>.exists_bound_of_continuousOn (hφ.comp ((continuous_apply i).comp hE.continuous)).continuousOn
  refine Integrable.of_bound (hφ.measurable.comp hi).aestronglyMeasurable B
    (Eventually.of_forall fun t ↦ hB (physicalMomentum t) ?_)
  constructor
  · intro j
    exact mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (AddCircle.equivIco 1 0 (t j)).property.1
  intro j
  exact mul_le_of_le_one_right (by positivity : 0 ≤ 2 * Real.pi)
    (by simpa using (AddCircle.equivIco 1 0 (t j)).property.2.le)

/-- The moments of the energy distribution are the matrix elements `⟪x, hⁿ x⟫` of the powers of the
Hamiltonian in the band. -/
theorem packetMeasure_moment (hE : IsOrderedBlochSpectrum A E) (x : R.space) (n : ℕ) :
    ∫ u, (u : ℂ) ^ n ∂R.packetMeasure E x = ⟪x, (R.energy ^ n) x⟫_ℂ := by
  have hc : Continuous (fun u : ℝ ↦ (u : ℂ) ^ n) := by fun_prop
  rw [R.integral_packetMeasure hE x hc.measurable (R.integrable_packetMeasure hE x hc),
    ← R.fourier.inner_map_map, L2.inner_def]
  exact integral_congr_ae (R.packetWeight_moment hE x n)

/-- The total mass of the energy distribution is `‖x‖²`. -/
theorem packetMeasure_univ (hE : IsOrderedBlochSpectrum A E) (x : R.space) :
    R.packetMeasure E x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  have := R.isFiniteMeasure_packetMeasure hE x
  have h := R.packetMeasure_moment hE x 0
  simp only [pow_zero, integral_const, Complex.real_smul, mul_one, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, Measure.real] at h
  have h' : (R.packetMeasure E x Set.univ).toReal = ‖x‖ ^ 2 := by
    exact_mod_cast (show (((R.packetMeasure E x Set.univ).toReal : ℝ) : ℂ) = (‖x‖ : ℂ) ^ 2 from h)
  rw [← h', ENNReal.ofReal_toReal (measure_ne_top _ _)]

end LGT.OneParticleBand
