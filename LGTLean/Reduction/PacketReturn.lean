/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MomentumCube
import LGTLean.Reduction.PacketAmplitude
import LGTLean.Reduction.BlochReturn

/-!
# The long-time limit of the return amplitude of a packet

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`. Here `F = A ∘ physicalMomentum`, with
`t ∈ 𝕋^D` read as a momentum in `[0, 2π)^D`, and `IsOrderedBlochSpectrum A E` says that the
continuous functions `E k 0 ≥ E k 1 ≥ …` list the eigenvalues of `A k` with their multiplicities.

Let `μ_x = R.packetMeasure E x` be the energy distribution of a packet `x`. It is absolutely
continuous with respect to the density of states `blochEnergyMeasure E`. Suppose now that `F` is the
restriction to real momenta of a matrix holomorphic in the strip `momentumStrip (1/16)`, and let
`flatEnergies` be the set of numbers that are eigenvalues at every real momentum. Then `μ_x` is
absolutely continuous with respect to the Lebesgue measure outside this finite set, and

    limsup_{t → ∞} |⟪x, H t x⟫| = μ_x (flatEnergies).

## Main results

* `LGT.OneParticleBand.packetMeasure_absolutelyContinuous`.
* `LGT.OneParticleBand.packetMeasure_restrict_absolutelyContinuous`.
* `LGT.OneParticleBand.limsup_norm_survival`, `LGT.OneParticleBand.tendsto_survival_iff`.
-/

open Filter ManyBody Matrix MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

/-- The energy distribution of every packet is absolutely continuous with respect to the density of
states `blochEnergyMeasure E`. -/
theorem packetMeasure_absolutelyContinuous (hE : IsOrderedBlochSpectrum A E) (x : R.space) :
    R.packetMeasure E x ≪ blochEnergyMeasure E := by
  intro s hs
  rw [blochEnergyMeasure, sum_apply, Finset.sum_eq_zero_iff] at hs
  rw [packetMeasure, sum_apply, Finset.sum_eq_zero_iff]
  intro i hi
  have hm : Measurable (fun k ↦ E k i) := ((continuous_apply i).comp hE.continuous).measurable
  apply (withDensity_absolutelyContinuous _ _).map
    (show Measurable (fun t ↦ E (physicalMomentum t) i) from hm.comp measurable_physicalMomentum)
  change ((momentumMeasure D).map ((fun k ↦ E k i) ∘ physicalMomentum)) s = 0
  rw [← Measure.map_map hm measurable_physicalMomentum, map_physicalMomentum,
    Measure.map_smul _ hm.aemeasurable, smul_apply]
  change _ • blochLevelMeasure (fun k ↦ E k i) s = 0
  rw [hs i hi, smul_zero]

section Analytic

variable {B : (Fin D → ℂ) → Matrix Q Q ℂ}
  (S : OneParticleBand H M s e δ γ c C
    ((fun k : Fin D → ℝ ↦ B fun j ↦ k j) ∘ physicalMomentum))
  (hE : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ B fun j ↦ k j) E)
  (hB : ∀ i j, DifferentiableOn ℂ (fun k ↦ B k i j) (momentumStrip (1 / 16)))

include hE hB

/-- For a holomorphic matrix, the energy distribution of a packet is absolutely continuous with
respect to the Lebesgue measure outside the flat energies. In particular it has no singular
continuous part. -/
theorem packetMeasure_restrict_absolutelyContinuous (x : S.space) :
    (S.packetMeasure E x).restrict
      (flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j))ᶜ ≪ volume :=
  ((S.packetMeasure_absolutelyContinuous hE x).restrict _).trans
    (hE.blochEnergyMeasure_absolutelyContinuous hB)

variable [CompleteSpace K]

/-- For a holomorphic matrix, `limsup_t |⟪x, H t x⟫|` is the mass that the energy distribution of
`x` gives to the flat energies. -/
theorem limsup_norm_survival (x : S.space) :
    limsup (fun u : ℝ ↦ ‖⟪(x : K), H u x⟫_ℂ‖) atTop =
      (S.packetMeasure E x).real (flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j)) := by
  have := S.isFiniteMeasure_packetMeasure hE x
  simp_rw [← S.charFun_packetMeasure hE x, charFun_neg, Complex.norm_conj]
  exact hE.limsup_norm_charFun hB (S.packetMeasure_absolutelyContinuous hE x)

/-- For a holomorphic matrix, `⟪x, H t x⟫ → 0` as `t → ∞` if and only if the energy distribution of
`x` gives no mass to the flat energies. -/
theorem tendsto_survival_iff (x : S.space) :
    Tendsto (fun u : ℝ ↦ ⟪(x : K), H u x⟫_ℂ) atTop (𝓝 0) ↔
      S.packetMeasure E x (flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j)) = 0 := by
  have := S.isFiniteMeasure_packetMeasure hE x
  rw [← tendsto_charFun_zero_iff_of_finite hE.finite_flatEnergies
    (S.packetMeasure_restrict_absolutelyContinuous hE hB x),
    tendsto_zero_iff_norm_tendsto_zero, tendsto_zero_iff_norm_tendsto_zero
      (f := charFun (S.packetMeasure E x))]
  simp only [← S.charFun_packetMeasure hE x, charFun_neg, Complex.norm_conj]

end Analytic

end LGT.OneParticleBand
