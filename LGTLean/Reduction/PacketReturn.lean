/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MomentumCube
import LGTLean.Reduction.PacketAmplitude
import LGTLean.Reduction.BlochReturn

/-!
# Long-time return of an individual packet

The energy distribution of any normalizable packet is absolutely
continuous with respect to the density of states. For an analytic
dispersion matrix the only persistent frequencies are flat energies.
Their weights depend on the packet.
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

/-- A packet assigns zero probability to every set of zero density of states. -/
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

/-- There is no singular continuous part in the energy distribution. -/
theorem packetMeasure_restrict_absolutelyContinuous (x : S.space) :
    (S.packetMeasure E x).restrict
      (flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j))ᶜ ≪ volume :=
  ((S.packetMeasure_absolutelyContinuous hE x).restrict _).trans
    (hE.blochEnergyMeasure_absolutelyContinuous hB)

variable [CompleteSpace K]

/-- The limit superior of the survival amplitude in absolute value
is exactly the mass of the flat energies in the packet. -/
theorem limsup_norm_survival (x : S.space) :
    limsup (fun u : ℝ ↦ ‖⟪(x : K), H u x⟫_ℂ‖) atTop =
      (S.packetMeasure E x).real (flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j)) := by
  have := S.isFiniteMeasure_packetMeasure hE x
  simp_rw [← S.charFun_packetMeasure hE x, charFun_neg, Complex.norm_conj]
  exact hE.limsup_norm_charFun hB (S.packetMeasure_absolutelyContinuous hE x)

/-- Return decays exactly for packets with zero weight on the flat energies. -/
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
