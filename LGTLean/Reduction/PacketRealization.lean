/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PrescribedWeights
import LGTLean.Reduction.PacketReturn

/-!
# Which energy distributions can a single packet have?

A finite positive measure occurs if and only if it is absolutely
continuous with respect to the Bloch density of states. Take the
density with respect to the state count per cell. At each momentum
assign this density to each occurrence of its energy. The square-root
construction then gives a single packet with that energy law.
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

/-- The exact set of distributions in the band, including the possible
atomic part. The mass of a distribution is the squared norm of the packet. -/
theorem exists_packetMeasure_iff (hE : IsOrderedBlochSpectrum A E)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (∃ x : R.space, R.packetMeasure E x = ν) ↔ ν ≪ blochEnergyMeasure E := by
  constructor
  · rintro ⟨x, rfl⟩
    exact R.packetMeasure_absolutelyContinuous hE x
  intro hν
  let f (i) (t) := E (physicalMomentum t) i
  have hf (i) : Measurable (f i) :=
    ((continuous_apply i).comp hE.continuous).measurable.comp measurable_physicalMomentum
  let μ := ∑ i, (momentumMeasure D).map (f i)
  have he : μ = ENNReal.ofReal ((2 * Real.pi) ^ D)⁻¹ • blochEnergyMeasure E := by
    rw [blochEnergyMeasure, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : Measurable (fun k ↦ E k i) := ((continuous_apply i).comp hE.continuous).measurable
    change (momentumMeasure D).map ((fun k ↦ E k i) ∘ physicalMomentum) = _
    rw [← Measure.map_map hm measurable_physicalMomentum, map_physicalMomentum,
      Measure.map_smul _ hm.aemeasurable]
    rfl
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have ha : ν ≪ μ := by
    rw [he]
    exact hν.trans (Measure.absolutelyContinuous_smul (by positivity))
  let ρ (u : ℝ) := (ν.rnDeriv μ u).toReal
  have hm : Measurable ρ := (ν.measurable_rnDeriv μ).ennreal_toReal
  have hi : Integrable ρ μ := Measure.integrable_toReal_rnDeriv
  have hd : μ.withDensity (fun u ↦ ENNReal.ofReal (ρ u)) = ν := by
    refine (withDensity_congr_ae ?_).trans (ν.withDensity_rnDeriv_eq μ ha)
    filter_upwards [ν.rnDeriv_lt_top μ] with u hu using ENNReal.ofReal_toReal hu.ne
  obtain ⟨x, hx⟩ := R.exists_packetWeight hE (fun t i ↦ ρ (f i t))
    (fun i ↦ hm.comp (hf i)) (fun i ↦
      (integrable_finsetSum_measure.mp hi i (Finset.mem_univ _)).comp_measurable (hf i))
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ _ hij ↦ congrArg ρ hij)
  refine ⟨x, ?_⟩
  ext s hs
  rw [← hd, withDensity_apply _ hs, packetMeasure, sum_apply]
  unfold μ
  rw [← Measure.sum_fintype, Measure.restrict_sum _ hs, Measure.sum_fintype,
    lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_map (hf i) hs, lintegral_map hm.ennreal_ofReal (hf i)]
  change (Measure.map (f i) _) s = _
  rw [Measure.map_apply (hf i) hs, withDensity_apply _ (hf i hs)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hx] with t ht using congrArg ENNReal.ofReal (congrFun ht i)

/-- The probability laws are precisely the laws of unit vectors in this class. -/
theorem exists_unit_packet_iff (hE : IsOrderedBlochSpectrum A E)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∃ x : R.space, ‖x‖ = 1 ∧ R.packetMeasure E x = ν) ↔ ν ≪ blochEnergyMeasure E := by
  refine ⟨fun ⟨x, _, hx⟩ ↦ (R.exists_packetMeasure_iff hE ν).mp ⟨x, hx⟩, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := (R.exists_packetMeasure_iff hE ν).mpr h
  refine ⟨x, ?_, hx⟩
  have hn := R.packetMeasure_univ hE x
  rw [hx, measure_univ] at hn
  have h' := congrArg ENNReal.toReal hn
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (sq_nonneg _)] at h'
  nlinarith [norm_nonneg x]

end LGT.OneParticleBand
