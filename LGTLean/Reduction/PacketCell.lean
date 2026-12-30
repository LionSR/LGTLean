/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketReturn

/-!
# Recovering the density of states from one orthonormal cell

The sum of the packet measures of the internal states of one cell
gives the density of states divided by the volume of the momentum
cube. Consequently the density of states has a null set exactly
when every packet has that null set.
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

/-- Sum the packet measures over one cell. Each level contributes its
full momentum measure, with all multiplicities retained. -/
theorem sum_cellPacket_measure (hE : IsOrderedBlochSpectrum A E) :
    ∑ q, R.packetMeasure E (R.cellPacket q) =
      ENNReal.ofReal ((2 * Real.pi) ^ D)⁻¹ • blochEnergyMeasure E := by
  ext s hs
  rw [sum_apply, smul_apply, blochEnergyMeasure, sum_apply, Finset.smul_sum]
  simp only [packetMeasure, sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f := fun t ↦ E (physicalMomentum t) i
  have hm : Measurable (fun k ↦ E k i) := ((continuous_apply i).comp hE.continuous).measurable
  have hf : Measurable f := hm.comp measurable_physicalMomentum
  have he : (momentumMeasure D).map f =
      ENNReal.ofReal ((2 * Real.pi) ^ D)⁻¹ • blochLevelMeasure (fun k ↦ E k i) := by
    change (momentumMeasure D).map ((fun k ↦ E k i) ∘ physicalMomentum) = _
    rw [← Measure.map_map hm measurable_physicalMomentum, map_physicalMomentum,
      Measure.map_smul _ hm.aemeasurable]
    rfl
  rw [← smul_apply, ← he, Measure.map_apply hf hs]
  simp only [show (fun t ↦ E (physicalMomentum t) i) = f from rfl, Measure.map_apply hf hs,
    withDensity_apply _ (hf hs)]
  rw [← lintegral_finsetSum' _ (fun q _ ↦
    (R.aemeasurable_packetWeight hE (R.cellPacket q) i).ennreal_ofReal.restrict)]
  refine Eq.trans (lintegral_congr_ae (g := fun _ ↦ 1) ?_) (by simp)
  filter_upwards [ae_restrict_of_ae (R.sum_cellPacket_weight (E := E) i)] with t ht
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ R.packetWeight_nonneg _ _ _), ht,
    ENNReal.ofReal_one]

/-- A set of energies is null for all packets if and only if it is
null for the density of states. It suffices to test one cell. -/
theorem blochEnergyMeasure_null_iff (hE : IsOrderedBlochSpectrum A E) (s : Set ℝ) :
    blochEnergyMeasure E s = 0 ↔ ∀ x : R.space, R.packetMeasure E x s = 0 := by
  refine ⟨fun h x ↦ R.packetMeasure_absolutelyContinuous hE x h, fun h ↦ ?_⟩
  apply Measure.absolutelyContinuous_smul
    (show ENNReal.ofReal ((2 * Real.pi) ^ D)⁻¹ ≠ 0 from by positivity)
  rw [← R.sum_cellPacket_measure hE, sum_apply]
  exact Finset.sum_eq_zero fun q _ ↦ h _

variable {B : (Fin D → ℂ) → Matrix Q Q ℂ}
  (S : OneParticleBand H M s e δ γ c C
    ((fun k : Fin D → ℝ ↦ B fun j ↦ k j) ∘ physicalMomentum))
  (hE : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ B fun j ↦ k j) E)
  (hB : ∀ i j, DifferentiableOn ℂ (fun k ↦ B k i j) (momentumStrip (1 / 16)))
  [CompleteSpace K]

include hB in
/-- The sum of the recurring amplitudes of one orthonormal cell is
an integer. It counts the common energy levels with their minimum
multiplicities over the momentum cube for periodic dispersions. -/
theorem sum_limsup_norm_survival :
    ∑ q, limsup (fun u : ℝ ↦ ‖⟪(S.cellPacket q : K), H u (S.cellPacket q)⟫_ℂ‖) atTop =
      (hE.flatCount : ℝ) := by
  let Z := flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j)
  have he : (blochEnergyMeasure E).real Z = hE.flatCount * (2 * Real.pi) ^ D :=
    (hE.limsup_norm_charFun hB Measure.AbsolutelyContinuous.rfl).symm.trans
      (hE.limsup_norm_bloch_return hB)
  have h := congrArg (fun μ : Measure ℝ ↦ μ.real Z) (S.sum_cellPacket_measure hE)
  simp only [Measure.real_def, sum_apply, smul_apply, smul_eq_mul] at h
  have hf (q : Q) : S.packetMeasure E (S.cellPacket q) Z ≠ ∞ := by
    have := S.isFiniteMeasure_packetMeasure hE (S.cellPacket q)
    exact measure_ne_top _ _
  rw [ENNReal.toReal_sum (fun q _ ↦ hf q), ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by positivity), ← Measure.real_def, he] at h
  simp_rw [S.limsup_norm_survival hE hB, Measure.real_def]
  refine h.trans ?_
  have hp : 0 < (2 * Real.pi) ^ D := by positivity
  field_simp

end LGT.OneParticleBand
