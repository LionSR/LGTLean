/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProbeWeights
import LGTLean.Reduction.PacketCell

/-!
# Comparing the local spectral measures with the density of states

Sum the energy distributions of the projected local excitations of one
cell. This measure is comparable on every energy set to the sum from
the orthonormal cell, which is the density of states per unit momentum
volume. The two comparison constants are the original Riesz bounds.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal lp

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

/-- A pointwise comparison of level weights passes to the energy laws
of the two families. -/
theorem sum_packetMeasure_le (hE : IsOrderedBlochSpectrum A E)
    {X Y : Q → R.space} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, ∀ᵐ t ∂momentumMeasure D, a * ∑ q, R.packetWeight E (X q) t i ≤
      b * ∑ q, R.packetWeight E (Y q) t i) :
    ENNReal.ofReal a • ∑ q, R.packetMeasure E (X q) ≤
      ENNReal.ofReal b • ∑ q, R.packetMeasure E (Y q) := by
  apply Measure.le_iff.mpr
  intro s hs
  simp only [smul_apply, sum_apply, packetMeasure, smul_eq_mul]
  conv_lhs => rw [Finset.sum_comm, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : Measurable (fun t ↦ E (physicalMomentum t) i) :=
    ((continuous_apply i).comp hE.continuous).measurable.comp measurable_physicalMomentum
  simp only [Measure.map_apply hi hs, withDensity_apply _ (hi hs)]
  rw [← lintegral_finsetSum' _ (fun q _ ↦
    (R.aemeasurable_packetWeight hE (X q) i).ennreal_ofReal.restrict),
    ← lintegral_finsetSum' _ (fun q _ ↦
    (R.aemeasurable_packetWeight hE (Y q) i).ennreal_ofReal.restrict),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal b) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [h i] with t ht
  simpa only [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
    ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ R.packetWeight_nonneg (X q) t i),
    ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ R.packetWeight_nonneg (Y q) t i)]
    using ENNReal.ofReal_le_ofReal ht

/-- All Borel energy sets obey the original two frame bounds. In particular
a set invisible to the whole projected cell is null for every band packet. -/
theorem sum_probePacket_measure_bounds (hE : IsOrderedBlochSpectrum A E) :
    ENNReal.ofReal c • ∑ q, R.packetMeasure E (R.cellPacket q) ≤
        ∑ q, R.packetMeasure E (R.probePacket (0, q)) ∧
    ∑ q, R.packetMeasure E (R.probePacket (0, q)) ≤
        ENNReal.ofReal C • ∑ q, R.packetMeasure E (R.cellPacket q) := by
  constructor
  · have h := R.sum_packetMeasure_le hE (X := R.cellPacket)
      (Y := fun q ↦ R.probePacket (0, q)) R.frame.lower_pos.le zero_le_one
      (fun i ↦ by
        filter_upwards [R.sum_cellPacket_weight (E := E) i, R.sum_probePacket_weight i] with t ht hu
        simpa [ht] using hu.1)
    simpa using h
  · have h := R.sum_packetMeasure_le hE (Y := R.cellPacket)
      (X := fun q ↦ R.probePacket (0, q)) zero_le_one R.frame.upper_nonneg
      (fun i ↦ by
        filter_upwards [R.sum_cellPacket_weight (E := E) i, R.sum_probePacket_weight i] with t ht hu
        simpa [ht] using hu.2)
    simpa using h

/-- The density of states and the collection of projected local probes
have exactly the same null sets. -/
theorem blochEnergyMeasure_null_iff_probePacket (hE : IsOrderedBlochSpectrum A E) (U : Set ℝ) :
    blochEnergyMeasure E U = 0 ↔
      ∀ q, R.packetMeasure E (R.probePacket (0, q)) U = 0 := by
  refine ⟨fun h q ↦ R.packetMeasure_absolutelyContinuous hE _ h, fun h ↦ ?_⟩
  have hc := R.frame.lower_pos
  have hl := (R.sum_probePacket_measure_bounds hE).1 U
  rw [R.sum_cellPacket_measure hE, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, sum_apply,
    Finset.sum_eq_zero (fun q _ ↦ h q), nonpos_iff_eq_zero] at hl
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left
    (by positivity))).resolve_left (by positivity)

/-- The lower estimate in real masses. -/
theorem sum_probePacket_measureReal_lower (hE : IsOrderedBlochSpectrum A E) (U : Set ℝ) :
    c * ∑ q, (R.packetMeasure E (R.cellPacket q)).real U ≤
      ∑ q, (R.packetMeasure E (R.probePacket (0, q))).real U := by
  have hf (x : R.space) : R.packetMeasure E x U ≠ ∞ := by
    have := R.isFiniteMeasure_packetMeasure hE x
    exact measure_ne_top _ _
  have h := (R.sum_probePacket_measure_bounds hE).1 U
  rw [smul_apply, sum_apply, sum_apply, smul_eq_mul] at h
  have ht := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ ↦ hf _)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal R.frame.lower_pos.le,
    ENNReal.toReal_sum (fun _ _ ↦ hf _), ENNReal.toReal_sum (fun _ _ ↦ hf _)] at ht
  exact ht

end LGT.OneParticleBand
