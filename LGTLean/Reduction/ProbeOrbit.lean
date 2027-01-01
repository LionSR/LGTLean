/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitSubadditivity
import LGTLean.Reduction.PacketOrbit
import LGTLean.Reduction.ProbeCoordinates

/-!
# From a band to the original local excitation

Projection onto the band is a contraction at all times. A lower bound
for the trajectory of a projected excitation therefore applies to the
original local excitation even when its spectrum outside the band is
unknown.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal lp

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ} [CompleteSpace K]

/-- Every translate in time of a band vector still lies in the band. -/
theorem flow_mem_space (t : ℝ) (x : K) (hx : x ∈ R.space) : H t x ∈ R.space := by
  have : CompleteSpace R.space := R.frame.isolated.closed.completeSpace_coe
  have he := boundedPropagator_eq (H := H) R.space.subtypeL R.energy R.graph t ⟨x, hx⟩
  exact he ▸ (boundedPropagator R.energy t ⟨x, hx⟩).property

/-- A single contraction takes the entire original trajectory to its
band component. -/
theorem exists_probeProjection :
    ∃ P : K →L[ℂ] K, ‖P‖ ≤ 1 ∧ ∀ j t, P (H t (s j)) = H t (R.projection j) := by
  have : CompleteSpace R.space := R.frame.isolated.closed.completeSpace_coe
  refine ⟨R.space.starProjection, R.space.starProjection_norm_le, fun j t ↦ ?_⟩
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (R.flow_mem_space t _ (R.frame.mem j))
  intro y hy
  rw [← map_sub, H.inner_apply_left]
  exact (Submodule.mem_orthogonal' _ _).mp (R.frame.orthogonal j) _ (R.flow_mem_space _ y hy)

/-- The physical spectral width of the band component bounds the full
rate from below, with the original absolute error tolerance. -/
theorem probe_width_le_orbitRate (hE : IsOrderedBlochSpectrum A E)
    (j : (Fin D → ℤ) × Q) {ε : ℝ} (hε : 0 < ε) :
    UnitaryFlow.energyWidth (R.packetMeasure E (R.probePacket j)) (ε ^ 2) / (2 * Real.pi) ≤
      H.orbitRate (s j) ε := by
  obtain ⟨P, hp, hP⟩ := R.exists_probeProjection
  have he := tendsto_nhds_unique (H.tendsto_orbitRate (R.projection j) hε)
    (R.tendsto_orbitDimension hE (R.probePacket j) hε)
  rw [← he]
  exact UnitaryFlow.orbitRate_le_of_contraction hε P hp (hP j)

end LGT.OneParticleBand
