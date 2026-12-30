/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketCell
import LGTLean.Reduction.PacketEigenstate

/-!
# Packet laws of a single analytic band

Collect the spectral and dynamical conclusions for one fixed
representation and its ordered spectrum. The four conclusions
can then be carried together in existence theorems for the model.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
variable {B : (Fin D → ℂ) → Matrix Q Q ℂ}
  (S : OneParticleBand H M s e δ γ c C
    ((fun k : Fin D → ℝ ↦ B fun j ↦ k j) ∘ physicalMomentum))
  (hE : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ B fun j ↦ k j) E)
  (hB : ∀ i j, DifferentiableOn ℂ (fun k ↦ B k i j) (momentumStrip (1 / 16)))

/-- The spectral distributions, exceptional energies and recurrences
of one and the same isolated band. -/
structure HasPacketLaws (hM : H.Preserves M) : Prop where
  distribution (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∃ x : S.space, ‖x‖ = 1 ∧ ∀ u, ⟪(x : K), H u x⟫_ℂ = charFun ν (-u)) ↔
      ν ≪ blochEnergyMeasure E
  eigenstate (z : ℝ) (hz : |z - e| < γ) :
    (∃ x : M, ‖x‖ = 1 ∧ (x, (z : ℂ) • x) ∈ (H.restrict hM).generator.graph) ↔
      z ∈ flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j)
  survival (x : S.space) :
    limsup (fun u : ℝ ↦ ‖⟪(x : K), H u x⟫_ℂ‖) atTop =
      (S.packetMeasure E x).real (flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j))
  cell : ∑ q, limsup (fun u : ℝ ↦ ‖⟪(S.cellPacket q : K), H u (S.cellPacket q)⟫_ℂ‖) atTop =
    (hE.flatCount : ℝ)

include hB in
theorem hasPacketLaws [CompleteSpace K] (hM : H.Preserves M) : HasPacketLaws S hE hM :=
  ⟨fun ν _ ↦ S.exists_survival_iff hE ν, S.exists_sector_eigenstate_iff_flat hE hB hM,
    S.limsup_norm_survival hE hB, S.sum_limsup_norm_survival hE hB⟩

end LGT.OneParticleBand
