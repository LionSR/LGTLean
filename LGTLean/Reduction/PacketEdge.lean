/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketLaws
import LGTLean.Reduction.BlochEdgeMeasure
import LGTLean.Reduction.BlochNullSets

/-!
# Energy measurements near a simple band minimum

Given an interval on which the density of states is equivalent
to Lebesgue measure, any probability density there gives the law
of a single unit vector. Conversely the survival amplitude of
every packet confined in energy to this interval tends to zero.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace NNReal

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
variable {B : (Fin D → ℂ) → Matrix Q Q ℂ}
  (S : OneParticleBand H M s e δ γ c C
    ((fun k : Fin D → ℝ ↦ B fun j ↦ k j) ∘ physicalMomentum))
  (hE : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ B fun j ↦ k j) E)
  (hB : ∀ i j, DifferentiableOn ℂ (fun k ↦ B k i j) (momentumStrip (1 / 16)))

/-- The continuum at the lower end of a band. The laws are described
by the original flow and eigenstates are tested in the entire sector. -/
structure HasContinuousEdge (hM : H.Preserves M) (l u : ℝ) : Prop where
  lt : l < u
  distribution (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ z ∂ν, z ∈ Ico l u) :
    (∃ x : S.space, ‖x‖ = 1 ∧ ∀ t, ⟪(x : K), H t x⟫_ℂ = charFun ν (-t)) ↔ ν ≪ volume
  decay (x : S.space) (hx : ∀ᵐ z ∂S.packetMeasure E x, z < u) :
    Tendsto (fun t : ℝ ↦ ⟪(x : K), H t x⟫_ℂ) atTop (𝓝 0)
  no_eigenstate (z : ℝ) (hz : z ∈ Ico l u) :
    ¬∃ x : M, ‖x‖ = 1 ∧ (x, (z : ℂ) • x) ∈ (H.restrict hM).generator.graph

include hE hB in
theorem hasContinuousEdge [CompleteSpace K] (hM : H.Preserves M)
    {l u : ℝ} (hlt : l < u)
    (hw : ∀ z ∈ Ico l u, |z - e| < γ)
    (h₁ : volume.restrict (Icc l u) ≪ blochEnergyMeasure E)
    (h₂ : (blochEnergyMeasure E).restrict (Iio u) ≪ volume) :
    HasContinuousEdge S (E := E) hM l u := by
  have ha {ν : Measure ℝ} (hn : ∀ᵐ z ∂ν, z < u) (hν : ν ≪ blochEnergyMeasure E) : ν ≪ volume := by
    have he : ν.restrict (Iio u) = ν := Measure.restrict_eq_self_of_ae_mem hn
    exact he ▸ (hν.restrict (Iio u)).trans h₂
  refine ⟨hlt, ?_, ?_, ?_⟩
  · intro ν hν hn
    rw [S.exists_survival_iff hE]
    refine ⟨ha (hn.mono fun _ hz ↦ hz.2), fun h ↦ ?_⟩
    have he : ν.restrict (Icc l u) = ν :=
      Measure.restrict_eq_self_of_ae_mem (hn.mono fun _ hz ↦ Ico_subset_Icc_self hz)
    exact he ▸ (h.restrict (Icc l u)).trans h₁
  · intro x hx
    have := S.isFiniteMeasure_packetMeasure hE x
    have ht := tendsto_charFun_of_absolutelyContinuous
      (ha hx (S.packetMeasure_absolutelyContinuous hE x))
    simp_rw [← S.charFun_packetMeasure hE x, charFun_neg]
    simpa using ht.conj
  intro z hz
  rw [S.exists_sector_eigenstate_iff_flat hE hB hM z (hw z hz),
    ← hE.blochEnergyMeasure_singleton_pos_iff hB]
  have h₀ := h₂ (measure_singleton z)
  rw [Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr hz.2)] at h₀
  exact h₀.not_gt

end LGT.OneParticleBand
