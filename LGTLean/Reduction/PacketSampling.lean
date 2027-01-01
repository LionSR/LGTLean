/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitRate
import LGTLean.Reduction.PacketEdge

/-!
# Sampling a packet in a continuous band

A continuous edge supplies a packet of any prescribed width inside the
edge interval. Its spectral law, its orthogonal samples and the dimension
needed to approximate its orbit all refer to the same vector.
-/

open Filter ManyBody ManyBody.UnitaryFlow Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace Real

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
  {A : (Fin D → ℝ) → Matrix Q Q ℂ}

/-- Each subinterval supports a unit vector with uniform
energy distribution. Equal time steps give orthonormal states, and the
least dimension for approximation at all intermediate times has the
indicated asymptotic for every fixed error between zero and one. -/
def HasIntervalSamples (S : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
    (E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ) (l u : ℝ) : Prop :=
  l < u ∧ ∀ a w : ℝ, l ≤ a → 0 < w → a + w ≤ u →
    ∃ x : S.space, ‖x‖ = 1 ∧ S.packetMeasure E x = intervalLaw a w ∧
      Orthonormal ℂ (fun n : ℤ ↦ H (n * (2 * π / w)) (x : K)) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun T : ℝ ↦ (H.orbitDimension (x : K) T ε : ℝ) / T) atTop
          (𝓝 ((1 - ε ^ 2) * w / (2 * π)))

/-- The uniform law determines both conclusions independently of the
choice of vector with that law. -/
theorem isIntervalPacket_iff [CompleteSpace K]
    (S : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
    (hE : IsOrderedBlochSpectrum A E) (x : S.space) {a w : ℝ} (hw : 0 < w) :
    H.IsIntervalPacket (x : K) a w ↔ S.packetMeasure E x = intervalLaw a w := by
  have := intervalLaw_probability a hw
  rw [S.packetMeasure_eq_iff hE]
  exact ⟨fun h ↦ h.amplitude, fun h ↦ ⟨hw, h⟩⟩

theorem HasContinuousEdge.hasIntervalSamples [CompleteSpace K]
    {B : (Fin D → ℂ) → Matrix Q Q ℂ}
    {S : OneParticleBand H M s e δ γ c C
      ((fun k : Fin D → ℝ ↦ B fun j ↦ k j) ∘ physicalMomentum)}
    {hM : H.Preserves M} {l u : ℝ}
    (h : HasContinuousEdge (B := B) S (E := E) hM l u)
    (hE : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ B fun j ↦ k j) E) :
    S.HasIntervalSamples E l u := by
  refine ⟨h.lt, ?_⟩
  intro a w ha hw hu
  have := intervalLaw_probability a hw
  have hν : ∀ᵐ z ∂intervalLaw a w, z ∈ Ico l u :=
    (ae_intervalLaw a w).mono fun _ hz ↦ ⟨ha.trans hz.1, hz.2.trans_le hu⟩
  obtain ⟨x, hx, ht⟩ := (h.distribution _ hν).mpr (intervalLaw_absolutelyContinuous a w)
  have hp : H.IsIntervalPacket (x : K) a w := ⟨hw, ht⟩
  exact ⟨x, hx, (S.isIntervalPacket_iff hE x hw).mp hp, hp.orthonormal,
    fun _ hε hε' ↦ hp.tendsto_orbitDimension hε hε'⟩

end LGT.OneParticleBand
