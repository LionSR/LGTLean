/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitRate
import LGTLean.Reduction.PacketEdge

/-!
# Packets with a uniform energy distribution

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`. Here `F = A ∘ physicalMomentum`, with
`t ∈ 𝕋^D` read as a momentum in `[0, 2π)^D`, and `IsOrderedBlochSpectrum A E` says that the
continuous functions `E k 0 ≥ E k 1 ≥ …` list the eigenvalues of `A k` with their multiplicities.

Suppose that the absolutely continuous probability measures on `[l, u)` are energy distributions of
unit vectors of the band (`HasContinuousEdge`, `LGTLean/Reduction/PacketEdge.lean`). For every
interval `(a, a + w]` in `[l, u]` there is then a unit vector `x` whose energy is uniformly
distributed in it. For such a vector

* the vectors `H (2π n / w) x`, `n ∈ ℤ`, are orthonormal;
* for `0 < ε < 1` the least dimension of a fixed subspace within `ε` of `H t x` for `0 ≤ t ≤ T`
  (`H.orbitDimension x T ε`), divided by `T`, tends to `(1 - ε²) w / (2π)`.

Both follow from the energy distribution alone.

## Main definitions

* `LGT.OneParticleBand.HasIntervalSamples`.

## Main results

* `LGT.OneParticleBand.HasContinuousEdge.hasIntervalSamples`,
  `LGT.OneParticleBand.isIntervalPacket_iff`.
-/

open Filter ManyBody ManyBody.UnitaryFlow Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace Real

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
  {A : (Fin D → ℝ) → Matrix Q Q ℂ}

/-- For every interval `(a, a + w] ⊆ [l, u]`, `w > 0`, the band contains a unit vector `x` with the
uniform energy distribution on it, such that the vectors `H (2π n / w) x`, `n ∈ ℤ`, are orthonormal
and `H.orbitDimension x T ε / T → (1 - ε²) w / (2π)` for `0 < ε < 1`. -/
def HasIntervalSamples (S : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
    (E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ) (l u : ℝ) : Prop :=
  l < u ∧ ∀ a w : ℝ, l ≤ a → 0 < w → a + w ≤ u →
    ∃ x : S.space, ‖x‖ = 1 ∧ S.packetMeasure E x = intervalLaw a w ∧
      Orthonormal ℂ (fun n : ℤ ↦ H (n * (2 * π / w)) (x : K)) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun T : ℝ ↦ (H.orbitDimension (x : K) T ε : ℝ) / T) atTop
          (𝓝 ((1 - ε ^ 2) * w / (2 * π)))

/-- A packet `x` has `⟪x, H t x⟫ = ∫ e^{-itz} dν(z)` with the uniform distribution `ν` on
`(a, a + w]` if and only if `ν` is its energy distribution. -/
theorem isIntervalPacket_iff [CompleteSpace K]
    (S : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
    (hE : IsOrderedBlochSpectrum A E) (x : S.space) {a w : ℝ} (hw : 0 < w) :
    H.IsIntervalPacket (x : K) a w ↔ S.packetMeasure E x = intervalLaw a w := by
  have := intervalLaw_probability a hw
  rw [S.packetMeasure_eq_iff hE]
  exact ⟨fun h ↦ h.amplitude, fun h ↦ ⟨hw, h⟩⟩

/-- A band with a continuous edge on `[l, u)` contains packets with the uniform energy distribution
on every subinterval, with the properties of `HasIntervalSamples`. -/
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
