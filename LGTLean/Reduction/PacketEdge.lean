/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketLaws
import LGTLean.Reduction.BlochEdgeMeasure
import LGTLean.Reduction.BlochNullSets

/-!
# The continuous spectrum at the lower edge of a band

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`. Here `F = A ∘ physicalMomentum`, with
`t ∈ 𝕋^D` read as a momentum in `[0, 2π)^D`, and `IsOrderedBlochSpectrum A E` says that the
continuous functions `E k 0 ≥ E k 1 ≥ …` list the eigenvalues of `A k` with their multiplicities.

Let `F` be the restriction to real momenta of a family holomorphic in the strip
`momentumStrip (1/16)`, and let `[l, u)` be an interval within `γ` of `e` on which the density of
states `blochEnergyMeasure E` and the Lebesgue measure have the same null sets, with an absolutely
continuous density of states below `u`. This file proves:

* a probability measure on `[l, u)` is the energy distribution of a unit vector of the band if and
  only if it is absolutely continuous;
* `⟪x, H t x⟫ → 0` as `t → ∞` for every `x` of the band with energies below `u`;
* the sector `M` has no eigenvalue in `[l, u)`.

## Main definitions

* `LGT.OneParticleBand.HasContinuousEdge`.

## Main results

* `LGT.OneParticleBand.hasContinuousEdge`.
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

/-- The spectrum in `[l, u)` is purely absolutely continuous: every absolutely continuous
probability measure on `[l, u)`, and no other, is the energy distribution of a unit vector of the
band, the return amplitudes of the vectors with energies below `u` decay, and the sector has no
eigenvalue in `[l, u)`. -/
structure HasContinuousEdge (hM : H.Preserves M) (l u : ℝ) : Prop where
  /-- The interval is not empty. -/
  lt : l < u
  /-- A probability measure `ν` on `[l, u)` is the energy distribution of a unit vector of the band,
  `⟪x, H t x⟫ = ∫ e^{-itz} dν(z)`, if and only if it is absolutely continuous. -/
  distribution (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ z ∂ν, z ∈ Ico l u) :
    (∃ x : S.space, ‖x‖ = 1 ∧ ∀ t, ⟪(x : K), H t x⟫_ℂ = charFun ν (-t)) ↔ ν ≪ volume
  /-- If the energies of `x` are below `u` almost surely, `⟪x, H t x⟫ → 0` as `t → ∞`. -/
  decay (x : S.space) (hx : ∀ᵐ z ∂S.packetMeasure E x, z < u) :
    Tendsto (fun t : ℝ ↦ ⟪(x : K), H t x⟫_ℂ) atTop (𝓝 0)
  /-- No number in `[l, u)` is an eigenvalue of the generator in the sector `M`. -/
  no_eigenstate (z : ℝ) (hz : z ∈ Ico l u) :
    ¬∃ x : M, ‖x‖ = 1 ∧ (x, (z : ℂ) • x) ∈ (H.restrict hM).generator.graph

include hE hB in
/-- Let `[l, u)` lie within `γ` of `e`. If the Lebesgue measure on `[l, u]` is absolutely continuous
with respect to the density of states, and the density of states below `u` with respect to the
Lebesgue measure, then the band of a holomorphic matrix has a continuous edge on `[l, u)`. -/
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
