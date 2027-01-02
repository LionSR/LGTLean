/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitSubadditivity
import LGTLean.Reduction.PacketOrbit
import LGTLean.Reduction.ProbeCoordinates

/-!
# The orbit of a vector and of its projection onto a band

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`. Here `F = A ∘ physicalMomentum`, with
`t ∈ 𝕋^D` read as a momentum in `[0, 2π)^D`, and `IsOrderedBlochSpectrum A E` says that the
continuous functions `E k 0 ≥ E k 1 ≥ …` list the eigenvalues of `A k` with their multiplicities.

The vector `s j ∈ K` need not lie in the band; `R.projection j` is its orthogonal projection onto
`R.space`. The orthogonal projection onto the band is a contraction that commutes with `H t` on
`s j`, so the dimension needed to approximate the orbit of `s j` is at least that for its
projection. With `μ` the energy distribution of the projection and `energyWidth μ η` the infimum of
the lengths of the sets that leave less than the mass `η` outside, this gives

    energyWidth μ ε² / (2π) ≤ H.orbitRate (s j) ε,

where `H.orbitRate x ε` is the infimum over `T > 0` of `1/T` times the least dimension of a subspace
within `ε` of `H t x` for `0 ≤ t ≤ T`.

## Main results

* `LGT.OneParticleBand.exists_probeProjection`, `LGT.OneParticleBand.probe_width_le_orbitRate`.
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

/-- The band is invariant under the unitary group `H`. -/
theorem flow_mem_space (t : ℝ) (x : K) (hx : x ∈ R.space) : H t x ∈ R.space := by
  have : CompleteSpace R.space := R.frame.isolated.closed.completeSpace_coe
  have he := boundedPropagator_eq (H := H) R.space.subtypeL R.energy R.graph t ⟨x, hx⟩
  exact he ▸ (boundedPropagator R.energy t ⟨x, hx⟩).property

/-- There is an operator `P` of norm at most one that maps `H t (s j)` to `H t (R.projection j)` for
all `j` and `t`. -/
theorem exists_probeProjection :
    ∃ P : K →L[ℂ] K, ‖P‖ ≤ 1 ∧ ∀ j t, P (H t (s j)) = H t (R.projection j) := by
  have : CompleteSpace R.space := R.frame.isolated.closed.completeSpace_coe
  refine ⟨R.space.starProjection, R.space.starProjection_norm_le, fun j t ↦ ?_⟩
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (R.flow_mem_space t _ (R.frame.mem j))
  intro y hy
  rw [← map_sub, H.inner_apply_left]
  exact (Submodule.mem_orthogonal' _ _).mp (R.frame.orthogonal j) _ (R.flow_mem_space _ y hy)

/-- For the vector `s j` and the error `ε > 0`, the rate `H.orbitRate (s j) ε` is at least
`energyWidth μ ε² / (2π)`, with `μ` the energy distribution of the projection of `s j` onto the
band. -/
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
