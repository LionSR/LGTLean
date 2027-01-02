/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketCell
import LGTLean.Reduction.PacketEigenstate

/-!
# The energy distributions, eigenstates and return amplitudes of a band

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`.

Let `F` be the restriction to real momenta of a family of matrices holomorphic in the strip
`momentumStrip (1/16)`, with the levels `E`. The flat energies are the numbers that are eigenvalues
at every real momentum. The structure `HasPacketLaws` collects four statements for this band, and
`hasPacketLaws` proves them from `LGTLean/Reduction/PacketEigenstate.lean`,
`LGTLean/Reduction/PacketReturn.lean` and `LGTLean/Reduction/PacketCell.lean`:

* the energy distributions of the unit vectors of the band are the probability measures that are
  absolutely continuous with respect to the density of states `blochEnergyMeasure E`;
* the eigenvalues in the sector `M` within `γ` of `e` are the flat energies;
* `limsup_t |⟪x, H t x⟫|` is the mass of the flat energies in the energy distribution of `x`;
* the sum of these numbers over the orthonormal packets of one cell is the number of flat levels.

## Main definitions

* `LGT.OneParticleBand.HasPacketLaws`.

## Main results

* `LGT.OneParticleBand.hasPacketLaws`.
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

/-- The energy distributions, the eigenvalues and the long-time limits of the return amplitudes of
the vectors of a band, in terms of the density of states `blochEnergyMeasure E` and of the flat
energies. -/
structure HasPacketLaws (hM : H.Preserves M) : Prop where
  /-- A probability measure `ν` is the energy distribution of a unit vector of the band,
  `⟪x, H u x⟫ = ∫ e^{-iuz} dν(z)`, if and only if it is absolutely continuous with respect to the
  density of states. -/
  distribution (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∃ x : S.space, ‖x‖ = 1 ∧ ∀ u, ⟪(x : K), H u x⟫_ℂ = charFun ν (-u)) ↔
      ν ≪ blochEnergyMeasure E
  /-- A number `z` with `|z - e| < γ` is an eigenvalue of the generator in the sector `M` if and
  only if it is a flat energy. -/
  eigenstate (z : ℝ) (hz : |z - e| < γ) :
    (∃ x : M, ‖x‖ = 1 ∧ (x, (z : ℂ) • x) ∈ (H.restrict hM).generator.graph) ↔
      z ∈ flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j)
  /-- The limit superior of `|⟪x, H u x⟫|` for `u → ∞` is the mass of the flat energies in the
  energy distribution of `x`. -/
  survival (x : S.space) :
    limsup (fun u : ℝ ↦ ‖⟪(x : K), H u x⟫_ℂ‖) atTop =
      (S.packetMeasure E x).real (flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j))
  /-- The sum of these limits over the orthonormal packets of one cell is the number of flat levels
  with multiplicity. -/
  cell : ∑ q, limsup (fun u : ℝ ↦ ‖⟪(S.cellPacket q : K), H u (S.cellPacket q)⟫_ℂ‖) atTop =
    (hE.flatCount : ℝ)

include hB in
/-- The four statements hold for every band whose dispersion matrix is holomorphic in the strip
`momentumStrip (1/16)`. -/
theorem hasPacketLaws [CompleteSpace K] (hM : H.Preserves M) : HasPacketLaws S hE hM :=
  ⟨fun ν _ ↦ S.exists_survival_iff hE ν, S.exists_sector_eigenstate_iff_flat hE hB hM,
    S.limsup_norm_survival hE hB, S.sum_limsup_norm_survival hE hB⟩

end LGT.OneParticleBand
