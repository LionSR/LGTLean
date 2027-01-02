/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketReturn

/-!
# The density of states from the packets of one cell

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`. Here `F = A ∘ physicalMomentum`, with
`t ∈ 𝕋^D` read as a momentum in `[0, 2π)^D`, and `IsOrderedBlochSpectrum A E` says that the
continuous functions `E k 0 ≥ E k 1 ≥ …` list the eigenvalues of `A k` with their multiplicities.

The packets `R.cellPacket q`, `q ∈ Q`, are the vectors with constant Fourier transform `e_q`; their
translates are an orthonormal basis of `R.space`. With `μ_x = R.packetMeasure E x` the energy
distribution of a packet, and `blochEnergyMeasure E` the sum over the levels of the images of the
Lebesgue measure on `[0, 2π]^D`, the file proves

    ∑_q μ_{cellPacket q} = (2π)^{-D} blochEnergyMeasure E.

So a set of energies is null for `blochEnergyMeasure E` exactly if it is null for all packets. For a
holomorphic matrix the sum `∑_q limsup_t |⟪x_q, H t x_q⟫|`, `x_q = cellPacket q`, is the number of
flat levels `hE.flatCount`: the energies that are eigenvalues at every momentum, counted with their
least multiplicity.

## Main results

* `LGT.OneParticleBand.sum_cellPacket_measure`.
* `LGT.OneParticleBand.blochEnergyMeasure_null_iff`.
* `LGT.OneParticleBand.sum_limsup_norm_survival`.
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

/-- The energy distributions of the orthonormal packets of one cell add up to the density of states
`(2π)^{-D} blochEnergyMeasure E`. -/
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

/-- A set of energies has density of states zero if and only if it has probability zero in every
packet. -/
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
/-- For a holomorphic matrix, `∑_q limsup_t |⟪x_q, H t x_q⟫|` over the orthonormal packets of one
cell is the integer `hE.flatCount`, the number of the flat energies counted with their least
multiplicity over the momenta. -/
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
