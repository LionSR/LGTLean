/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AtomicOrbit
import LGTLean.Reduction.PacketCell

/-!
# The dimension needed to approximate the orbit of a packet

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`. Here `F = A ∘ physicalMomentum`, with
`t ∈ 𝕋^D` read as a momentum in `[0, 2π)^D`, and `IsOrderedBlochSpectrum A E` says that the
continuous functions `E k 0 ≥ E k 1 ≥ …` list the eigenvalues of `A k` with their multiplicities.

`H.orbitDimension x T ε` is the least dimension of a fixed subspace that contains, up to an error
`ε`, every vector `H t x` with `0 ≤ t ≤ T`. For a packet `x` with the energy distribution
`μ = R.packetMeasure E x` and every `ε > 0`, this file proves

    lim_{T → ∞} H.orbitDimension x T ε / T = energyWidth μ ε² / (2π),

where `energyWidth μ η` is the infimum of the lengths of the sets that leave less than the mass `η`
outside. If the matrix is holomorphic in the momenta, the limit is zero exactly if
`‖x‖² - limsup_t |⟪x, H t x⟫| ≤ ε²`, and then one space of finite dimension suffices for all times.
Its dimension is at most the number of flat energies, the energies that are eigenvalues at every
momentum.

## Main results

* `LGT.OneParticleBand.tendsto_orbitDimension`: the limit.
* `LGT.OneParticleBand.tendsto_orbitDimension_zero_iff`: the criterion for the limit zero.
* `LGT.OneParticleBand.exists_fixed_span`: one space for all times.
* `LGT.OneParticleBand.exists_cellPackets_positive_rate`: packets with a positive limit.
-/

open Filter ManyBody ManyBody.UnitaryFlow Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal Real

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ} [CompleteSpace K]

/-- **The growth rate of the orbit dimension.** For every packet `x` and every `ε > 0`,
`H.orbitDimension x T ε / T` tends to `energyWidth μ ε² / (2π)`, with `μ` the energy distribution of
`x`. The approximating spaces may be any subspaces of `K`, and levels may cross. -/
theorem tendsto_orbitDimension (hE : IsOrderedBlochSpectrum A E) (x : R.space)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ ↦ (H.orbitDimension (x : K) T ε : ℝ) / T) atTop
      (𝓝 (energyWidth (R.packetMeasure E x) (ε ^ 2) / (2 * π))) := by
  have := R.isFiniteMeasure_packetMeasure hE x
  exact tendsto_orbitDimension_of_energyLaw (fun t ↦ (R.charFun_packetMeasure hE x t).symm) hε

variable {B : (Fin D → ℂ) → Matrix Q Q ℂ}
  (S : OneParticleBand H M s e δ γ c C
    ((fun k : Fin D → ℝ ↦ B fun j ↦ k j) ∘ physicalMomentum))
  (hE : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ B fun j ↦ k j) E)
  (hB : ∀ i j, DifferentiableOn ℂ (fun k ↦ B k i j) (momentumStrip (1 / 16)))

include hB hE

/-- For a holomorphic dispersion matrix the rate of growth of the orbit dimension is zero if and
only if `‖x‖² - limsup_t |⟪x, H t x⟫| ≤ ε²`. -/
theorem tendsto_orbitDimension_zero_iff (x : S.space) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ ↦ (H.orbitDimension (x : K) T ε : ℝ) / T) atTop (𝓝 0) ↔
      ‖x‖ ^ 2 - limsup (fun t : ℝ ↦ ‖⟪(x : K), H t x⟫_ℂ‖) atTop ≤ ε ^ 2 := by
  have := S.isFiniteMeasure_packetMeasure hE x
  rw [tendsto_orbitDimension_zero_iff_of_restrict
    (fun t ↦ (S.charFun_packetMeasure hE x t).symm) hε hE.finite_flatEnergies.measurableSet
    (hE.finite_flatEnergies.measure_zero _) (S.packetMeasure_restrict_absolutelyContinuous hE hB x),
    measureReal_compl hE.finite_flatEnergies.measurableSet, S.limsup_norm_survival hE hB,
    Measure.real_def, S.packetMeasure_univ hE, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- If the rate of growth of the orbit dimension at the error `ε` is zero, there is a subspace `V`,
of dimension at most the number of distinct flat energies, whose distance from `H t x` is at most
`ε` for every real `t`. -/
theorem exists_fixed_span (x : S.space) {ε : ℝ} (hε : 0 < ε)
    (h : Tendsto (fun T : ℝ ↦ (H.orbitDimension (x : K) T ε : ℝ) / T) atTop (𝓝 0)) :
    ∃ V : Submodule ℂ K, FiniteDimensional ℂ V ∧
      Module.finrank ℂ V ≤ (flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j)).ncard ∧
      ∀ t : ℝ, ∃ z ∈ V, ‖H t x - z‖ ≤ ε := by
  have := S.isFiniteMeasure_packetMeasure hE x
  exact fixed_span_of_tendsto_orbitDimension_zero (fun t ↦ (S.charFun_packetMeasure hE x t).symm)
    hε hE.finite_flatEnergies (S.packetMeasure_restrict_absolutelyContinuous hE hB x) h

/-- Let `k = hE.flatCount` be the number of flat levels counted with their common multiplicities. At
least `card Q - k` of the orthonormal packets `S.cellPacket q` of one cell have a positive rate of
growth for every `ε > 0` with `ε² (k + 1) < 1`; the set of these packets does not depend on `ε`. -/
theorem exists_cellPackets_positive_rate :
    ∃ J : Finset Q, Fintype.card Q - hE.flatCount ≤ J.card ∧
      ∀ q ∈ J, ∀ ε : ℝ, 0 < ε → ε ^ 2 * (hE.flatCount + 1 : ℝ) < 1 →
        ∃ v : ℝ, 0 < v ∧
          Tendsto (fun T : ℝ ↦ (H.orbitDimension (S.cellPacket q : K) T ε : ℝ) / T)
            atTop (𝓝 v) := by
  classical
  let k := hE.flatCount
  let r (q : Q) := limsup
    (fun t : ℝ ↦ ‖⟪(S.cellPacket q : K), H t (S.cellPacket q)⟫_ℂ‖) atTop
  have hr (q : Q) : 0 ≤ r q := by
    unfold r
    rw [S.limsup_norm_survival hE hB]
    exact measureReal_nonneg
  have ht : ∑ q, r q = k := S.sum_limsup_norm_survival hE hB
  let A := Finset.univ.filter fun q ↦ (k : ℝ) < r q * (k + 1)
  have hc : A.card ≤ k := by
    by_contra! h
    have hu : ∑ _q ∈ A, (k : ℝ) < ∑ q ∈ A, r q * (k + 1) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
        (fun _ hq ↦ (Finset.mem_filter.mp hq).2)
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hu
    have hl := Finset.sum_le_sum_of_subset_of_nonneg (f := r) (Finset.subset_univ A)
      (fun q _ _ ↦ hr q)
    rw [ht] at hl
    have ha : (k : ℝ) + 1 ≤ A.card := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ (k : ℝ) + 1 by positivity),
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨Finset.univ \ A, ?_, fun q hq ε hε he ↦ ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    exact Nat.sub_le_sub_left hc _
  · have hl : r q * (k + 1) ≤ k := le_of_not_gt fun h ↦
      (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hlim := S.tendsto_orbitDimension hE (S.cellPacket q) hε
    refine ⟨_, ?_, hlim⟩
    refine lt_of_le_of_ne (div_nonneg (energyWidth_nonneg _ _) (by positivity)) ?_
    intro hz
    rw [← hz] at hlim
    have hh := (S.tendsto_orbitDimension_zero_iff hE hB (S.cellPacket q) hε).mp hlim
    rw [S.norm_cellPacket, one_pow] at hh
    change 1 - r q ≤ ε ^ 2 at hh
    change ε ^ 2 * (k + 1 : ℝ) < 1 at he
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (k : ℝ) + 1 by positivity)]

end LGT.OneParticleBand
