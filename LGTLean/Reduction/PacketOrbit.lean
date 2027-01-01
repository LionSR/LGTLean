/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AtomicOrbit
import LGTLean.Reduction.PacketCell

/-!
# Time, recurrence and the cost of representing a packet

In an analytic band there are only two possibilities at a fixed positive
accuracy. Either one space of bounded dimension suffices for all times,
or the minimum dimension grows linearly with an explicit positive rate.
The threshold can be read from the long-time return of the packet alone.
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

/-- Every packet, including at a crossing, has an exact rate computed from
the distribution of its energy. The spaces may lie in all of `K`. -/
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

/-- Sublinear growth occurs exactly when the return accounts for all the
squared norm beyond the permitted loss. -/
theorem tendsto_orbitDimension_zero_iff (x : S.space) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ ↦ (H.orbitDimension (x : K) T ε : ℝ) / T) atTop (𝓝 0) ↔
      ‖x‖ ^ 2 - limsup (fun t : ℝ ↦ ‖⟪(x : K), H t x⟫_ℂ‖) atTop ≤ ε ^ 2 := by
  have := S.isFiniteMeasure_packetMeasure hE x
  rw [tendsto_orbitDimension_zero_iff_of_restrict
    (fun t ↦ (S.charFun_packetMeasure hE x t).symm) hε hE.finite_flatEnergies.measurableSet
    (hE.finite_flatEnergies.measure_zero _) (S.packetMeasure_restrict_absolutelyContinuous hE hB x),
    measureReal_compl hE.finite_flatEnergies.measurableSet, S.limsup_norm_survival hE hB,
    Measure.real_def, S.packetMeasure_univ hE, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- A single subspace, with at most one dimension per distinct flat energy,
works on the whole real time axis whenever the asymptotic rate vanishes. -/
theorem exists_fixed_span (x : S.space) {ε : ℝ} (hε : 0 < ε)
    (h : Tendsto (fun T : ℝ ↦ (H.orbitDimension (x : K) T ε : ℝ) / T) atTop (𝓝 0)) :
    ∃ V : Submodule ℂ K, FiniteDimensional ℂ V ∧
      Module.finrank ℂ V ≤ (flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j)).ncard ∧
      ∀ t : ℝ, ∃ z ∈ V, ‖H t x - z‖ ≤ ε := by
  have := S.isFiniteMeasure_packetMeasure hE x
  exact fixed_span_of_tendsto_orbitDimension_zero (fun t ↦ (S.charFun_packetMeasure hE x t).symm)
    hε hE.finite_flatEnergies (S.packetMeasure_restrict_absolutelyContinuous hE hB x) h

/-- Let `k` be the number of flat levels counted with their common
multiplicities. At least `card Q - k` members of the orthonormal cell have
strictly positive rates for every positive squared error below `1 / (k + 1)`.
The same members work at all these accuracies. -/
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
