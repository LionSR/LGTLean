/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochFullMeasure
import LGTLean.Reduction.BlochAtoms

/-!
# The null sets of the density of states of a Bloch matrix

Take a periodic matrix holomorphic on the momentum strip, with a
Lipschitz list of real ordered levels. Its density of states has the
same null sets as Lebesgue measure on the union of the spectral
intervals together with a point mass at each flat energy. This
includes crossings and intervals reduced to a point.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace LGT

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
  {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

/-- The real energies present at some momentum. -/
def blochEnergies (A : (Fin D → ℝ) → Matrix Q Q ℂ) : Set ℝ :=
  {z | ∃ k, (z : ℂ) ∈ spectrum ℂ (A k)}

/-- These energies form a compact set if the ordered list is real,
continuous and periodic. -/
theorem IsOrderedBlochSpectrum.isCompact_blochEnergies (h : IsOrderedBlochSpectrum A E)
    (hp : ∀ k (n : Fin D → ℤ), A (fun i ↦ k i + 2 * Real.pi * n i) = A k) :
    IsCompact (blochEnergies A) := by
  obtain ⟨l, u, _, _, he⟩ := h.exists_intervals hp
  have hh : blochEnergies A = ⋃ i, Icc (l i) (u i) :=
    Set.ext fun z ↦ (he z).trans mem_iUnion.symm
  rw [hh]
  exact isCompact_iUnion fun i ↦ isCompact_Icc

/-- All of the momentum measure is carried by the spectral set. -/
theorem IsOrderedBlochSpectrum.blochEnergyMeasure_inter (h : IsOrderedBlochSpectrum A E)
    (hp : ∀ k (n : Fin D → ℤ), A (fun i ↦ k i + 2 * Real.pi * n i) = A k)
    {s : Set ℝ} (hs : MeasurableSet s) :
    blochEnergyMeasure E (s ∩ blochEnergies A) = blochEnergyMeasure E s := by
  rw [blochEnergyMeasure, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : Measurable (fun k ↦ E k i) := ((continuous_apply i).comp h.continuous).measurable
  have he : (fun k ↦ E k i) ⁻¹' (s ∩ blochEnergies A) = (fun k ↦ E k i) ⁻¹' s := by
    refine Subset.antisymm (preimage_mono inter_subset_left) fun k hk ↦ ?_
    exact ⟨hk, k, (h.mem_iff k _).2 ⟨i, rfl⟩⟩
  rw [blochLevelMeasure, Measure.map_apply hm (hs.inter
    (h.isCompact_blochEnergies hp).measurableSet), he, Measure.map_apply hm hs]

/-- Every subset of the spectral set with positive Lebesgue measure
has positive density of states, even if the band has flat pieces. -/
theorem IsOrderedBlochSpectrum.absolutelyContinuous_blochEnergyMeasure
    (h : IsOrderedBlochSpectrum A E)
    (hp : ∀ k (n : Fin D → ℤ), A (fun i ↦ k i + 2 * Real.pi * n i) = A k)
    {H : ℝ≥0} (hl : ∀ i, LipschitzWith H (fun k ↦ E k i)) :
    volume.restrict (blochEnergies A) ≪ blochEnergyMeasure E := by
  obtain ⟨l, u, hlu, hr, he⟩ := h.exists_intervals hp
  refine Measure.AbsolutelyContinuous.mk fun s hs h₀ ↦ ?_
  rw [Measure.restrict_apply hs]
  rw [blochEnergyMeasure, sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ zero_le)] at h₀
  have hu (i) : volume (s ∩ Icc (l i) (u i)) = 0 := by
    obtain ⟨p, hpl⟩ := (show l i ∈ range (fun k ↦ E k i) by
      rw [hr i]; exact left_mem_Icc.2 (hlu i))
    obtain ⟨q, hqu⟩ := (show u i ∈ range (fun k ↦ E k i) by
      rw [hr i]; exact right_mem_Icc.2 (hlu i))
    have hi := absolutelyContinuous_blochLevelMeasure_of_interval (hl i)
      (fun k n ↦ congrFun (h.eq_of_charpoly_eq (congrArg Matrix.charpoly (hp k n))) i)
      p q (h₀ i (Finset.mem_univ _))
    change E p i = l i at hpl
    change E q i = u i at hqu
    rw [Measure.restrict_apply hs, hpl, hqu] at hi
    exact hi
  refine measure_mono_null (fun z hz ↦ ?_) (measure_iUnion_null hu)
  obtain ⟨i, hi⟩ := (he z).1 hz.2
  exact mem_iUnion.2 ⟨i, hz.1, hi⟩

/-- **The measure class of the Bloch density of states.** A Borel set
is null precisely when it meets the union of the spectral intervals
in a Lebesgue null set and contains no flat energy. -/
theorem IsOrderedBlochSpectrum.blochEnergyMeasure_eq_zero_iff
    {M : (Fin D → ℂ) → Matrix Q Q ℂ}
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (hp : ∀ k (n : Fin D → ℤ), M (fun i ↦ k i + 2 * Real.pi * n i) = M k)
    {H : ℝ≥0} (hl : ∀ i, LipschitzWith H (fun k ↦ E k i))
    {s : Set ℝ} (hs : MeasurableSet s) :
    blochEnergyMeasure E s = 0 ↔
      volume (s ∩ blochEnergies (fun k : Fin D → ℝ ↦ M fun i ↦ k i)) = 0 ∧
        Disjoint s (flatEnergies (fun k : Fin D → ℝ ↦ M fun i ↦ k i)) := by
  let A := fun k : Fin D → ℝ ↦ M fun i ↦ k i
  have hper (k) (n : Fin D → ℤ) : A (fun i ↦ k i + 2 * Real.pi * n i) = A k := by
    simpa [A] using hp (fun i ↦ (k i : ℂ)) n
  constructor
  · intro h₀
    have hu := h.absolutelyContinuous_blochEnergyMeasure hper hl h₀
    rw [Measure.restrict_apply hs] at hu
    refine ⟨hu, Set.disjoint_left.2 fun z hz hf ↦ ?_⟩
    exact (h.blochEnergyMeasure_singleton_pos_iff hM z).2 hf |>.ne'
      (measure_mono_null (singleton_subset_iff.2 hz) h₀)
  · rintro ⟨hv, hd⟩
    have hu := h.blochEnergyMeasure_absolutelyContinuous hM hv
    have he : (s ∩ blochEnergies A) ∩ (flatEnergies A)ᶜ = s ∩ blochEnergies A :=
      inter_eq_self_of_subset_left fun _ hz ↦ Set.disjoint_left.1 hd hz.1
    rw [Measure.restrict_apply (hs.inter (h.isCompact_blochEnergies hper).measurableSet),
      he, h.blochEnergyMeasure_inter hper hs] at hu
    exact hu

end LGT
