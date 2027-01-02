/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EnergyWidth
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Approximating an energy set by finitely many intervals

A strict margin in the omitted mass permits passage to a compact subset.
Cover it by the cells of a sufficiently fine grid. The cells lie in an
open set whose length can be arbitrarily close to the desired width.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace ManyBody.UnitaryFlow

/-- A half-open cell. Its endpoints are assigned consistently even when the
energy distribution has atoms on the grid. -/
def energyCell (w : ℝ) (i : ℤ) := Ico (i * w) (i * w + w)

theorem measurableSet_energyCell (w : ℝ) (i : ℤ) : MeasurableSet (energyCell w i) :=
  measurableSet_Ico

theorem mem_energyCell_floor {w : ℝ} (hw : 0 < w) (e : ℝ) :
    e ∈ energyCell w ⌊e / w⌋ := by
  refine ⟨(le_div_iff₀ hw).mp (Int.floor_le _), ?_⟩
  simpa only [add_mul, one_mul] using (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (e / w))

theorem energyCell_pairwiseDisjoint {w : ℝ} (hw : 0 < w) :
    Pairwise (Function.onFun Disjoint (energyCell w)) := by
  have h (i j : ℤ) (hij : i < j) : Disjoint (energyCell w i) (energyCell w j) := by
    have hu : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    rw [Set.disjoint_left]
    exact fun _ hx hy ↦ (not_le_of_gt hx.2) (le_trans (show i * w + w ≤ j * w by
      linarith [mul_le_mul_of_nonneg_right hu hw.le]) hy.1)
  intro i j hij
  rcases hij.lt_or_gt with he | he
  · exact h i j he
  · exact (h j i he).symm

private theorem finite_energyGrid {K : Set ℝ} (hk : IsCompact K) {w : ℝ} (hw : 0 < w) :
    ∃ s : Finset ℤ, K ⊆ ⋃ i ∈ s, energyCell w i ∧
      (⋃ i ∈ s, energyCell w i) ⊆ Metric.thickening w K := by
  classical
  obtain ⟨l, hl⟩ := hk.bddBelow
  obtain ⟨u, hu⟩ := hk.bddAbove
  let f (e : ℝ) := ⌊e / w⌋
  have hm : Monotone f := fun _ _ h ↦ Int.floor_mono (div_le_div_of_nonneg_right h hw.le)
  have hf : (f '' K).Finite :=
    (Set.finite_Icc (f l) (f u)).subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hm (hl hx), hm (hu hx)⟩)
  refine ⟨hf.toFinset, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · exact mem_iUnion₂.mpr ⟨f x, hf.mem_toFinset.mpr (mem_image_of_mem _ hx),
      mem_energyCell_floor hw x⟩
  · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨x, hx, rfl⟩ := hf.mem_toFinset.mp hi
    have he : x ∈ energyCell w (f x) := mem_energyCell_floor hw x
    refine Metric.mem_thickening_iff.mpr ⟨x, hx, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, he.1, he.2]

/-- Width may be tested using finite unions of cells of a common mesh.
Their total length is the mesh times the number of cells. -/
theorem exists_energyGrid {μ : Measure ℝ} [IsFiniteMeasure μ] {η r : ℝ} (hη : 0 < η)
    (h : energyWidth μ η < r) :
    ∃ (s : Finset ℤ) (w : ℝ), 0 < w ∧ s.card * w < r ∧
      μ.real (⋃ i ∈ s, energyCell w i)ᶜ < η := by
  obtain ⟨A, hA, hf, he, hr⟩ := exists_set_of_energyWidth_lt hη h
  obtain ⟨U, hU, ho, hu⟩ := A.exists_isOpen_lt_of_lt (ENNReal.ofReal r)
    ((ENNReal.lt_ofReal_iff_toReal_lt hf).mpr hr)
  obtain ⟨K, hK, hk, hμ⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ _)
    (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr he))
  obtain ⟨w, hw, hwu⟩ := hk.exists_thickening_subset_open ho (hK.trans hU)
  obtain ⟨s, hs, hsu⟩ := finite_energyGrid hk hw
  refine ⟨s, w, hw, ?_, ?_⟩
  · have hd : (s : Set ℤ).PairwiseDisjoint (energyCell w) :=
      fun _ _ _ _ h ↦ energyCell_pairwiseDisjoint hw h
    have hl : volume.real (⋃ i ∈ s, energyCell w i) < r :=
      ENNReal.toReal_lt_of_lt_ofReal ((measure_mono (hsu.trans hwu)).trans_lt hu)
    rw [measureReal_biUnion_finset hd (fun i _ ↦ measurableSet_energyCell _ _)
      (fun i _ ↦ by unfold energyCell; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)] at hl
    simpa [energyCell, Real.volume_real_Ico, max_eq_left hw.le] using hl
  · have ht : μ.real Kᶜ ≤ μ.real (A \ K) + μ.real Aᶜ := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro x hx
      by_cases hx' : x ∈ A
      · exact Or.inl ⟨hx', hx⟩
      · exact Or.inr hx'
    have h' : μ.real (A \ K) < η - μ.real Aᶜ := ENNReal.toReal_lt_of_lt_ofReal hμ
    exact (measureReal_mono (compl_subset_compl.mpr hs)).trans_lt (by linarith)

end ManyBody.UnitaryFlow
