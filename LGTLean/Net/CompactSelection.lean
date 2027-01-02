/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

/-!
# Measurable choice in a compact metric space

A closed condition on the data and a point of a compact metric space
has a measurable solution wherever it has a solution. The application
is to a unitary frame for the energy levels of a Bloch matrix.

Choose successively closer points from a fixed countable dense set.
To keep the points from jumping between different solutions, demand
also that each new point be close to the preceding one.
-/

open Filter Set TopologicalSpace Topology

noncomputable section

namespace LGT

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Nonempty Y] [CompactSpace Y]

private theorem select_closed_sets (P : X → Set Y)
    (hne : ∀ x, (P x).Nonempty) (hc : ∀ x, IsClosed (P x))
    (hm : ∀ c : Y, ∀ r : ℝ, MeasurableSet {x | ∃ y ∈ P x, dist y c ≤ r}) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, f x ∈ P x := by
  classical
  let d := denseSeq Y
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hr (n) : 0 < r n := by unfold r; positivity
  let A (n : ℕ) := {f : X → Y // Measurable f ∧ ∀ x, ∃ y ∈ P x, dist y (f x) ≤ r n}
  have h₀ : Nonempty (A 0) := by
    have hex (x) : ∃ i, ∃ y ∈ P x, dist y (d i) ≤ r 0 := by
      obtain ⟨y, hy⟩ := hne x
      obtain ⟨i, hi⟩ := (denseRange_denseSeq Y).exists_dist_lt y (hr 0)
      exact ⟨i, y, hy, hi.le⟩
    exact ⟨⟨fun x ↦ d (Nat.find (hex x)), Measurable.find (f := fun i _ ↦ d i)
      (fun _ ↦ measurable_const) (fun i ↦ hm (d i) (r 0)) hex, fun x ↦ Nat.find_spec (hex x)⟩⟩
  have hstep (n) (f : A n) : ∃ g : A (n + 1), ∀ x, dist (f.val x) (g.val x) ≤ 2 * r n := by
    have hex (x) : ∃ i, (∃ y ∈ P x, dist y (d i) ≤ r (n + 1)) ∧
        dist (f.val x) (d i) ≤ 2 * r n := by
      obtain ⟨y, hy, hd⟩ := f.property.2 x
      obtain ⟨i, hi⟩ := (denseRange_denseSeq Y).exists_dist_lt y (hr (n + 1))
      refine ⟨i, ⟨y, hy, hi.le⟩, (dist_triangle _ y _).trans ?_⟩
      rw [dist_comm (f.val x)]
      change dist y (d i) < r n * (1 / 2) at hi
      linarith [hr n]
    have hm' : Measurable (fun x ↦ d (Nat.find (hex x))) :=
      Measurable.find (f := fun i (_ : X) ↦ d i) (fun _ ↦ measurable_const)
        (fun i ↦ (hm (d i) (r (n + 1))).inter
          (measurableSet_le (f.property.1.dist (measurable_const (a := d i)))
            measurable_const)) hex
    exact ⟨⟨_, hm', fun x ↦ (Nat.find_spec (hex x)).1⟩, fun x ↦ (Nat.find_spec (hex x)).2⟩
  choose step hstep using hstep
  let u : (n : ℕ) → A n := Nat.rec (motive := A) (Classical.choice h₀) step
  have hh (x : X) : CauchySeq (fun n ↦ (u n).val x) :=
    cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) (fun n ↦ hstep n (u n) x)
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hh x)
  refine ⟨g, measurable_of_tendsto_metrizable (fun n ↦ (u n).property.1)
    (tendsto_pi_nhds.mpr hg), fun x ↦ ?_⟩
  choose y hy hd using fun n ↦ (u n).property.2 x
  refine (hc x).mem_of_tendsto (f := y) (b := atTop) ?_ (Eventually.of_forall hy)
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_triangle (y n) ((u n).val x) (g x)).trans (add_le_add_left (hd n) _)) ?_
  simpa using ht.add (tendsto_iff_dist_tendsto_zero.mp (hg x))

/-- Given a closed relation with values in a nonempty compact metric
space, choose a point of each nonempty fibre measurably. On the empty
fibres no condition is imposed. -/
theorem exists_measurable_of_closed_relation [TopologicalSpace X] [OpensMeasurableSpace X]
    {C : Set (X × Y)} (hC : IsClosed C) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (∃ y, (x, y) ∈ C) → (x, f x) ∈ C := by
  let D := Prod.fst '' C
  have hD : IsClosed D := isClosedMap_fst_of_compactSpace _ hC
  let P (x : X) := {y : Y | (x, y) ∈ C ∨ x ∉ D}
  have hn (x) : (P x).Nonempty := by
    by_cases h : x ∈ D
    · obtain ⟨⟨a, y⟩, hy, rfl⟩ := h
      exact ⟨y, Or.inl hy⟩
    exact ⟨Classical.ofNonempty, Or.inr h⟩
  have hc (x) : IsClosed (P x) := by
    by_cases h : x ∈ D
    · simpa [P, h, preimage] using
        hC.preimage (show Continuous (fun y : Y ↦ (x, y)) by fun_prop)
    simp [P, h]
  have hm (c : Y) (r : ℝ) : MeasurableSet {x | ∃ y ∈ P x, dist y c ≤ r} := by
    let B := Metric.closedBall c r
    have hB : IsClosed B := Metric.isClosed_closedBall
    have he : {x | ∃ y ∈ P x, dist y c ≤ r} =
        Prod.fst '' (C ∩ univ ×ˢ B) ∪ (Dᶜ ∩ { _x : X | B.Nonempty }) := by
      ext x
      constructor
      · rintro ⟨y, hy, hd⟩
        rcases hy with h | h
        · exact Or.inl ⟨(x, y), ⟨h, mem_univ _, hd⟩, rfl⟩
        exact Or.inr ⟨h, y, hd⟩
      rintro (⟨⟨x, y⟩, ⟨h, _, hd⟩, rfl⟩ | ⟨hx, y, hd⟩)
      · exact ⟨y, Or.inl h, hd⟩
      exact ⟨y, Or.inr hx, hd⟩
    rw [he]
    exact (isClosedMap_fst_of_compactSpace _ (hC.inter (isClosed_univ.prod hB))).measurableSet.union
      (hD.measurableSet.compl.inter (by by_cases h : B.Nonempty <;> simp [h]))
  obtain ⟨f, hf, he⟩ := select_closed_sets P hn hc hm
  refine ⟨f, hf, fun x ⟨y, hy⟩ ↦ ?_⟩
  exact Or.resolve_right (he x) (fun h ↦ h ⟨(x, y), hy, rfl⟩)

end LGT
