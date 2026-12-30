/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TreePacking

/-!
# Finite differences along the two winding seams

Taking an ordered difference with the next link on a seam, except at its
last entry, retains the values at the two corner links. The transformation
leaves the spanning tree alone and does not need commutativity.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional QuantumCircuit.UnitaryCircuit

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

namespace Seam

/-- Longitudinal coordinate along a seam. -/
def along (e : ℰ) := if e.2 then e.1.1 else e.1.2

/-- Coordinate cutting across the seam. -/
def normal (e : ℰ) := if e.2 then e.1.2 else e.1.1

/-- Next link along a seam. -/
def step (e : ℰ) : ℰ :=
  if e.2 then ((e.1.1 + 1, e.1.2), true) else ((e.1.1, e.1.2 + 1), false)

/-- The two controls are located together at one corner. -/
def corner (L : ℕ) (d : Bool) : (ZMod L × ZMod L) × Bool := ((-1, -1), d)

omit [NeZero L] in
theorem corner_iff {e : ℰ} : e = corner L e.2 ↔ normal e + 1 = 0 ∧ along e + 1 = 0 := by
  rcases e with ⟨⟨x, y⟩, b⟩
  cases b <;> simp [corner, normal, along, eq_neg_iff_add_eq_zero, and_comm]

omit [NeZero L] in
theorem step_spec (e : ℰ) : normal (step e) = normal e ∧ along (step e) = along e + 1 ∧
    (step e).2 = e.2 := by
  rcases e with ⟨v, b⟩
  cases b <;> exact ⟨rfl, rfl, rfl⟩

omit [NeZero L] in
theorem not_tree {e : ℰ} (he : normal e + 1 = 0) : e ∉ squareTorusTreeLinks := by
  rcases e with ⟨⟨x, y⟩, b⟩
  cases b <;> simp [normal, squareTorusTreeLinks] at he ⊢ <;> simp [he]

omit [NeZero L] in
theorem corner_not_tree (b : Bool) : corner L b ∉ squareTorusTreeLinks :=
  not_tree (corner_iff.1 rfl).1

/-- A seam link and its successor. -/
def inputs (e : ℰ) : Finset ℰ := {e, step e}

omit [NeZero L] in
theorem inputs_dir {e f : ℰ} (hf : f ∈ inputs e) : f.2 = e.2 := by
  rcases mem_insert.1 hf with rfl | h
  · rfl
  rw [mem_singleton.1 h, (step_spec e).2.2]

theorem inputs_dist {e f : ℰ} (hf : f ∈ inputs e) : (linkGeometry L).dist e f ≤ 1 := by
  rcases mem_insert.1 hf with rfl | h
  · rw [(linkGeometry L).refl]
    exact Nat.zero_le _
  rw [mem_singleton.1 h, (linkGeometry L).symm]
  rcases e with ⟨v, b⟩
  cases b
  · exact unit_step (v, true)
  · exact unit_step (v, false)

/-- Rank decreases along every non-wrapping step. -/
def rank (e : ℰ) := L - (along e).val

variable {G : Type} [Group G]

/-- Take a difference on each seam except at its last entry. -/
def diff (y : ℰ → G) (e : ℰ) : G :=
  if normal e + 1 = 0 ∧ along e + 1 ≠ 0 then y e * (y (step e))⁻¹ else y e

omit [NeZero L] in
theorem diff_reads : Reads (diff (L := L) (G := G)) inputs := by
  refine ⟨fun e ↦ mem_insert_self .., fun e x y h ↦ ?_⟩
  rw [diff, diff, h e (by simp [inputs]), h (step e) (by simp [inputs])]

theorem diff_triangular : Triangular (diff (L := L) (G := G)) rank := by
  intro e x y h he
  rw [diff, diff] at he
  split at he
  · rename_i hh
    have hr : rank (step e) < rank e := by
      have := (along e).val_lt
      rw [rank, rank, (step_spec e).2.1, val_add_one_of_ne_zero hh.2]
      omega
    rwa [h _ hr, mul_left_inj] at he
  · exact he

omit [NeZero L] in
theorem diff_tree (y : ℰ → G) {e : ℰ} (he : e ∈ squareTorusTreeLinks) : diff y e = y e :=
  ite_eq_right fun h ↦ not_tree h.1 he

omit [NeZero L] in
theorem diff_corner (y : ℰ → G) (b : Bool) : diff y (corner L b) = y (corner L b) :=
  ite_eq_right fun h ↦ h.2 (corner_iff.1 rfl).2

omit [NeZero L] in
theorem background_diff (y : ℰ → G) : background (diff y) = diff (background y) := by
  funext e
  by_cases ha : normal e + 1 = 0 ∧ along e + 1 ≠ 0
  · have hs : step e ∉ squareTorusTreeLinks := not_tree (by rw [(step_spec e).1, ha.1])
    simp only [background, diff, ha, not_tree ha.1, hs, ↓reduceIte]
  · simp only [background, diff, ha, ↓reduceIte]

end Seam

end LGT.QuantumDouble.TreeRegisters

end
