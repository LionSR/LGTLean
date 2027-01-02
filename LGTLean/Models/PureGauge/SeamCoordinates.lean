/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TreePacking

/-!
# Finite differences along the links that close the torus

Setting: the `L × L` square torus with vertices `(x, y) ∈ (ℤ/L)²` and links `(x, y, false)` to
`(x + 1, y)` and `(x, y, true)` to `(x, y + 1)`, with an element of a group `G` on every link. In
this file the *seams* are the `L` horizontal links with `x = L - 1` and the `L` vertical links
with `y = L - 1`, the links that wrap around the torus. None of them belongs to the spanning tree
`squareTorusTreeLinks`. The vertical links of a seam are ordered by `x`, the horizontal ones by
`y`, and `step e` is the next link; the last link of each seam starts at the corner
`(L - 1, L - 1)`.

The map `diff` replaces the value `y_e` on every seam link except the last one by
`y_e y_{step e}⁻¹`. All other values are unchanged, in particular those on the tree and at the two
corner links. The map depends only on neighbouring links and is triangular for the order `rank`:
`y_e` is determined by `(diff y)_e` and by the value on the next link. The group need not be
commutative.

## Main definitions

* `LGT.QuantumDouble.TreeRegisters.Seam.step`, `LGT.QuantumDouble.TreeRegisters.Seam.corner`,
  `LGT.QuantumDouble.TreeRegisters.Seam.diff`

## Main results

* `LGT.QuantumDouble.TreeRegisters.Seam.diff_reads`,
  `LGT.QuantumDouble.TreeRegisters.Seam.diff_triangular`
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional QuantumCircuit.UnitaryCircuit

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

namespace Seam

/-- The coordinate along a seam: `x` for a vertical and `y` for a horizontal link that starts at
`(x, y)`. -/
def along (e : ℰ) := if e.2 then e.1.1 else e.1.2

/-- The coordinate across a seam: `y` for a vertical and `x` for a horizontal link that starts at
`(x, y)`. The link lies on a seam if `normal e = -1`. -/
def normal (e : ℰ) := if e.2 then e.1.2 else e.1.1

/-- The next link along a seam: the translate by `(1, 0)` of a vertical and by `(0, 1)` of a
horizontal link. -/
def step (e : ℰ) : ℰ :=
  if e.2 then ((e.1.1 + 1, e.1.2), true) else ((e.1.1, e.1.2 + 1), false)

/-- The last link of the seam of direction `d`; it starts at `(-1, -1)`. -/
def corner (L : ℕ) (d : Bool) : (ZMod L × ZMod L) × Bool := ((-1, -1), d)

omit [NeZero L] in
/-- A link is the corner link of its direction if and only if both its coordinates are `-1`. -/
theorem corner_iff {e : ℰ} : e = corner L e.2 ↔ normal e + 1 = 0 ∧ along e + 1 = 0 := by
  rcases e with ⟨⟨x, y⟩, b⟩
  cases b <;> simp [corner, normal, along, eq_neg_iff_add_eq_zero, and_comm]

omit [NeZero L] in
/-- The link `step e` has the direction and the transverse coordinate of `e`, and its coordinate
along the seam is larger by one. -/
theorem step_spec (e : ℰ) : normal (step e) = normal e ∧ along (step e) = along e + 1 ∧
    (step e).2 = e.2 := by
  rcases e with ⟨v, b⟩
  cases b <;> exact ⟨rfl, rfl, rfl⟩

omit [NeZero L] in
/-- No link of a seam belongs to the spanning tree. -/
theorem not_tree {e : ℰ} (he : normal e + 1 = 0) : e ∉ squareTorusTreeLinks := by
  rcases e with ⟨⟨x, y⟩, b⟩
  cases b <;> simp [normal, squareTorusTreeLinks] at he ⊢ <;> simp [he]

omit [NeZero L] in
theorem corner_not_tree (b : Bool) : corner L b ∉ squareTorusTreeLinks :=
  not_tree (corner_iff.1 rfl).1

/-- A link and the next one in its direction: the links on which the output of `diff` at `e`
depends. -/
def inputs (e : ℰ) : Finset ℰ := {e, step e}

omit [NeZero L] in
theorem inputs_dir {e f : ℰ} (hf : f ∈ inputs e) : f.2 = e.2 := by
  rcases mem_insert.1 hf with rfl | h
  · rfl
  rw [mem_singleton.1 h, (step_spec e).2.2]

/-- The links in `inputs e` have distance at most `1` from `e`. -/
theorem inputs_dist {e f : ℰ} (hf : f ∈ inputs e) : (linkGeometry L).dist e f ≤ 1 := by
  rcases mem_insert.1 hf with rfl | h
  · rw [(linkGeometry L).refl]
    exact Nat.zero_le _
  rw [mem_singleton.1 h, (linkGeometry L).symm]
  rcases e with ⟨v, b⟩
  cases b
  · exact unit_step (v, true)
  · exact unit_step (v, false)

/-- The order in which `diff` is triangular: `L` minus the coordinate along the seam. It decreases
along the steps that do not wrap around the torus. -/
def rank (e : ℰ) := L - (along e).val

variable {G : Type} [Group G]

/-- The finite difference along the seams: `(diff y)_e = y_e y_{step e}⁻¹` if `e` lies on a seam
and is not its last link, and `(diff y)_e = y_e` otherwise. -/
def diff (y : ℰ → G) (e : ℰ) : G :=
  if normal e + 1 = 0 ∧ along e + 1 ≠ 0 then y e * (y (step e))⁻¹ else y e

omit [NeZero L] in
/-- The value `(diff y)_e` depends only on the links in `inputs e`. -/
theorem diff_reads : Reads (diff (L := L) (G := G)) inputs := by
  refine ⟨fun e ↦ mem_insert_self .., fun e x y h ↦ ?_⟩
  rw [diff, diff, h e (by simp [inputs]), h (step e) (by simp [inputs])]

/-- `diff` is triangular: if `x` and `y` agree on the links of rank smaller than that of `e` and
`(diff x)_e = (diff y)_e`, then `x_e = y_e`. -/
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
/-- Setting the values on the spanning tree to `1` commutes with `diff`. -/
theorem background_diff (y : ℰ → G) : background (diff y) = diff (background y) := by
  funext e
  by_cases ha : normal e + 1 = 0 ∧ along e + 1 ≠ 0
  · have hs : step e ∉ squareTorusTreeLinks := not_tree (by rw [(step_spec e).1, ha.1])
    simp only [background, diff, ha, not_tree ha.1, hs, ↓reduceIte]
  · simp only [background, diff, ha, ↓reduceIte]

end Seam

end LGT.QuantumDouble.TreeRegisters

end
