/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Parent
import LGTLean.Gauge.Lattices.Tile.Route
import Mathlib.Data.Fintype.Prod

/-!
# The program and the tree use each pair of neighbouring blocks once

The blocks of an `L × L` torus cut into squares form a periodic grid `{0, …, m} × {0, …, m}`, here
`LGT.SquareTorus.Tile.Grid.Cell m`, with the home block `(0, 0)`. Each block has to compute the
values of the links to its right and its upper neighbour. The links from the last column to column
`0` involve a group element `c false`, the links from the last row to row `0` a group element
`c true`. These two winding values are stored in the home block at the start and have to be moved. A
step is an ordered pair of neighbouring blocks: in it the links from the first block to the second
are computed, and winding values stored in the two blocks may be moved, copied, or dropped. A
winding value that the links of the step involve has to be stored in one of the two blocks before
the step, and may be dropped in both; any other one is stored in one of them after the step if and
only if it was before (`LGT.GaugeSweep.Layout.Contact`). The steps are named `right m a b`, from
`(a, b)` to `(a + 1, b)` for `a < m`; `up m a b`, from `(a, b)` to `(a, b + 1)` for `b < m`;
`east m b`, from `(m, b)` to `(0, b)`; and `north m a`, from `(a, m)` to `(a, 0)`.

The hypotheses on the layout are `LGT.SquareTorus.Tile.Grid.Seams`: `m ≥ 1`, the links of the steps
`east` involve `c false` and not `c true`, those of the steps `north` involve `c true` and not
`c false`, and no others involve a winding value.

The steps are divided into two sets. The steps in `LGT.SquareTorus.Tile.Grid.early m` carry the
winding values, remove them, or are vertical steps in the interior. The steps from a parent to its
child, for the tree `LGT.SquareTorus.Tile.Grid.parent`, are the steps to the right `right m a c`
with `c < m` or `a + 1 = m`, and the steps upwards `up m a c` with `a = 0`, or with `a < m` and
`c + 1 = m`. This file shows that the two sets are disjoint and contain all steps together. The
pairs are ordered: for `m = 1` two blocks are joined both by a step inside the grid and, in the
other order, by a step across the seam, and these count separately.

## Main results

* `LGT.SquareTorus.Tile.Grid.disjoint` — no step is in both sets.
* `LGT.SquareTorus.Tile.Grid.covered` — every step is in one of them.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

variable (h : GridTree l) {a c : ℕ}

include h

/-- For `a < m` and `c ≤ m`, the step from `(a, c)` to `(a + 1, c)` leads from a parent to its
child if and only if `c < m` or `a + 1 = m`. -/
theorem reserved_right (ha : a < m) (hc : c ≤ m) :
    right m a c ∈ h.tree.reserved ↔ c < m ∨ a + 1 = m := by
  rw [right, Tree.mem_reserved]
  have hn : cell m (a + 1) c ≠ l.home := by
    rw [h.root, ne_eq, at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)]
    simp only [cell]
    omega
  rw [and_iff_right hn]
  change parent _ = _ ↔ _
  unfold parent
  simp only [cell, min_eq_left ha.le, min_eq_left hc,
    min_eq_left (show a + 1 ≤ m by omega), Nat.add_sub_cancel]
  split
  · simp
    omega
  simp only [Prod.ext_iff, Fin.ext_iff]
  omega

/-- For `a ≤ m` and `c < m`, the step from `(a, c)` to `(a, c + 1)` leads from a parent to its
child if and only if `a = 0`, or `a < m` and `c + 1 = m`. -/
theorem reserved_up (ha : a ≤ m) (hc : c < m) :
    up m a c ∈ h.tree.reserved ↔ a = 0 ∨ (a < m ∧ c + 1 = m) := by
  rw [up, Tree.mem_reserved]
  have hn : cell m a (c + 1) ≠ l.home := by
    rw [h.root, ne_eq, at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)]
    simp only [cell]
    omega
  rw [and_iff_right hn]
  change parent _ = _ ↔ _
  unfold parent
  simp only [cell, min_eq_left hc.le, min_eq_left ha,
    min_eq_left (show c + 1 ≤ m by omega), Nat.add_sub_cancel]
  split
  · simp only [Prod.ext_iff, Fin.ext_iff]
    omega
  simp
  omega

/-- No step in `early m` leads from a parent to its child. -/
theorem disjoint : Disjoint (early m) h.tree.reserved := by
  refine disjoint_left.2 fun z hz ht ↦ ?_
  have no (d : Bool) : ¬l.Uses z d := by
    rintro ⟨e, he, hs, hd, hm⟩
    obtain ⟨h1, h2⟩ := (h.tree.mem_reserved (i := z.1) (j := z.2)).1 ht
    rw [h.tree.plain _ h1 _ he (hs.trans h2.symm) hd] at hm
    contradiction
  rcases (mem_early h.large).1 hz with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
    ⟨j, hj, rfl⟩ | ⟨i, j, hi, hi', hj, rfl⟩
  · exact no false ((h.eastward _ hj _).2 rfl)
  · exact no true ((h.northward _ hi _).2 rfl)
  · have := (reserved_right h (by omega : i < m) le_rfl).1 ht
    omega
  · have := (reserved_up h le_rfl hj).1 ht
    have := h.large
    omega
  have := (reserved_up h hi'.le (by omega : j < m)).1 ht
  omega

/-- Each step of the grid, with or without wrapping, is in `early m` or leads from a parent to its
child. -/
theorem covered {z : Cell m × Cell m}
    (hz : Steps m z ∨ (∃ j ≤ m, z = east m j) ∨ ∃ i ≤ m, z = north m i) :
    z ∈ early m ∪ h.tree.reserved := by
  rw [mem_union, mem_early h.large]
  rcases hz with (⟨a, ha, c, hc, rfl⟩ | ⟨a, ha, c, hc, rfl⟩) | h' | h'
  · apply or_iff_not_imp_right.2
    rw [reserved_right h ha hc]
    intro hn
    exact .inr (.inr (.inl ⟨a, by omega, by rw [show c = m by omega]⟩))
  · apply or_iff_not_imp_right.2
    rw [reserved_up h ha hc]
    intro hn
    refine .inr (.inr (.inr ?_))
    by_cases he : a = m
    · exact .inl ⟨c, hc, by rw [he]⟩
    exact .inr ⟨a, c, by omega, by omega, by omega, rfl⟩
  · exact .inl (.inl h')
  exact .inl (.inr (.inl h'))

end LGT.SquareTorus.Tile.Grid

end
