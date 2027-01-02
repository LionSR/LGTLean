/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Grid
import LGTLean.Gauge.Sweep.JointRelease

/-!
# A spanning tree of a periodic grid of blocks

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

Each block `(a, b) ≠ (0, 0)` gets a parent, its left or its lower neighbour. The parent is the left
neighbour `(a - 1, b)` if `a > 0` and, in the last row `b = m`, only if `a = m`. Otherwise, in the
column `0` and in the last row without its last block, it is the lower neighbour `(a, b - 1)`. The
sum `a + b` decreases from a block to its parent, hence the parents form a tree with the root
`(0, 0)`. The steps from the parents contain no steps across the seam, no steps in the last column,
and in the last row only the one to `(m, m)`; the others are free for moving the winding values.

## Main definitions

* `LGT.SquareTorus.Tile.Grid.parent` — the parent of a block.
* `LGT.SquareTorus.Tile.Grid.Steps` — the steps without wrapping.
* `LGT.SquareTorus.Tile.Grid.GridTree` — the hypotheses on the layout for this tree.
* `LGT.SquareTorus.Tile.Grid.GridTree.tree` — the tree as `LGT.GaugeSweep.Layout.Tree`.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

/-- The parent of a block `(a, b)`: the left neighbour if `a > 0` and either `b < m` or `a = m`,
and the lower neighbour otherwise. Its value at `(0, 0)` is not used. -/
def parent (i : Cell m) : Cell m :=
  if 0 < i.1.val ∧ (i.2.val < m ∨ i.1.val = m) then cell m (i.1.val - 1) i.2.val
  else cell m i.1.val (i.2.val - 1)

/-- The sum of the column and the row of a block. -/
def height (i : Cell m) := i.1.val + i.2.val

/-- The pair `z` is a step to the right or upwards that does not cross the seam. -/
def Steps (m : ℕ) (z : Cell m × Cell m) : Prop :=
  (∃ x < m, ∃ y ≤ m, z = right m x y) ∨ (∃ x ≤ m, ∃ y < m, z = up m x y)

/-- The parent of a block other than `(0, 0)` has a smaller height. -/
theorem dec (h : i ≠ cell m 0 0) : height (parent i) < height i := by
  rw [ne_eq, at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)] at h
  unfold height parent
  split <;> simp only [cell] <;> omega

/-- The pair of the parent and its child is a step that does not cross the seam. -/
theorem steps (h : i ≠ cell m 0 0) : Steps m (parent i, i) := by
  rw [ne_eq, at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)] at h
  unfold parent
  split
  · refine .inl ⟨i.1.val - 1, by omega, i.2.val, by omega, Prod.ext rfl ?_⟩
    exact (at_cell i _ _ (by omega) (by omega)).2 ⟨by omega, rfl⟩
  refine .inr ⟨i.1.val, by omega, i.2.val - 1, by omega, Prod.ext rfl ?_⟩
  exact (at_cell i _ _ (by omega) (by omega)).2 ⟨rfl, by omega⟩

/-- A layout with the seams of a torus in which each step that does not cross the seam has a link.
-/
structure GridTree (l : Layout V E (Cell m) Bool) : Prop extends Seams l where
  /-- For each step that does not cross the seam there is a boundary link from its first block to
  its second. -/
  witness : ∀ z, Steps m z → ∃ e, l.OnCore e ∧ l.src e = z.1 ∧ l.dst e = z.2

/-- A boundary link of a step that does not cross the seam has no mark. -/
theorem Seams.unmarked (h : Seams l) {e : E} (he : l.OnCore e)
    (hs : Steps m (l.src e, l.dst e)) : l.mark e = none := by
  cases hh : l.mark e with
  | none => rfl
  | some d =>
    have ht : l.Uses (l.src e, l.dst e) d := ⟨e, he, rfl, rfl, hh⟩
    rcases hs with ⟨x, hx, y, hy, hs⟩ | ⟨x, hx, y, hy, hs⟩
    · exact (h.along _ hx _ hy _ (hs ▸ ht)).elim
    exact (h.across _ hx _ hy _ (hs ▸ ht)).elim

/-- The tree of the blocks with the parents `LGT.SquareTorus.Tile.Grid.parent`, with `(0, 0)` as
its root. -/
def GridTree.tree (h : GridTree l) : l.Tree where
  parent := parent
  height := height
  lower _ hi := dec (by rwa [← h.root])
  anchor _ hi := h.witness _ (steps (by rwa [← h.root]))
  plain i hi e he hs hd := h.toSeams.unmarked he (by rw [hs, hd]; exact steps (h.root ▸ hi))

end LGT.SquareTorus.Tile.Grid

end
