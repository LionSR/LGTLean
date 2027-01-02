/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Flow

/-!
# Steps on a periodic grid of blocks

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

This file defines the steps, the hypotheses on the layout, and four families of places of the two
winding values, with a parameter `k`, for the successive stages of a program that carries `c false`
up the last column and `c true` along the last row, where they are needed for the links across the
seam.

## Main definitions

* `LGT.SquareTorus.Tile.Grid.right`, `LGT.SquareTorus.Tile.Grid.up` — steps without wrapping.
* `LGT.SquareTorus.Tile.Grid.east`, `LGT.SquareTorus.Tile.Grid.north` — steps across the seam.
* `LGT.SquareTorus.Tile.Grid.Seams` — the hypotheses on the layout.
* `LGT.SquareTorus.Tile.Grid.topRow`, `LGT.SquareTorus.Tile.Grid.rightCol`,
  `LGT.SquareTorus.Tile.Grid.dropping`, `LGT.SquareTorus.Tile.Grid.ending` — the blocks that store
  the winding values, in this order in time.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type} [Fintype E]

/-- The blocks, pairs of numbers in `{0, …, m}`: column and row. -/
abbrev Cell (m : ℕ) := Fin (m + 1) × Fin (m + 1)

/-- The block `(a, b)`. Numbers larger than `m` are replaced by `m`; only `a, b ≤ m` are used. -/
def cell (m a b : ℕ) : Cell m :=
  (⟨min a m, Nat.lt_succ_of_le (min_le_right ..)⟩,
   ⟨min b m, Nat.lt_succ_of_le (min_le_right ..)⟩)

/-- A block is `cell m a b`, for `a, b ≤ m`, if and only if its column is `a` and its row is `b`. -/
theorem at_cell (i : Cell m) (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    i = cell m a b ↔ i.1.val = a ∧ i.2.val = b := by
  simp [cell, Prod.ext_iff, Fin.ext_iff, min_eq_left ha, min_eq_left hb]

/-- The step from the block `(a, b)` to `(a + 1, b)`, for `a < m` and `b ≤ m`. -/
def right (m a b : ℕ) := (cell m a b, cell m (a + 1) b)

/-- The step from the block `(a, b)` to `(a, b + 1)`, for `a ≤ m` and `b < m`. -/
def up (m a b : ℕ) := (cell m a b, cell m a (b + 1))

/-- The step across the seam from the block `(m, b)` in the last column to `(0, b)`. -/
def east (m b : ℕ) := (cell m m b, cell m 0 b)

/-- The step across the seam from the block `(a, m)` in the last row to `(a, 0)`. -/
def north (m a : ℕ) := (cell m a m, cell m a 0)

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

/-- The layout has the seams of a torus: the horizontal steps across the seam involve the winding
value `false` only, the vertical ones the winding value `true` only, and the other steps none. -/
structure Seams (l : Layout V E (Cell m) Bool) : Prop where
  /-- There are at least two blocks in each direction. -/
  large : 0 < m
  /-- The home block is `(0, 0)`. -/
  root : l.home = cell m 0 0
  /-- The links of the step `east m j` carry the mark `false` and not the mark `true`. -/
  eastward : ∀ j ≤ m, ∀ d, l.Uses (east m j) d ↔ d = false
  /-- The links of the step `north m i` carry the mark `true` and not the mark `false`. -/
  northward : ∀ i ≤ m, ∀ d, l.Uses (north m i) d ↔ d = true
  /-- The links of the steps to the right without wrapping carry no mark. -/
  along : ∀ i < m, ∀ j ≤ m, ∀ d, ¬l.Uses (right m i j) d
  /-- The links of the steps upwards without wrapping carry no mark. -/
  across : ∀ i ≤ m, ∀ j < m, ∀ d, ¬l.Uses (up m i j) d

/-- The value `c true` is stored in the last row in the columns `0, …, k`, and `c false` in the
block `(0, 0)`. -/
def topRow (k : ℕ) (d : Bool) (i : Cell m) : Prop :=
  if d then i.2.val = m ∧ i.1.val ≤ k else i.1.val = 0 ∧ i.2.val = 0

/-- The value `c true` is stored in the last row in all columns but the last. The value `c false`
is stored in the last column in the rows `1, …, k`, and for `k = 0` in the row `0`. -/
def rightCol (k : ℕ) (d : Bool) (i : Cell m) : Prop :=
  if d then i.2.val = m ∧ i.1.val < m
  else i.1.val = m ∧ i.2.val ≤ k ∧ (i.2.val = 0 → k = 0)

/-- The value `c true` is stored in the last row in all columns but the last, and `c false` in the
last column in the rows above `k`. -/
def dropping (k : ℕ) (d : Bool) (i : Cell m) : Prop :=
  if d then i.2.val = m ∧ i.1.val < m else i.1.val = m ∧ k < i.2.val

/-- The value `c true` is stored in the last row in the columns after `k`, and `c false` nowhere. -/
def ending (k : ℕ) (d : Bool) (i : Cell m) : Prop :=
  if d then i.2.val = m ∧ k < i.1.val else False

end LGT.SquareTorus.Tile.Grid

end
