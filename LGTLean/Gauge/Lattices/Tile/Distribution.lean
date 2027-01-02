/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Grid

/-!
# Carrying the winding values to the last row and the last column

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

The first half of the program needs `2 m + 1` steps. The step `north m 0` moves `c true` from
`(0, 0)` to `(0, m)`; the steps `right m k m`, `k < m - 1`, copy it along the last row up to the
column `m - 1`; the step `east m 0` moves `c false` from `(0, 0)` to `(m, 0)`; the steps
`up m m k`, `k < m`, carry it up the last column, the first of them moving it from the row `0` to
the row `1`. At the end `c true` is in all blocks of the last row and `c false` in all blocks of
the last column, except for `(m, m)`, which has only `c false`, and `(m, 0)`, which has none.

## Main definitions

* `LGT.SquareTorus.Tile.Grid.spread` — the steps of this half.

## Main results

* `LGT.SquareTorus.Tile.Grid.distribute` — the winding values are carried in `2 m + 1` steps.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

variable (h : Seams l)

include h

/-- The step `north m 0` moves the value `c true` from the home block to the block `(0, m)`. -/
theorem take_north : l.Contact (north m 0) l.atHome (topRow 0) := by
  have hm := h.large
  constructor
  · intro d i h1 h2
    cases d <;>
      simp only [ne_eq, Bool.false_eq_true, ↓reduceIte,
        north, atHome, h.root, topRow, cell,
        Prod.ext_iff, Fin.ext_iff] at h1 h2 ⊢ <;> omega
  intro d
  rw [h.northward _ (Nat.zero_le _)]
  cases d <;> simp [north, atHome, h.root, topRow, cell]

/-- For `k < m - 1`, the step from `(k, m)` to `(k + 1, m)` copies the value `c true`. -/
theorem carry_top (hk : k < m - 1) :
    l.Contact (right m k m) (topRow k) (topRow (k + 1)) := by
  constructor
  · intro d i h1 h2
    cases d <;>
      simp only [ne_eq, Bool.false_eq_true, ↓reduceIte,
        right, topRow, cell,
        Prod.ext_iff, Fin.ext_iff] at h1 h2 ⊢
    omega
  intro d
  rw [or_iff_left (h.along k (by omega) m le_rfl d)]
  cases d <;> simp [right, topRow, cell]

/-- The step `east m 0` moves the value `c false` from the home block to the block `(m, 0)`. -/
theorem take_east : l.Contact (east m 0) (topRow (m - 1)) (rightCol 0) := by
  have hm := h.large
  constructor
  · intro d i h1 h2
    cases d <;>
      simp only [ne_eq, Bool.false_eq_true, ↓reduceIte,
        east, topRow, rightCol, cell,
        Prod.ext_iff, Fin.ext_iff] at h1 h2 ⊢ <;> omega
  intro d
  rw [h.eastward _ (Nat.zero_le _)]
  cases d <;> simp [east, topRow, rightCol, cell]
  omega

/-- For `k < m`, the step from `(m, k)` to `(m, k + 1)` copies the value `c false`, or moves it if
`k = 0`. -/
theorem carry_right (hk : k < m) :
    l.Contact (up m m k) (rightCol k) (rightCol (k + 1)) := by
  constructor
  · intro d i h1 h2
    cases d <;>
      simp only [ne_eq, Bool.false_eq_true, ↓reduceIte,
        up, rightCol, cell,
        Prod.ext_iff, Fin.ext_iff] at h1 h2 ⊢
    omega
  intro d
  rw [or_iff_left (h.across m le_rfl k hk d)]
  cases d <;> simp [up, rightCol, cell]
  omega

/-- The last stage of this half is the first stage of the next one. -/
theorem rightCol_eq : rightCol (m := m) m = dropping 0 := by
  funext d i
  have := h.large
  apply propext
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte,
    rightCol, dropping]
  omega

variable [Fintype E]

/-- The steps of the first half: `north m 0`, the steps to the right in the last row that end
before the last column, `east m 0`, and the steps upwards in the last column. -/
def spread (m : ℕ) :=
  (({north m 0} ∪ ((range (m - 1)).image fun i ↦ right m i m)) ∪ {east m 0}) ∪
    (range m).image (up m m)

/-- **The first half of the program.** In `2 m + 1` steps the winding values move from the home
block to the last row and the last column, and the links of the pairs in `spread m` are computed. -/
theorem distribute : l.Flow (2 * m + 1) (spread m) l.atHome (dropping 0) := by
  have h1 := Flow.strip (fun i ↦ right m i m) topRow (fun _ ↦ carry_top h)
  have h2 := Flow.strip (up m m) rightCol (fun _ ↦ carry_right h)
  have hh := (((take_north h).flow.trans h1).trans (take_east h).flow).trans h2
  rw [rightCol_eq h] at hh
  exact hh.mono (by have := h.large; omega)

end LGT.SquareTorus.Tile.Grid

end
