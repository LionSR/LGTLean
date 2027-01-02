/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Distribution

/-!
# Removing the winding values across the seam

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

The second half of the program needs `2 m` steps. At the start `c true` is stored in the last row
in all columns but the last, and `c false` in the last column in all rows but the first. The steps
`east m (k + 1)`, `k < m - 1`, compute links that involve `c false`, and remove it from the last
column one block at a time. The step `east m m` removes the last copy of `c false`, in the block
`(m, m)`, and moves `c true` from `(0, m)` to `(m, m)`. The steps `north m (k + 1)`, `k < m`,
remove `c true` from the last row one block at a time. At the end no winding value is stored.

## Main definitions

* `LGT.SquareTorus.Tile.Grid.clear` — the steps of this half.

## Main results

* `LGT.SquareTorus.Tile.Grid.consume` — the winding values are removed in `2 m` steps.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

variable (h : Seams l)

include h

/-- For `k < m - 1`, the step `east m (k + 1)` removes the value `c false` from the block
`(m, k + 1)`. -/
theorem drop_east (hk : k < m - 1) :
    l.Contact (east m (k + 1)) (dropping k) (dropping (k + 1)) := by
  constructor
  · intro d i h1 h2
    cases d <;> simp only [ne_eq, Bool.false_eq_true, ↓reduceIte, east, dropping,
      cell, Prod.ext_iff, Fin.ext_iff] at h1 h2 ⊢
    omega
  intro d
  rw [h.eastward _ (by omega)]
  cases d <;> simp [east, dropping, cell]
  omega

/-- The step `east m m` removes the value `c false` from the block `(m, m)` and moves the value
`c true` from the block `(0, m)` to `(m, m)`. -/
theorem corner :
    l.Contact (east m m) (dropping (m - 1)) (ending 0) := by
  have hm := h.large
  constructor
  · intro d i h1 h2
    cases d <;> simp only [ne_eq, Bool.false_eq_true, ↓reduceIte, east, dropping, ending,
      cell, Prod.ext_iff, Fin.ext_iff, min_self, Nat.zero_min] at h1 h2 ⊢
    · rw [iff_false]
      exact fun h ↦ h1 ⟨h.1, by have := h.2; omega⟩
    apply and_congr_right
    intro hy
    omega
  intro d
  rw [h.eastward _ le_rfl]
  cases d <;> simp [east, dropping, ending, cell]
  omega

/-- For `k < m`, the step `north m (k + 1)` removes the value `c true` from the block `(k + 1, m)`.
-/
theorem drop_north (hk : k < m) :
    l.Contact (north m (k + 1)) (ending k) (ending (k + 1)) := by
  constructor
  · intro d i h1 h2
    cases d <;> simp only [ne_eq, Bool.false_eq_true, ↓reduceIte, north, ending,
      cell, Prod.ext_iff, Fin.ext_iff] at h1 h2 ⊢
    omega
  intro d
  rw [h.northward _ (by omega)]
  cases d <;> simp [north, ending, cell]
  omega

omit h in
/-- At the end no winding value is stored. -/
theorem ending_eq : ending (m := m) m = emptyPacket := by
  funext d i
  cases d <;> simp [ending, emptyPacket]
  omega

/-- The steps of the second half: `east m b` for `1 ≤ b ≤ m` and `north m a` for `1 ≤ a ≤ m`. -/
def clear (m : ℕ) :=
  ((range (m - 1)).image (fun i ↦ east m (i + 1)) ∪ {east m m}) ∪
    (range m).image (fun i ↦ north m (i + 1))

variable [Fintype E]

/-- **The second half of the program.** In `2 m` steps the winding values are removed from the last
row and the last column, and the links of the pairs in `clear m` are computed. -/
theorem consume : l.Flow (2 * m) (clear m) (dropping 0) emptyPacket := by
  have h1 := Flow.strip (fun i ↦ east m (i + 1)) dropping (fun _ ↦ drop_east h)
  have h2 := Flow.strip (fun i ↦ north m (i + 1)) ending (fun _ ↦ drop_north h)
  have hh := (h1.trans (corner h).flow).trans h2
  rw [ending_eq] at hh
  exact hh.mono (by have := h.large; omega)

end LGT.SquareTorus.Tile.Grid

end
