/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Flow

/-!
# One contact per directed neighbor in a periodic grid

Use indices from zero through `m`. The final row and column
carry both the winding data and the outgoing seam links. Interior
contacts are unmarked.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type} [Fintype E]

abbrev Cell (m : ℕ) := Fin (m + 1) × Fin (m + 1)

/-- The schedule only uses coordinates at most `m`. -/
def cell (m a b : ℕ) : Cell m :=
  (⟨min a m, Nat.lt_succ_of_le (min_le_right ..)⟩,
   ⟨min b m, Nat.lt_succ_of_le (min_le_right ..)⟩)

theorem at_cell (i : Cell m) (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    i = cell m a b ↔ i.1.val = a ∧ i.2.val = b := by
  simp [cell, Prod.ext_iff, Fin.ext_iff, min_eq_left ha, min_eq_left hb]

/-- Positive steps without wrapping. -/
def right (m a b : ℕ) := (cell m a b, cell m (a + 1) b)
def up (m a b : ℕ) := (cell m a b, cell m a (b + 1))

/-- Horizontal and vertical wrap contacts. -/
def east (m b : ℕ) := (cell m m b, cell m 0 b)
def north (m a : ℕ) := (cell m a m, cell m a 0)

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

/-- The schedule needs only mark incidences and the home block. -/
structure Seams (l : Layout V E (Cell m) Bool) : Prop where
  large : 0 < m
  root : l.home = cell m 0 0
  eastward : ∀ j ≤ m, ∀ d, l.Uses (east m j) d ↔ d = false
  northward : ∀ i ≤ m, ∀ d, l.Uses (north m i) d ↔ d = true
  along : ∀ i < m, ∀ j ≤ m, ∀ d, ¬l.Uses (right m i j) d
  across : ∀ i ≤ m, ∀ j < m, ∀ d, ¬l.Uses (up m i j) d

/-- Transfer the vertical winding to the top row, then copy it along
that row, stopping one block short of the corner. -/
def topRow (k : ℕ) (d : Bool) (i : Cell m) : Prop :=
  if d then i.2.val = m ∧ i.1.val ≤ k else i.1.val = 0 ∧ i.2.val = 0

/-- The first vertical step moves the horizontal winding, the remaining
steps copy it. This time the last step includes the corner. -/
def rightCol (k : ℕ) (d : Bool) (i : Cell m) : Prop :=
  if d then i.2.val = m ∧ i.1.val < m
  else i.1.val = m ∧ i.2.val ≤ k ∧ (i.2.val = 0 → k = 0)

/-- The horizontal winding remains only above the current step. -/
def dropping (k : ℕ) (d : Bool) (i : Cell m) : Prop :=
  if d then i.2.val = m ∧ i.1.val < m else i.1.val = m ∧ k < i.2.val

/-- After the corner, only the vertical winding remains. -/
def ending (k : ℕ) (d : Bool) (i : Cell m) : Prop :=
  if d then i.2.val = m ∧ k < i.1.val else False

end LGT.SquareTorus.Tile.Grid

end
