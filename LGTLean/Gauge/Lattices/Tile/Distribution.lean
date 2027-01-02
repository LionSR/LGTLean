/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Grid

/-!
# Sending both windings to the perimeter

The first wrap in each direction transfers its winding symbol to the
opposite side while creating all links of the bundle. Spreading the
symbol uses the unmarked contacts orthogonal to it.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

variable (h : Seams l)

include h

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

theorem rightCol_eq : rightCol (m := m) m = dropping 0 := by
  funext d i
  have := h.large
  apply propext
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte,
    rightCol, dropping]
  omega

variable [Fintype E]

/-- All the directed contacts involved in distribution. -/
def spread (m : ℕ) :=
  (({north m 0} ∪ ((range (m - 1)).image fun i ↦ right m i m)) ∪ {east m 0}) ∪
    (range m).image (up m m)

theorem distribute : l.Flow (2 * m + 1) (spread m) l.atHome (dropping 0) := by
  have h1 := Flow.strip (fun i ↦ right m i m) topRow (fun _ ↦ carry_top h)
  have h2 := Flow.strip (up m m) rightCol (fun _ ↦ carry_right h)
  have hh := (((take_north h).flow.trans h1).trans (take_east h).flow).trans h2
  rw [rightCol_eq h] at hh
  exact hh.mono (by have := h.large; omega)

end LGT.SquareTorus.Tile.Grid

end
