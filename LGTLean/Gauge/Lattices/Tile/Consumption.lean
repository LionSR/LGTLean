/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Distribution

/-!
# Clearing the winding values

At the corner the horizontal wrap uses the last copy of one
winding value and moves the other value to its last destination.
The vertical wraps can now finish the computation.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

variable (h : Seams l)

include h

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
theorem ending_eq : ending (m := m) m = emptyPacket := by
  funext d i
  cases d <;> simp [ending, emptyPacket]
  omega

/-- Remaining contacts on which a winding value is needed. -/
def clear (m : ℕ) :=
  ((range (m - 1)).image (fun i ↦ east m (i + 1)) ∪ {east m m}) ∪
    (range m).image (fun i ↦ north m (i + 1))

variable [Fintype E]

theorem consume : l.Flow (2 * m) (clear m) (dropping 0) emptyPacket := by
  have h1 := Flow.strip (fun i ↦ east m (i + 1)) dropping (fun _ ↦ drop_east h)
  have h2 := Flow.strip (fun i ↦ north m (i + 1)) ending (fun _ ↦ drop_north h)
  have hh := (h1.trans (corner h).flow).trans h2
  rw [ending_eq] at hh
  exact hh.mono (by have := h.large; omega)

end LGT.SquareTorus.Tile.Grid

end
