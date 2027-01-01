/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Grid
import LGTLean.Gauge.Sweep.JointRelease

/-!
# A spanning tree avoiding the perimeter schedule

Enter most blocks from the left. On the leftmost column and on
the top row enter from below, except for the top right corner.
The two orthogonal perimeter strips are then free for control
transport.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

def parent (i : Cell m) : Cell m :=
  if 0 < i.1.val ∧ (i.2.val < m ∨ i.1.val = m) then cell m (i.1.val - 1) i.2.val
  else cell m i.1.val (i.2.val - 1)

def height (i : Cell m) := i.1.val + i.2.val

def Steps (m : ℕ) (z : Cell m × Cell m) : Prop :=
  (∃ x < m, ∃ y ≤ m, z = right m x y) ∨ (∃ x ≤ m, ∃ y < m, z = up m x y)

theorem dec (h : i ≠ cell m 0 0) : height (parent i) < height i := by
  rw [ne_eq, at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)] at h
  unfold height parent
  split <;> simp only [cell] <;> omega

theorem steps (h : i ≠ cell m 0 0) : Steps m (parent i, i) := by
  rw [ne_eq, at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)] at h
  unfold parent
  split
  · refine .inl ⟨i.1.val - 1, by omega, i.2.val, by omega, Prod.ext rfl ?_⟩
    exact (at_cell i _ _ (by omega) (by omega)).2 ⟨by omega, rfl⟩
  refine .inr ⟨i.1.val, by omega, i.2.val - 1, by omega, Prod.ext rfl ?_⟩
  exact (at_cell i _ _ (by omega) (by omega)).2 ⟨rfl, by omega⟩

/-- An unmarked bundle between nearest neighbors for every step. -/
structure GridTree (l : Layout V E (Cell m) Bool) : Prop extends Seams l where
  witness : ∀ z, Steps m z → ∃ e, l.OnCore e ∧ l.src e = z.1 ∧ l.dst e = z.2

theorem Seams.unmarked (h : Seams l) {e : E} (he : l.OnCore e)
    (hs : Steps m (l.src e, l.dst e)) : l.mark e = none := by
  cases hh : l.mark e with
  | none => rfl
  | some d =>
    have ht : l.Uses (l.src e, l.dst e) d := ⟨e, he, rfl, rfl, hh⟩
    rcases hs with ⟨x, hx, y, hy, hs⟩ | ⟨x, hx, y, hy, hs⟩
    · exact (h.along _ hx _ hy _ (hs ▸ ht)).elim
    exact (h.across _ hx _ hy _ (hs ▸ ht)).elim

def GridTree.tree (h : GridTree l) : l.Tree where
  parent := parent
  height := height
  lower _ hi := dec (by rwa [← h.root])
  anchor _ hi := h.witness _ (steps (by rwa [← h.root]))
  plain i hi e he hs hd := h.toSeams.unmarked he (by rw [hs, hd]; exact steps (h.root ▸ hi))

end LGT.SquareTorus.Tile.Grid

end
