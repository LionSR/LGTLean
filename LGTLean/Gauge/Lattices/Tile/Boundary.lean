/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Interval

/-!
# Only interval endpoints communicate between blocks

A step that changes interval or crosses the periodic seam has
both ends on the retained boundary. The neighboring interval is
determined by the old interval alone.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

variable {x y : ZMod L} {i : Axis L r}

/-- First or last member of the interval. -/
def Side (r : ℕ) (x : ZMod L) :=
  x.val = r * (index r x).val ∨ x.val + 1 = stop (index r x)

theorem side_low (hr : 0 < r) (i : Axis L r) : Side r (low i) :=
  .inl (by rw [low_index hr, low_val hr])

theorem side_zero : Side r (0 : ZMod L) :=
  .inl (by simp [index])

theorem last_step (hr : 0 < r) (h : x + 1 = 0 ∨ index r (x + 1) ≠ index r x) :
    x.val + 1 = stop (index r x) := by
  obtain ⟨ha, hb⟩ := bounds hr (rfl : index r x = index r x)
  refine le_antisymm hb ?_
  by_contra! he
  have hn := step_ne_zero (he.trans_le (min_le_left _ _))
  have hd := h.resolve_left hn
  exact hd (belongs hr (by rw [LGT.val_add_one_of_ne_zero hn]; omega) (by rwa
      [LGT.val_add_one_of_ne_zero hn]))

theorem first_step (hr : 0 < r) (h : x + 1 = 0 ∨ index r (x + 1) ≠ index r x) :
    Side r (x + 1) := by
  by_cases hn : x + 1 = 0
  · rw [hn]
    exact side_zero
  left
  have hh := LGT.val_add_one_of_ne_zero hn
  obtain ⟨ha, hb⟩ := bounds hr (rfl : index r (x + 1) = index r (x + 1))
  by_contra he
  exact (h.resolve_left hn) (belongs hr (by omega) (by omega) :
    index r x = index r (x + 1)).symm

theorem step_sides (hr : 0 < r) (x : ZMod L) :
    (x + 1 ≠ 0 ∧ index r (x + 1) = index r x) ∨ (Side r x ∧ Side r (x + 1)) := by
  by_cases h : x + 1 = 0 ∨ index r (x + 1) ≠ index r x
  · exact .inr ⟨.inr (last_step hr h), first_step hr h⟩
  push Not at h
  exact .inl h

theorem across (hr : 0 < r) (h : index r (x + 1) ≠ index r x) :
    index r (x + 1) = next (index r x) := by
  rw [next, ← last_step hr (Or.inr h), Nat.cast_succ, ZMod.natCast_zmod_val]

theorem prev_val (h : x ≠ 0) : (x - 1).val + 1 = x.val := by
  have he := (LGT.val_add_one_of_ne_zero (x := x - 1) (by rwa [sub_add_cancel])).symm
  rwa [sub_add_cancel] at he

theorem back (hr : 0 < r) (hx : index r x = i) (hn : x ≠ low i) :
    x ≠ 0 ∧ index r (x - 1) = i := by
  have h0 : (low i).val ≠ x.val := fun h ↦ hn (ZMod.val_injective _ h.symm)
  rw [low_val hr] at h0
  obtain ⟨ha, hb⟩ := bounds hr hx
  have hx' : x ≠ 0 := by intro h; have := (ZMod.val_eq_zero x).mpr h; omega
  have ht := prev_val hx'
  exact ⟨hx', belongs hr (by omega) (by omega)⟩

end LGT.SquareTorus.Tile

end
