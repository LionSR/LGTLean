/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Interval

/-!
# First and last points of the intervals of a cyclic coordinate

Let `L ≥ 1` and `r ≥ 1`. The residues modulo `L`, represented by `0, …, L - 1`, are divided into
the intervals `[r i, min (r i + r, L))` with `i = 0, …, m`, `m = (L - 1) / r` rounded down. All
have length `r` except possibly the last, which may consist of one point. In Lean
`i : LGT.SquareTorus.Tile.Axis L r`; `index r x` is the interval of `x`, `low i` its first point,
and `stop i` its end as a natural number, not included. A residue is a side coordinate (`Side r x`)
if it is the first or the last point of its interval.

A step from `x` to `x + 1` either stays inside one interval and does not pass from `L - 1` to `0`,
or it leads from a side coordinate to a side coordinate (`LGT.SquareTorus.Tile.step_sides`). If the
interval changes, the new one is the cyclically next interval `next i`
(`LGT.SquareTorus.Tile.across`), and thus depends only on the old interval. For tiles, products of
two intervals, this says that links between different tiles join boundary vertices.

## Main definitions

* `LGT.SquareTorus.Tile.Side` — the first and last points of the intervals.

## Main results

* `LGT.SquareTorus.Tile.step_sides` — steps inside an interval and steps between sides.
* `LGT.SquareTorus.Tile.across` — a step to another interval leads to the next one.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

variable {x y : ZMod L} {i : Axis L r}

/-- `x` is the first or the last point of its interval. -/
def Side (r : ℕ) (x : ZMod L) :=
  x.val = r * (index r x).val ∨ x.val + 1 = stop (index r x)

theorem side_low (hr : 0 < r) (i : Axis L r) : Side r (low i) :=
  .inl (by rw [low_index hr, low_val hr])

theorem side_zero : Side r (0 : ZMod L) :=
  .inl (by simp [index])

/-- If the step from `x` to `x + 1` changes the interval or leads to `0`, then `x` is the last
point of its interval. -/
theorem last_step (hr : 0 < r) (h : x + 1 = 0 ∨ index r (x + 1) ≠ index r x) :
    x.val + 1 = stop (index r x) := by
  obtain ⟨ha, hb⟩ := bounds hr (rfl : index r x = index r x)
  refine le_antisymm hb ?_
  by_contra! he
  have hn := step_ne_zero (he.trans_le (min_le_left _ _))
  have hd := h.resolve_left hn
  exact hd (belongs hr (by rw [LGT.val_add_one_of_ne_zero hn]; omega) (by rwa
      [LGT.val_add_one_of_ne_zero hn]))

/-- If the step from `x` to `x + 1` changes the interval or leads to `0`, then `x + 1` is a side
coordinate. -/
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

/-- The step from `x` to `x + 1` stays in one interval without leading to `0`, or both `x` and
`x + 1` are side coordinates. -/
theorem step_sides (hr : 0 < r) (x : ZMod L) :
    (x + 1 ≠ 0 ∧ index r (x + 1) = index r x) ∨ (Side r x ∧ Side r (x + 1)) := by
  by_cases h : x + 1 = 0 ∨ index r (x + 1) ≠ index r x
  · exact .inr ⟨.inr (last_step hr h), first_step hr h⟩
  push Not at h
  exact .inl h

/-- If `x + 1` is in another interval than `x`, then this is the next interval. -/
theorem across (hr : 0 < r) (h : index r (x + 1) ≠ index r x) :
    index r (x + 1) = next (index r x) := by
  rw [next, ← last_step hr (Or.inr h), Nat.cast_succ, ZMod.natCast_zmod_val]

/-- For `x ≠ 0` the representative of `x - 1` is that of `x` minus one. -/
theorem prev_val (h : x ≠ 0) : (x - 1).val + 1 = x.val := by
  have he := (LGT.val_add_one_of_ne_zero (x := x - 1) (by rwa [sub_add_cancel])).symm
  rwa [sub_add_cancel] at he

/-- If `x` is in the interval `i` and is not its first point, then `x ≠ 0` and `x - 1` is in the
interval `i`. -/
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
