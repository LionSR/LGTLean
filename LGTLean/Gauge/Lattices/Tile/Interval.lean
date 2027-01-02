/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareSurface
import Mathlib.Data.Fintype.Card

/-!
# Dividing a cyclic coordinate into intervals

Let `L ≥ 1` and `r ≥ 1`. The residues modulo `L`, represented by `0, …, L - 1`, are divided into
the intervals `[r i, min (r i + r, L))` with `i = 0, …, m`, `m = (L - 1) / r` rounded down. All
have length `r` except possibly the last, which may consist of one point. In Lean
`i : LGT.SquareTorus.Tile.Axis L r`; `index r x` is the interval of `x`, `low i` its first point,
and `stop i` its end as a natural number, not included. A residue is a side coordinate (`Side r x`)
if it is the first or the last point of its interval.

This file has the arithmetic of this division: `low i` has the representative `r i`, and
`index r x = i` if and only if `r i ≤ x < stop i`.

## Main definitions

* `LGT.SquareTorus.Tile.Axis` — the numbers of the intervals.
* `LGT.SquareTorus.Tile.index`, `LGT.SquareTorus.Tile.low`, `LGT.SquareTorus.Tile.stop` — the
  interval of a residue, and the two ends of an interval.
* `LGT.SquareTorus.Tile.next` — the cyclically next interval.

## Main results

* `LGT.SquareTorus.Tile.bounds`, `LGT.SquareTorus.Tile.belongs` — membership in an interval.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

/-- The numbers `0, …, (L - 1) / r` of the intervals of length `r` in `{0, …, L - 1}`. -/
abbrev Axis (L r : ℕ) := Fin ((L - 1) / r + 1)

/-- The number `⌊x / r⌋` of the interval of `x`. -/
def index (r : ℕ) (x : ZMod L) : Axis L r :=
  ⟨x.val / r, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt x.val_lt))⟩

/-- The first point `r i` of the interval `i`. -/
def low (i : Axis L r) : ZMod L := (r * i.val : ℕ)

/-- The end `min L (r i + r)` of the interval `i`, as a natural number; it is not in the interval.
-/
def stop (i : Axis L r) : ℕ := min L (r * i.val + r)

/-- The interval of the residue of `stop i`. It is the interval `i + 1`, or the interval `0` if `i`
is the last one. -/
def next (i : Axis L r) := index r (stop i : ZMod L)

variable {x y : ZMod L} {i : Axis L r}

/-- The first point of the interval `i` has the representative `r i`. -/
theorem low_val (hr : 0 < r) (i : Axis L r) : (low i).val = r * i.val := by
  have hn : 0 < L := NeZero.pos _
  have ht := (Nat.le_div_iff_mul_le hr).1 (Nat.le_of_lt_succ i.isLt)
  rw [Nat.mul_comm] at ht
  exact ZMod.val_natCast_of_lt (by omega)

/-- The first point of the interval `i` is in the interval `i`. -/
theorem low_index (hr : 0 < r) (i : Axis L r) : index r (low i) = i := by
  ext
  change (low i).val / r = _
  rw [low_val hr, Nat.mul_div_cancel_left _ hr]

/-- A residue in the interval `i` has a representative in `[r i, stop i)`. -/
theorem bounds (hr : 0 < r) {x : ZMod L} (h : index r x = i) :
    r * i.val ≤ x.val ∧ x.val < stop i := by
  subst i
  have := Nat.div_add_mod x.val r
  have := Nat.mod_lt x.val hr
  have := x.val_lt
  simp only [stop, index]
  omega

/-- A residue with a representative in `[r i, stop i)` is in the interval `i`. -/
theorem belongs (hr : 0 < r) (ha : r * i.val ≤ x.val) (hb : x.val < stop i) :
    index r x = i := by
  obtain ⟨hc, hd⟩ := bounds hr (rfl : index r x = index r x)
  unfold stop at hb hd
  refine Fin.ext (le_antisymm ?_ ?_)
  · by_contra! h
    have ht := Nat.mul_le_mul_left r (show i.val + 1 ≤ (index r x).val from h)
    rw [Nat.mul_succ] at ht
    omega
  by_contra! h
  have ht := Nat.mul_le_mul_left r (show (index r x).val + 1 ≤ i.val from h)
  rw [Nat.mul_succ] at ht
  omega

/-- If the representative of `x` is less than `L - 1`, then `x + 1 ≠ 0`. -/
theorem step_ne_zero (hx : x.val + 1 < L) : x + 1 ≠ 0 := by
  intro h
  rcases SquareSurface.val_add_one_eq x with he | he
  · rw [h, ZMod.val_zero] at he
    omega
  exact hx.ne he.2

end LGT.SquareTorus.Tile

end
