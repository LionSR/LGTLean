/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Boundary

/-!
# Induction along the intervals of a cyclic coordinate

Let `L ≥ 1` and `r ≥ 1`. The residues modulo `L`, represented by `0, …, L - 1`, are divided into
the intervals `[r i, min (r i + r, L))` with `i = 0, …, m`, `m = (L - 1) / r` rounded down. All
have length `r` except possibly the last, which may consist of one point. In Lean
`i : LGT.SquareTorus.Tile.Axis L r`; `index r x` is the interval of `x`, `low i` its first point,
and `stop i` its end as a natural number, not included. A residue is a side coordinate (`Side r x`)
if it is the first or the last point of its interval.

Two facts are used to connect vertices of the torus. Each point of an interval is reached from its
first point by steps `x → x + 1` inside the interval, so that a property preserved by these steps
holds at all points or at none (`LGT.SquareTorus.Tile.along`). The first point of an interval other
than the interval `0` is reached by one step from a side coordinate in an earlier interval, without
passing from `L - 1` to `0` (`LGT.SquareTorus.Tile.bridge`).

## Main results

* `LGT.SquareTorus.Tile.along` — induction inside an interval.
* `LGT.SquareTorus.Tile.bridge` — the step into an interval from an earlier one.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

variable {x y : ZMod L} {i : Axis L r}

/-- Let `P x ↔ P (x + 1)` whenever `x` and `x + 1` are in the interval `i` and `x + 1 ≠ 0`. Then
`P` holds at a point of the interval if and only if it holds at its first point. -/
theorem along (hr : 0 < r) (P : ZMod L → Prop)
    (h : ∀ x, index r x = i → index r (x + 1) = i → x + 1 ≠ 0 →
      (P x ↔ P (x + 1))) (hx : index r x = i) : P x ↔ P (low i) := by
  suffices ∀ n, ∀ x : ZMod L, x.val ≤ n → index r x = i → (P x ↔ P (low i)) from
    this _ x le_rfl hx
  intro n
  induction n with
  | zero =>
    intro y hy hi
    by_cases he : y = low i
    · rw [he]
    have := prev_val (back hr hi he).1
    omega
  | succ n ih =>
    intro y hy hi
    by_cases he : y = low i
    · rw [he]
    obtain ⟨hn, hb⟩ := back hr hi he
    have hv := prev_val hn
    have ht := h _ hb (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at ht
    exact ht.symm.trans (ih _ (by omega) hb)

/-- If `i` is not the interval of `0`, then its first point is not `0`, and the residue before it
is a side coordinate in an interval of smaller number. -/
theorem bridge (hr : 0 < r) (hi : i ≠ index r 0) :
    low i ≠ 0 ∧ Side r (low i - 1) ∧ (index r (low i - 1)).val < i.val := by
  have hn : low i ≠ 0 := fun h ↦ hi ((low_index hr i).symm.trans (congrArg _ h))
  have hv := prev_val hn
  rw [low_val hr] at hv
  have hp : (index r (low i - 1)).val < i.val := by
    obtain ⟨ha, -⟩ := bounds hr
      (rfl : index r (low i - 1) = index r (low i - 1))
    by_contra! ht
    have := Nat.mul_le_mul_left r ht
    omega
  refine ⟨hn, .inr (last_step hr (.inr ?_)), hp⟩
  rw [sub_add_cancel, low_index hr]
  exact fun h ↦ hp.ne (congrArg Fin.val h.symm)

/-- A residue that is not a side coordinate is not `0`. -/
theorem interior_pos (h : ¬Side r x) : x ≠ 0 := fun he ↦ h (he ▸ side_zero)

/-- If `x` is not a side coordinate, then `x + 1 ≠ 0`. -/
theorem interior_next (hr : 0 < r) (h : ¬Side r x) : x + 1 ≠ 0 :=
  ((step_sides hr x).resolve_right (fun hh ↦ h hh.1)).1

end LGT.SquareTorus.Tile

end
