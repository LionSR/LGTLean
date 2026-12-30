/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareSurface
import Mathlib.Data.Fintype.Card

/-!
# Intervals of a cyclic register

Cut the representatives `[0,L)` into intervals with at most `r`
sites. Keep both endpoints of the last interval even when it is
short. Singleton intervals and singleton tori are permitted.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

/-- One interval index for each group of up to `r` coordinates. -/
abbrev Axis (L r : ℕ) := Fin ((L - 1) / r + 1)

/-- The interval containing a coordinate. -/
def index (r : ℕ) (x : ZMod L) : Axis L r :=
  ⟨x.val / r, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt x.val_lt))⟩

/-- First coordinate in the interval. -/
def low (i : Axis L r) : ZMod L := (r * i.val : ℕ)

/-- One beyond the last coordinate, before reduction modulo `L`. -/
def stop (i : Axis L r) : ℕ := min L (r * i.val + r)

/-- Index across the interval boundary. -/
def next (i : Axis L r) := index r (stop i : ZMod L)

variable {x y : ZMod L} {i : Axis L r}

theorem low_val (hr : 0 < r) (i : Axis L r) : (low i).val = r * i.val := by
  have hn : 0 < L := NeZero.pos _
  have ht := (Nat.le_div_iff_mul_le hr).1 (Nat.le_of_lt_succ i.isLt)
  rw [Nat.mul_comm] at ht
  exact ZMod.val_natCast_of_lt (by omega)

theorem low_index (hr : 0 < r) (i : Axis L r) : index r (low i) = i := by
  ext
  change (low i).val / r = _
  rw [low_val hr, Nat.mul_div_cancel_left _ hr]

theorem bounds (hr : 0 < r) {x : ZMod L} (h : index r x = i) :
    r * i.val ≤ x.val ∧ x.val < stop i := by
  subst i
  have := Nat.div_add_mod x.val r
  have := Nat.mod_lt x.val hr
  have := x.val_lt
  simp only [stop, index]
  omega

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

theorem val_step (hx : x + 1 ≠ 0) : (x + 1).val = x.val + 1 :=
  (SquareSurface.val_add_one_eq x).resolve_right (fun h ↦ hx h.1)

theorem step_ne_zero (hx : x.val + 1 < L) : x + 1 ≠ 0 := by
  intro h
  rcases SquareSurface.val_add_one_eq x with he | he
  · rw [h, ZMod.val_zero] at he
    omega
  exact hx.ne he.2

end LGT.SquareTorus.Tile

end
