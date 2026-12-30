/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.ZMod.Basic
import LGTLean.Gauge.RegionalPaths
import LGTLean.Gauge.Lattices.SquareTorus

/-!
# Coordinates in a translated square

The parameter `s` is the minimum clearance between the paths and
the opposite sides. A pitch of `4 * s + 1` includes space to separate
different patches. Coordinates count forward from the corner.
-/

open Finset

noncomputable section

namespace LGT.SquarePatch

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-- Coordinates and their inverse in a square based at `o`. -/
def pos (o : 𝒱) (i j : ℕ) : 𝒱 := (o.1 + i, o.2 + j)

/-- First local coordinate. -/
def col (o v : 𝒱) : ℕ := ZMod.val (v.1 - o.1)

/-- Second local coordinate. -/
def row (o v : 𝒱) : ℕ := ZMod.val (v.2 - o.2)

theorem pos_coord (o v : 𝒱) : pos o (col o v) (row o v) = v := by
  simp [pos, col, row]

omit [NeZero L] in
theorem col_pos (hi : i < L) : col o (pos o i j) = i := by
  simp [pos, col, ZMod.val_natCast_of_lt hi]

omit [NeZero L] in
theorem row_pos (hj : j < L) : row o (pos o i j) = j := by
  simp [pos, row, ZMod.val_natCast_of_lt hj]

omit [NeZero L] in
theorem dst_east (o : 𝒱) (i j : ℕ) :
    (squareTorus L).dst (pos o i j, false) = pos o (i + 1) j := by
  simp [pos, add_assoc]

omit [NeZero L] in
theorem dst_north (o : 𝒱) (i j : ℕ) :
    (squareTorus L).dst (pos o i j, true) = pos o i (j + 1) := by
  simp [pos, add_assoc]

private theorem step (x y : ZMod L) :
    (x + 1 - y).val = (x - y).val + 1 ∨
      ((x + 1 - y).val = 0 ∧ (x - y).val + 1 = L) := by
  rw [add_sub_right_comm, ← ZMod.natCast_zmod_val (x - y), ← Nat.cast_succ,
    ZMod.val_natCast, ZMod.val_natCast]
  have h := ZMod.val_lt (x - y)
  rw [Nat.mod_eq_of_lt h]
  rcases (show (x - y).val + 1 ≤ L by omega).eq_or_lt with he | he
  · right
    simp [he]
  left
  exact Nat.mod_eq_of_lt he

/-- Away from wraparound the coordinates change by zero or one. -/
theorem col_step (o : 𝒱) (e : ℰ) :
    col o ((squareTorus L).dst e) = col o e.1 ∨ col o ((squareTorus L).dst e) = col o e.1 + 1 ∨
      (col o ((squareTorus L).dst e) = 0 ∧ col o e.1 + 1 = L) := by
  rcases e with ⟨v, _ | _⟩
  · exact .inr (step _ _)
  exact .inl rfl

theorem row_step (o : 𝒱) (e : ℰ) :
    row o ((squareTorus L).dst e) = row o e.1 ∨ row o ((squareTorus L).dst e) = row o e.1 + 1 ∨
      (row o ((squareTorus L).dst e) = 0 ∧ row o e.1 + 1 = L) := by
  rcases e with ⟨v, _ | _⟩
  · exact .inl rfl
  exact .inr (step _ _)

end LGT.SquarePatch

end
