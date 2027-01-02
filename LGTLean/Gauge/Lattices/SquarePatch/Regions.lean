/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquarePatch.Positions

/-!
# Two elbows on opposite sides of a square

The occupied coordinates run from zero through `3s + 1`. The
inner vertex is `(s + 1, s + 1)`. Both routes end at the outer vertex
`(3s + 1, 3s + 1)`.
-/

open Finset

noncomputable section

namespace LGT.SquarePatch

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-- Spacing including a gap of at least `s` to the next tile. -/
def pitch (s : ℕ) := 4 * s + 1

/-- Sufficient space to place a single tile without wraparound in
the chosen coordinate system. -/
structure Fits (L s : ℕ) : Prop where
  pos : 0 < s
  space : 4 * s + 1 ≤ L

/-- Sites in the interior of the square cut. -/
def disk (o : 𝒱) (s : ℕ) := univ.filter fun v ↦
  1 ≤ col o v ∧ col o v ≤ 2 * s + 1 ∧ 1 ≤ row o v ∧ row o v ≤ 2 * s + 1

/-- All links in the envelope, including the outermost row and column. -/
def box (o : 𝒱) (s : ℕ) := univ.filter fun e : ℰ ↦
  col o e.1 ≤ 3 * s + 1 ∧ row o e.1 ≤ 3 * s + 1

/-- Measurement region. The bottom and left sides also include
links entering the disk. -/
def rim (o : 𝒱) (s : ℕ) := univ.filter fun e : ℰ ↦
  col o e.1 ≤ 2 * s + 1 ∧ row o e.1 ≤ 2 * s + 1 ∧
    (col o e.1 ≤ 1 ∨ row o e.1 ≤ 1 ∨ col o e.1 = 2 * s + 1 ∨ row o e.1 = 2 * s + 1)

/-- Control links which are never modified by a twist. -/
def rail (o : 𝒱) (s : ℕ) := (rim o s).filter fun e ↦
  e.1 ∈ disk o s ∧ (squareTorus L).dst e ∈ disk o s

/-- Keep links whose endpoints both lie in the square. Even when
the last tile reaches the seam this excludes a winding link. -/
def core (o : 𝒱) (s : ℕ) := (box o s).filter fun e ↦
  (if e.2 then row o e.1 else col o e.1) < 3 * s + 1

theorem core_subset : core o s ⊆ box o s := filter_subset _ _

/-- Row followed by column. -/
def east (o : 𝒱) (s : ℕ) := (core o s).filter fun e ↦
  row o e.1 = s + 1 ∨ col o e.1 = 3 * s + 1

/-- Column followed by row. -/
def north (o : 𝒱) (s : ℕ) := (core o s).filter fun e ↦
  col o e.1 = s + 1 ∨ row o e.1 = 3 * s + 1

theorem mem_disk : v ∈ disk o s ↔
    1 ≤ col o v ∧ col o v ≤ 2 * s + 1 ∧ 1 ≤ row o v ∧ row o v ≤ 2 * s + 1 := by
  simp [disk]

theorem mem_box : e ∈ box o s ↔ col o e.1 ≤ 3 * s + 1 ∧ row o e.1 ≤ 3 * s + 1 := by
  simp [box]

theorem mem_rim : e ∈ rim o s ↔
    col o e.1 ≤ 2 * s + 1 ∧ row o e.1 ≤ 2 * s + 1 ∧
      (col o e.1 ≤ 1 ∨ row o e.1 ≤ 1 ∨ col o e.1 = 2 * s + 1 ∨ row o e.1 = 2 * s + 1) := by
  simp [rim]

theorem rim_subset : rim o s ⊆ box o s := by
  intro e he
  rw [mem_box]
  rw [mem_rim] at he
  omega

end LGT.SquarePatch

end
