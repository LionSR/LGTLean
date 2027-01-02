/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquarePatch.Positions

/-!
# A square region with a frame and two paths leaving it

On the torus `LGT.squareTorus L` with the vertices `(x, y)`, `x, y : ZMod L`, a link `((x, y), b)`
starts at `(x, y)` and leads to `(x + 1, y)` for `b = false` and to `(x, y + 1)` for `b = true`. Fix
a vertex `o` and a length `s ≥ 1` with `4 s + 1 ≤ L` (`LGT.SquarePatch.Fits L s`). The local
coordinates `(i, j)` of a vertex, or of the starting point of a link, are the representatives in
`{0, …, L - 1}` of the differences of its coordinates from those of `o` modulo `L`
(`LGT.SquarePatch.col o`, `LGT.SquarePatch.row o`).

Around `o` there are the following sets. The square `disk o s` consists of the vertices with
`1 ≤ i, j ≤ 2 s + 1`. All links considered start in `box o s`, `0 ≤ i, j ≤ 3 s + 1`; those that
also end there are `core o s`. The frame `rim o s` consists of the links that start on or next to
the boundary of the square and contains all links that enter or leave it; its links with both ends
in the square are `rail o s`. Two paths lead from the centre `(s + 1, s + 1)` of the square to the
vertex `(3 s + 1, 3 s + 1)` outside: one to the right and then upwards, contained in `east o s`,
the other upwards and then to the right, contained in `north o s`. They leave the square on
different sides. Copies of the region are placed at a distance of at least `pitch s = 4 s + 1`.

## Main definitions

* `LGT.SquarePatch.disk` — the vertices of the square.
* `LGT.SquarePatch.box`, `LGT.SquarePatch.core` — all links of the region.
* `LGT.SquarePatch.rim`, `LGT.SquarePatch.rail` — the frame of the square.
* `LGT.SquarePatch.east`, `LGT.SquarePatch.north` — links that contain the two paths.
-/

open Finset

noncomputable section

namespace LGT.SquarePatch

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-- The distance `4 s + 1` between the origins of two regions. A region uses `3 s + 2` coordinates
in each direction, which leaves a gap of length `s` to the next one. -/
def pitch (s : ℕ) := 4 * s + 1

/-- The torus is large enough for one region of parameter `s`. -/
structure Fits (L s : ℕ) : Prop where
  /-- The parameter is positive. -/
  pos : 0 < s
  /-- The side of the torus is at least the distance `4 s + 1` of two regions. -/
  space : 4 * s + 1 ≤ L

/-- The vertices of the square `1 ≤ i, j ≤ 2 s + 1` in local coordinates. -/
def disk (o : 𝒱) (s : ℕ) := univ.filter fun v ↦
  1 ≤ col o v ∧ col o v ≤ 2 * s + 1 ∧ 1 ≤ row o v ∧ row o v ≤ 2 * s + 1

/-- All links that start at a vertex with local coordinates `0 ≤ i, j ≤ 3 s + 1`. -/
def box (o : 𝒱) (s : ℕ) := univ.filter fun e : ℰ ↦
  col o e.1 ≤ 3 * s + 1 ∧ row o e.1 ≤ 3 * s + 1

/-- The frame of the square: the links that start at a vertex with `0 ≤ i, j ≤ 2 s + 1` for which
`i ≤ 1`, `j ≤ 1`, `i = 2 s + 1` or `j = 2 s + 1`. It contains the links that enter the square from
the left and from below. -/
def rim (o : 𝒱) (s : ℕ) := univ.filter fun e : ℰ ↦
  col o e.1 ≤ 2 * s + 1 ∧ row o e.1 ≤ 2 * s + 1 ∧
    (col o e.1 ≤ 1 ∨ row o e.1 ≤ 1 ∨ col o e.1 = 2 * s + 1 ∨ row o e.1 = 2 * s + 1)

/-- The links of the frame with both ends in the square. -/
def rail (o : 𝒱) (s : ℕ) := (rim o s).filter fun e ↦
  e.1 ∈ disk o s ∧ (squareTorus L).dst e ∈ disk o s

/-- The links with both ends in the region `0 ≤ i, j ≤ 3 s + 1`. A link that starts on the last
column or row and leaves the region is excluded, also if the region reaches the seam of the torus.
-/
def core (o : 𝒱) (s : ℕ) := (box o s).filter fun e ↦
  (if e.2 then row o e.1 else col o e.1) < 3 * s + 1

/-- The links with both ends in the region start in the region. -/
theorem core_subset : core o s ⊆ box o s := filter_subset _ _

/-- The links of the region that start in the row `j = s + 1` or in the column `i = 3 s + 1`. They
contain the path from the centre of the square to the right and then upwards. -/
def east (o : 𝒱) (s : ℕ) := (core o s).filter fun e ↦
  row o e.1 = s + 1 ∨ col o e.1 = 3 * s + 1

/-- The links of the region that start in the column `i = s + 1` or in the row `j = 3 s + 1`. They
contain the path from the centre of the square upwards and then to the right. -/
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

/-- The links of the frame start in the region. -/
theorem rim_subset : rim o s ⊆ box o s := by
  intro e he
  rw [mem_box]
  rw [mem_rim] at he
  omega

end LGT.SquarePatch

end
