/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquarePatch.Regions

/-!
# Paths along rows and columns, and the connected frame of a square

On the torus `LGT.squareTorus L` with the vertices `(x, y)`, `x, y : ZMod L`, a link `((x, y), b)`
starts at `(x, y)` and leads to `(x + 1, y)` for `b = false` and to `(x, y + 1)` for `b = true`. Fix
a vertex `o` and a length `s ≥ 1` with `4 s + 1 ≤ L` (`LGT.SquarePatch.Fits L s`). The local
coordinates `(i, j)` of a vertex, or of the starting point of a link, are the representatives in
`{0, …, L - 1}` of the differences of its coordinates from those of `o` modulo `L`
(`LGT.SquarePatch.col o`, `LGT.SquarePatch.row o`).

For a set `A` of links, `(squareTorus L).Linked A v w` means that a path from `v` to `w` uses only
links of `A`, in either direction. This file has the straight paths along a row
(`LGT.SquarePatch.across`) and along a column (`LGT.SquarePatch.upward`), and shows that the frame
of the square `1 ≤ i, j ≤ 2 s + 1` is connected: each vertex on its boundary is joined to the corner
`(1, 1)` by the links `LGT.SquarePatch.rail o s`, those with both ends in the square that start at a
vertex on its boundary.

## Main results

* `LGT.SquarePatch.across`, `LGT.SquarePatch.upward` — straight paths.
* `LGT.SquarePatch.connected` — the boundary of the square is joined to its corner.
-/

open LGT.SquareTorus (pos)
open Finset

noncomputable section

namespace LGT.SquarePatch

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {A : Finset ((ZMod L × ZMod L) × Bool)}

omit [NeZero L] in
/-- If `A` contains the horizontal links between `(i, j)` and `(m, j)`, `i ≤ m`, then these two
vertices are joined by a path in `A`. -/
theorem across (h : i ≤ m) (he : ∀ k, i ≤ k → k < m → (pos o k j, false) ∈ A) :
    (squareTorus L).Linked A (pos o i j) (pos o m j) := by
  refine Lattice.Linked.chain (fun k ↦ pos o k j) h (fun k hi hm ↦ ?_)
  rw [← dst_east]
  exact Lattice.Linked.single _ (he k hi hm)

omit [NeZero L] in
/-- If `A` contains the vertical links between `(i, j)` and `(i, n)`, `j ≤ n`, then these two
vertices are joined by a path in `A`. -/
theorem upward (h : j ≤ n) (he : ∀ k, j ≤ k → k < n → (pos o i k, true) ∈ A) :
    (squareTorus L).Linked A (pos o i j) (pos o i n) := by
  refine Lattice.Linked.chain (fun k ↦ pos o i k) h (fun k hj hn ↦ ?_)
  rw [← dst_north]
  exact Lattice.Linked.single _ (he k hj hn)

/-- The vertex with local coordinates `1 ≤ i, j ≤ 2 s + 1` is in the square. -/
theorem in_disk (h : Fits L s) (hi : 1 ≤ i) (hi' : i ≤ 2 * s + 1)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * s + 1) : pos o i j ∈ disk o s := by
  obtain ⟨_, _⟩ := h
  rw [mem_disk, col_pos (by omega), row_pos (by omega)]
  exact ⟨hi, hi', hj, hj'⟩

/-- In the lowest and in the highest row of the square, each vertex is joined to the first vertex
of its row by links of the frame. -/
theorem rim_row (h : Fits L s) (hi : 1 ≤ i) (hi' : i ≤ 2 * s + 1)
    (hj : j = 1 ∨ j = 2 * s + 1) :
    (squareTorus L).Linked (rail o s) (pos o 1 j) (pos o i j) := by
  refine across hi fun k hk hk' ↦ mem_filter.2 ⟨?_, ?_, ?_⟩
  · obtain ⟨_, _⟩ := h
    rw [mem_rim]
    simp only [col_pos (show k < L by omega), row_pos (show j < L by omega)]
    omega
  · exact in_disk h hk (by omega) (by omega) (by omega)
  rw [dst_east]
  exact in_disk h (by omega) (by omega) (by omega) (by omega)

/-- In the first and in the last column of the square, each vertex is joined to the lowest vertex
of its column by links of the frame. -/
theorem rim_col (h : Fits L s) (hi : i = 1 ∨ i = 2 * s + 1)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * s + 1) :
    (squareTorus L).Linked (rail o s) (pos o i 1) (pos o i j) := by
  refine upward hj fun k hk hk' ↦ mem_filter.2 ⟨?_, ?_, ?_⟩
  · obtain ⟨_, _⟩ := h
    rw [mem_rim]
    simp only [col_pos (show i < L by omega), row_pos (show k < L by omega)]
    omega
  · exact in_disk h (by omega) (by omega) hk (by omega)
  rw [dst_north]
  exact in_disk h (by omega) (by omega) (by omega) (by omega)

/-- Each vertex on the boundary of the square is joined to the corner `(1, 1)` by links of the
frame inside the square. -/
theorem connected (h : Fits L s) (hv : v ∈ disk o s)
    (he : col o v = 1 ∨ row o v = 1 ∨ col o v = 2 * s + 1 ∨ row o v = 2 * s + 1) :
    (squareTorus L).Linked (rail o s) (pos o 1 1) v := by
  obtain ⟨hi, hi', hj, hj'⟩ := mem_disk.1 hv
  conv_rhs => rw [← pos_coord o v]
  by_cases hx : col o v = 1 ∨ col o v = 2 * s + 1
  · exact (rim_row h hi hi' (.inl rfl)).trans (rim_col h hx hj hj')
  exact (rim_col h (.inl rfl) hj hj').trans (rim_row h hi hi' (by omega))

end LGT.SquarePatch

end
