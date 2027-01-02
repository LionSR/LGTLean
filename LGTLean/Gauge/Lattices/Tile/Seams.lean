/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Lattices.Tile.Parent

/-!
# The tiles of the torus form a periodic grid

The `L × L` torus `LGT.squareTorus L` has the vertices `(x, y)`, `x, y : ZMod L`, and at each
vertex the horizontal link `((x, y), false)` to `(x + 1, y)` and the vertical link `((x, y), true)`
to `(x, y + 1)`. Coordinates are represented by `0, …, L - 1`. For `r ≥ 1` this range is cut into
intervals of `r` points, the last one possibly shorter, with the numbers `0, …, m`,
`m = (L - 1) / r` rounded down (`LGT.SquareTorus.Tile.index`). Products of two intervals are the
tiles. The boundary vertices are those with a coordinate that is the first or the last point of its
interval (`LGT.SquareTorus.Tile.Side`).

The layout `LGT.SquareTorus.Tile.tiles L r` records this structure for the computation of the
values `k (src e) * c (mark e) * (k (dst e))⁻¹` of all links from a gauge transformation `k` with
`k (0, 0) = 1` and two group elements `c false`, `c true`, the winding values. A link that crosses
the periodic seam has a mark, `false` for a horizontal and `true` for a vertical link; on a link
without a mark the middle factor is absent.

The tiles are indexed by `{0, …, m}²`, and this file verifies that they have the seams of a
periodic grid, `LGT.SquareTorus.Tile.Grid.Seams`, if `m ≥ 1`. The links with the mark `false` lead
from the last column of tiles to the first one in the same row of tiles, those with the mark `true`
from the last row to the first one in the same column. Each such pair of tiles is joined by a
marked link between boundary vertices. The last interval may have just one point.

## Main results

* `LGT.SquareTorus.Tile.marked` — the tiles joined by a marked link.
* `LGT.SquareTorus.Tile.local_plain` — links inside a tile have no mark if `m ≥ 1`.
* `LGT.SquareTorus.Tile.seams` — the tiles satisfy `LGT.SquareTorus.Tile.Grid.Seams`.
-/

open Finset LGT.GaugeSweep ManyBody.Routing
open LGT.SquareTorus.Tile.Grid

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r
local notation "𝓂" => (L - 1) / r


variable {z : (Axis L r × Axis L r) × (Axis L r × Axis L r)} {d : Bool}

/-- The residue `-1` is in the last interval. -/
theorem index_last : (index r (-1 : ZMod L)).val = 𝓂 := by
  obtain _ | L := L
  · exact (NeZero.ne 0 rfl).elim
  simp [index, ZMod.val_neg_one]

/-- The residue `0` is in the interval `0`. -/
theorem index_zero : (index r (0 : ZMod L)).val = 0 := by simp [index]

/-- If a link between boundary vertices with the mark `d` leads from the tile `z.1` to the tile
`z.2`, then `z.1` is in the last row and `z.2` in the first row of the same column (`d = true`), or
`z.1` is in the last column and `z.2` in the first column of the same row (`d = false`). -/
theorem marked (h : (ℓ).Uses z d) :
    if d then z.1.2.val = 𝓂 ∧ z.2.2.val = 0 ∧ z.1.1.val = z.2.1.val
    else z.1.1.val = 𝓂 ∧ z.2.1.val = 0 ∧ z.1.2.val = z.2.2.val := by
  obtain ⟨⟨⟨x, y⟩, b⟩, _, h1, h2, hm⟩ := h
  rw [← h1, ← h2]
  cases b
  · by_cases he : x + 1 = 0
    · have hx : x = -1 := eq_neg_of_add_eq_zero_left he
      have hd : d = false := by simpa [tiles, marker, he] using hm.symm
      subst d x
      change (index r (-1 : ZMod L)).val = 𝓂 ∧
        (index r (-1 + 1 : ZMod L)).val = 0 ∧ _ = _
      rw [neg_add_cancel]
      exact ⟨index_last, index_zero, rfl⟩
    simp [tiles, marker, he] at hm
  by_cases he : y + 1 = 0
  · have hy : y = -1 := eq_neg_of_add_eq_zero_left he
    have hd : d = true := by simpa [tiles, marker, he] using hm.symm
    subst d y
    change (index r (-1 : ZMod L)).val = 𝓂 ∧
      (index r (-1 + 1 : ZMod L)).val = 0 ∧ _ = _
    rw [neg_add_cancel]
    exact ⟨index_last, index_zero, rfl⟩
  simp [tiles, marker, he] at hm

/-- If there are at least two intervals, a link between boundary vertices of the same tile has no
mark. -/
theorem local_plain (h : 0 < 𝓂) (e : ℰ) (he : (ℓ).OnCore e) (hh : (ℓ).src e = (ℓ).dst e) :
    (ℓ).mark e = none := by
  cases hm : (ℓ).mark e with
  | none => rfl
  | some d =>
    have ht := marked (z := ((ℓ).src e, (ℓ).src e)) (d := d) ⟨e, he, rfl, hh.symm, hm⟩
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> omega

/-- In each row of tiles, a link with the mark `false` leads from the last tile to the first one. -/
theorem east_mark (hr : 0 < r) (a : ℕ) (ha : a ≤ 𝓂) : (ℓ).Uses (east 𝓂 a) false := by
  let j : Axis L r := ⟨a, Nat.lt_succ_of_le ha⟩
  refine ⟨((-1, low j), false),
    ⟨core.2 (.inr (side_low hr j)), core.2 (.inr (side_low hr j))⟩,
    ?_, ?_, by simp [tiles, marker]⟩
  · exact (at_cell _ _ _ le_rfl ha).2 ⟨index_last, congrArg Fin.val (low_index hr j)⟩
  refine (at_cell _ _ _ (Nat.zero_le _) ha).2 ⟨?_, congrArg Fin.val (low_index hr j)⟩
  change (index r (-1 + 1 : ZMod L)).val = 0
  rw [neg_add_cancel, index_zero]

/-- In each column of tiles, a link with the mark `true` leads from the last tile to the first one.
-/
theorem north_mark (hr : 0 < r) (a : ℕ) (ha : a ≤ 𝓂) : (ℓ).Uses (north 𝓂 a) true := by
  let i : Axis L r := ⟨a, Nat.lt_succ_of_le ha⟩
  refine ⟨((low i, -1), true),
    ⟨core.2 (.inl (side_low hr i)), core.2 (.inl (side_low hr i))⟩,
    ?_, ?_, by simp [tiles, marker]⟩
  · exact (at_cell _ _ _ ha le_rfl).2 ⟨congrArg Fin.val (low_index hr i), index_last⟩
  refine (at_cell _ _ _ ha (Nat.zero_le _)).2 ⟨congrArg Fin.val (low_index hr i), ?_⟩
  change (index r (-1 + 1 : ZMod L)).val = 0
  rw [neg_add_cancel, index_zero]


/-- If `r ≥ 1` and there are at least two intervals, then the tiles have the seams of a periodic
grid. -/
theorem seams (hr : 0 < r) (h : 0 < 𝓂) : Seams (ℓ) := by
  refine ⟨h, (at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)).2
    ⟨index_zero, index_zero⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj d
    refine ⟨fun he ↦ ?_, fun hd ↦ hd.symm ▸ east_mark hr j hj⟩
    cases d
    · rfl
    have ht := marked he
    simp only [east, cell, ↓reduceIte, min_self, Nat.zero_min] at ht
    omega
  · intro i hi d
    refine ⟨fun he ↦ ?_, fun hd ↦ hd.symm ▸ north_mark hr i hi⟩
    cases d
    · have ht := marked he
      simp only [north, cell, Bool.false_eq_true, ↓reduceIte, min_self, Nat.zero_min] at ht
      omega
    rfl
  · intro i hi j _ d he
    have ht := marked he
    cases d <;> simp only [right, cell, Bool.false_eq_true, ↓reduceIte] at ht <;> omega
  intro i _ j hj d he
  have ht := marked he
  cases d <;> simp only [up, cell, Bool.false_eq_true, ↓reduceIte] at ht <;> omega

end LGT.SquareTorus.Tile

end
