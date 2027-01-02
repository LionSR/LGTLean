/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Seams
import LGTLean.Gauge.Lattices.Tile.Cover

/-!
# Neighbouring tiles and the steps of the grid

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

Let `m ≥ 1`. The pairs of different tiles joined by a link between boundary vertices are compared
with the steps on the grid `{0, …, m}²`. Each step to the right or upwards without wrapping is
realized by a link, for example the one that ends at the first point of the new interval
(`LGT.SquareTorus.Tile.grid_tree`). Conversely a link between different tiles leads to the next
interval in one coordinate or crosses the seam, hence its pair of tiles is a step of the grid. So
each pair is a step of the program `LGT.SquareTorus.Tile.Grid.early`, which contains the steps that
move the winding values, or leads from a parent to its child in the spanning tree of the tiles
(`LGT.SquareTorus.Tile.contacts`).

## Main results

* `LGT.SquareTorus.Tile.successor` — a step to another interval leads to the next one.
* `LGT.SquareTorus.Tile.grid_tree` — each step without wrapping is realized by a link.
* `LGT.SquareTorus.Tile.contacts` — each pair of neighbouring tiles is a step of the program or of
  the tree.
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


variable {x : ZMod L}

/-- If `x + 1 ≠ 0` and `x + 1` is in another interval than `x`, then the number of its interval is
larger by one. -/
theorem successor (hr : 0 < r) (hn : x + 1 ≠ 0)
    (hx : index r (x + 1) ≠ index r x) :
    (index r (x + 1)).val = (index r x).val + 1 := by
  have he := LGT.val_add_one_of_ne_zero hn
  have hh : x.val / r ≤ (x + 1).val / r := Nat.div_le_div_right (by omega)
  have ht : (x + 1).val / r < x.val / r + 2 := by
    apply (Nat.div_lt_iff_lt_mul hr).2
    have hb := (Nat.div_lt_iff_lt_mul hr).1 (Nat.lt_succ_self (x.val / r))
    rw [Nat.succ_mul] at hb
    rw [Nat.add_mul, two_mul]
    omega
  have hx' : (x + 1).val / r ≠ x.val / r := fun h ↦ hx (Fin.ext h)
  exact show (x + 1).val / r = x.val / r + 1 by omega

private theorem previous (hr : 0 < r) (i : Axis L r) (hi : 0 < i.val) :
    (index r (low i - 1)).val + 1 = i.val := by
  have hn : i ≠ index r 0 := fun h ↦ hi.ne' ((congrArg Fin.val h).trans index_zero)
  obtain ⟨ha, _, hb⟩ := bridge hr hn
  have hs := successor hr (x := low i - 1) (by rwa [sub_add_cancel])
    (by rw [sub_add_cancel, low_index hr]; exact fun h ↦ hb.ne (congrArg Fin.val h.symm))
  rw [sub_add_cancel, low_index hr] at hs
  exact hs.symm

/-- If `r ≥ 1` and there are at least two intervals, then the tiles have the seams of a periodic
grid, and each step to the right or upwards without wrapping is realized by a link between boundary
vertices. -/
theorem grid_tree (hr : 0 < r) (hm : 0 < 𝓂) : GridTree (ℓ) := by
  refine ⟨seams hr hm, ?_⟩
  rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
  · let i : Axis L r := ⟨x + 1, by omega⟩
    let j : Axis L r := ⟨y, by omega⟩
    have he : (index r (low i - 1)).val = x :=
      Nat.succ.inj (previous hr i (Nat.succ_pos _))
    refine ⟨((low i - 1, low j), false),
      ⟨core.2 (.inr (side_low hr j)), core.2 (.inr (side_low hr j))⟩,
      (at_cell _ _ _ hx.le hy).2 ⟨he, congrArg Fin.val (low_index hr j)⟩, ?_⟩
    change (index r (low i - 1 + 1), index r (low j)) = cell _ _ _
    rw [sub_add_cancel, low_index hr, low_index hr]
    exact (at_cell _ _ _ (by omega) hy).2 ⟨rfl, rfl⟩
  let i : Axis L r := ⟨x, by omega⟩
  let j : Axis L r := ⟨y + 1, by omega⟩
  have he : (index r (low j - 1)).val = y :=
    Nat.succ.inj (previous hr j (Nat.succ_pos _))
  refine ⟨((low i, low j - 1), true),
    ⟨core.2 (.inl (side_low hr i)), core.2 (.inl (side_low hr i))⟩,
    (at_cell _ _ _ hx hy.le).2 ⟨congrArg Fin.val (low_index hr i), he⟩, ?_⟩
  change (index r (low i), index r (low j - 1 + 1)) = cell _ _ _
  rw [sub_add_cancel, low_index hr, low_index hr]
  exact (at_cell _ _ _ hx (by omega)).2 ⟨rfl, rfl⟩


/-- Each ordered pair of different tiles joined by a link between boundary vertices is in `early m`
or consists of a parent and its child. -/
theorem contacts (hr : 0 < r) (hm : 0 < 𝓂) :
    (ℓ).bridges ⊆ early 𝓂 ∪ (grid_tree hr hm).tree.reserved := by
  intro z hz
  obtain ⟨hh, hd⟩ := mem_filter.1 hz
  obtain ⟨⟨⟨x, y⟩, d⟩, _, rfl⟩ := mem_image.1 hh
  apply covered (grid_tree hr hm)
  have hx := (index r x).isLt
  have hy := (index r y).isLt
  cases d
  · change Steps 𝓂 ((index r x, index r y), (index r (x + 1), index r y)) ∨ _
    by_cases h : x + 1 = 0
    · have hu : x = -1 := eq_neg_of_add_eq_zero_left h
      refine .inr (.inl ⟨(index r y).val, by omega, Prod.ext ?_ ?_⟩)
      · exact (at_cell _ _ _ le_rfl (by omega)).2 ⟨hu.symm ▸ index_last, rfl⟩
      exact (at_cell _ _ _ (Nat.zero_le _) (by omega)).2
        ⟨by change (index r (x + 1)).val = 0; rw [h, index_zero], rfl⟩
    have ha := successor hr h (fun he ↦ hd (Prod.ext he.symm rfl))
    have hx' := (index r (x + 1)).isLt
    exact .inl (.inl ⟨(index r x).val, by omega, (index r y).val, by omega,
      Prod.ext ((at_cell _ _ _ (by omega) (by omega)).2 ⟨rfl, rfl⟩)
        ((at_cell _ _ _ (by omega) (by omega)).2 ⟨ha, rfl⟩)⟩)
  change Steps 𝓂 ((index r x, index r y), (index r x, index r (y + 1))) ∨ _
  by_cases h : y + 1 = 0
  · have hu : y = -1 := eq_neg_of_add_eq_zero_left h
    refine .inr (.inr ⟨(index r x).val, by omega, Prod.ext ?_ ?_⟩)
    · exact (at_cell _ _ _ (by omega) le_rfl).2 ⟨rfl, hu.symm ▸ index_last⟩
    exact (at_cell _ _ _ (by omega) (Nat.zero_le _)).2
      ⟨rfl, by change (index r (y + 1)).val = 0; rw [h, index_zero]⟩
  have ha := successor hr h (fun he ↦ hd (Prod.ext rfl he.symm))
  have hy' := (index r (y + 1)).isLt
  exact .inl (.inr ⟨(index r x).val, by omega, (index r y).val, by omega,
    Prod.ext ((at_cell _ _ _ (by omega) (by omega)).2 ⟨rfl, rfl⟩)
      ((at_cell _ _ _ (by omega) (by omega)).2 ⟨rfl, ha⟩)⟩)

end LGT.SquareTorus.Tile

end
