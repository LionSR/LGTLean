/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.Root

/-!
# The square torus as one block with one boundary row

The `L × L` torus `LGT.squareTorus L` has the vertices `(x, y)`, `x, y : ZMod L`, and at each
vertex the horizontal link `((x, y), false)` to `(x + 1, y)` and the vertical link `((x, y), true)`
to `(x, y + 1)`. The layout `LGT.SquareTorus.Tile.Rim.loop L` has a single block. Its boundary
vertices are those of the row `y = -1`, the root is `(0, -1)`, and the pivot is the horizontal link
at the root. The horizontal links from the column `x = -1` have the mark `false`, the vertical
links from the row `y = -1` the mark `true`.

This is a layout in the sense of `LGT.GaugeSweep.Layout`, the input of the programs in
`LGTLean.Gauge.Sweep` which compute the values `k (src e) * c (mark e) * (k (dst e))⁻¹` of all
links from a gauge transformation `k`, equal to `1` at the root, and two group elements `c false`,
`c true`. This file verifies the conditions for a layout with one block: it is valid, the boundary
row is connected by horizontal links that do not cross the seam, both marks occur, and there are at
most `L` boundary vertices and `2 L` links between them (all these bounds hold also for `L = 1`).

## Main definitions

* `LGT.SquareTorus.Tile.Rim.loop` — the layout.

## Main results

* `LGT.SquareTorus.Tile.Rim.valid`, `LGT.SquareTorus.Tile.Rim.connected` — the conditions.
* `LGT.SquareTorus.Tile.Rim.size`, `LGT.SquareTorus.Tile.Rim.outgoing` — the size of the boundary.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Rim

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool


/-- The torus as a single block, with the vertices of the row `y = -1` as boundary vertices, the
root `(0, -1)`, and the horizontal link at the root as the pivot. -/
def loop (L : ℕ) [NeZero L] :
    Layout (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) Unit Bool where
  graph := squareTorus L
  root := (0, -1)
  mark := marker
  owner _ := ()
  core := univ.filter fun v ↦ v.2 = -1
  pivot _ := ((0, -1), false)

local notation "ℓ" => loop L

variable {v : ZMod L × ZMod L}

/-- The boundary vertices are those of the row `y = -1`. -/
@[simp] theorem core : v ∈ (ℓ).core ↔ v.2 = -1 := by simp [loop]

/-- The horizontal links of the row `y = -1` are boundary links. -/
theorem line (x : ZMod L) : (ℓ).OnCore ((x, -1), false) :=
  ⟨core.2 rfl, core.2 rfl⟩

/-- The root is a boundary vertex. -/
theorem root : (ℓ).root ∈ (ℓ).core := core.2 rfl

/-- Both marks occur on links. -/
theorem marks : ∀ m, ∃ e, (ℓ).mark e = some m := by
  rintro (_ | _)
  · exact ⟨((-1, -1), false), by simp [loop, marker]⟩
  exact ⟨((0, -1), true), by simp [loop, marker]⟩

/-- The layout is valid. The links with the mark `false` in other rows have the same mark as the
one in the boundary row, and the links with the mark `true` start in the boundary row. -/
theorem valid : (ℓ).Valid := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ line 0, fun e _ ↦ ⟨rfl, fun m hm ↦ ⟨rfl, ?_⟩⟩⟩
  rcases e with ⟨⟨x, y⟩, d⟩
  cases d
  · exact .inr ⟨((x, -1), false), line x, hm⟩
  left
  apply core.2
  by_cases h : y + 1 = 0
  · exact eq_neg_of_add_eq_zero_left h
  simp [loop, marker, h] at hm

/-- The boundary row is connected by its horizontal links that do not cross the seam. -/
theorem connected : (ℓ).Connected := by
  rintro ⟨⟩ P h0 h
  have hL := NeZero.pos L
  let i : Axis L L := ⟨0, Nat.succ_pos _⟩
  have all (x : ZMod L) : index L x = i :=
    Fin.ext (Nat.div_eq_of_lt x.val_lt)
  have edge (x : ZMod L) : P (x, -1) ↔ P (low i, -1) := by
    refine along hL (fun z ↦ P (z, -1)) (fun z _ _ hz ↦ ?_) (all x)
    exact h ((z, -1), false) ((ℓ).mem_outgoing.2 ⟨line _, rfl⟩) rfl (by simp [loop, marker, hz])
  have row (v : 𝒱) (hv : v ∈ (ℓ).bank ()) : P v ↔ P (low i, -1) := by
    have he := core.1 ((ℓ).mem_bank.1 hv).1
    rcases v with ⟨x, y⟩
    change y = -1 at he
    rw [he]
    exact edge _
  obtain ⟨v, hv, hp⟩ := h0
  exact fun w hw ↦ (row w hw).2 ((row v hv).1 hp)

/-- There are at most `L` boundary vertices. -/
theorem size : (ℓ).core.card ≤ L := by
  have hh : (ℓ).core ⊆ univ.image (fun x : ZMod L ↦ (x, -1)) :=
    fun v hv ↦ mem_image.2 ⟨v.1, mem_univ _, by rw [← core.1 hv]⟩
  exact (card_le_card hh).trans (card_image_le.trans_eq (by rw [card_univ, ZMod.card]))

/-- There are at most `2 L` links between boundary vertices. -/
theorem outgoing (i : Unit) : ((ℓ).outgoing i).card ≤ 2 * L := by
  have hh : (ℓ).outgoing i ⊆ (ℓ).core ×ˢ (univ : Finset Bool) :=
    fun _ he ↦ mem_product.2 ⟨((ℓ).mem_outgoing.1 he).1.1, mem_univ _⟩
  refine (card_le_card hh).trans ?_
  rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  exact Nat.mul_le_mul_left _ size

end LGT.SquareTorus.Tile.Rim

end
