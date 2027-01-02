/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Rim
import LGTLean.Gauge.Lattices.Tile.Timing

/-!
# Computing the links of the torus row by row from a boundary row

The `L × L` torus `LGT.squareTorus L` has the vertices `(x, y)`, `x, y : ZMod L`, and at each
vertex the horizontal link `((x, y), false)` to `(x + 1, y)` and the vertical link `((x, y), true)`
to `(x, y + 1)`. The layout `LGT.SquareTorus.Tile.Rim.loop L` has a single block. Its boundary
vertices are those of the row `y = -1`, the root is `(0, -1)`, and the pivot is the horizontal link
at the root. The horizontal links from the column `x = -1` have the mark `false`, the vertical
links from the row `y = -1` the mark `true`.

The links not inside the boundary row are computed in the order of the rows
`y = -1, 0, 1, …, L - 2`: for each row first its horizontal links, then the vertical links that
start in it. In particular the vertical links across the seam, which carry the mark `true`, come
first. For a vertex outside the row `y = -1`, the first link is the vertical link that ends at it,
and the last one the vertical link that starts at it, so that its gauge is needed only while its
row is treated. This is the structure `LGT.GaugeSweep.Layout.Timing`.

## Main definitions

* `LGT.SquareTorus.Tile.Rim.tick` — the time of a link.
* `LGT.SquareTorus.Tile.Rim.pass` — the order with the first and last links of the vertices.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Rim

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "ℓ" => loop L


/-- The time of a link that starts in the row `y`: `2 (y + 1)` for a horizontal link and
`2 (y + 1) + 1` for a vertical link, where the residue `y + 1` is represented in `{0, …, L - 1}`. -/
def tick (e : ℰ) := 2 * (e.1.2 + 1).val + if e.2 then 1 else 0

variable {v : ZMod L × ZMod L} {e : (ZMod L × ZMod L) × Bool}

private theorem incident (h : (ℓ).Incident e v) :
    inLink v = e ∨ torusUp v = e ∨ tick e = 2 * (v.2 + 1).val := by
  rcases e with ⟨⟨x, y⟩, d⟩
  rcases h with rfl | rfl <;> cases d <;>
    simp [inLink, torusUp, loop, squareTorus, tick]

/-- If `v = (x, y)` is not in the row `-1`, the representative of `y + 1` is that of `y` plus one.
-/
theorem step (h : v ∉ (ℓ).core) : (v.2 + 1).val = v.2.val + 1 :=
  LGT.val_add_one_of_ne_zero fun he ↦ h (core.2 (eq_neg_of_add_eq_zero_left he))

/-- The vertical link that ends at `v = (x, y)`, outside the row `-1`, has the time
`2 (y + 1) - 1`. -/
theorem incoming (h : v ∉ (ℓ).core) :
    tick (inLink v) + 1 = 2 * (v.2 + 1).val := by
  simp only [inLink, tick, sub_add_cancel, step h, ↓reduceIte]
  omega

/-- The order of the links by rows, starting with the row `y = -1`. The first link at a vertex
outside this row is the vertical link that ends at it, the last one the vertical link that starts
at it. -/
def pass (L : ℕ) [NeZero L] : (loop L).Timing where
  down := inLink
  up := torusUp
  score := tick
  enters v _ := by simp [inLink, loop, squareTorus]
  leaves _ _ := rfl
  escape v hv := by
    intro h
    have hn := step hv
    have he : v.2 + 1 = v.2 := congrArg Prod.snd h
    rw [he] at hn
    omega
  different v hv := by
    have hh := incoming hv
    intro he
    rw [he] at hh
    change 2 * (v.2 + 1).val + 1 + 1 = 2 * (v.2 + 1).val at hh
    omega
  first v hv e he hn := by
    have hh := incoming hv
    rcases (incident he).resolve_left hn with rfl | h
    · change tick (inLink v) < 2 * (v.2 + 1).val + 1
      omega
    omega
  last v hv e he hn := by
    have hh := incoming hv
    change tick e < 2 * (v.2 + 1).val + 1
    rcases incident he with rfl | h | h
    · omega
    · exact False.elim (hn h)
    omega

end LGT.SquareTorus.Tile.Rim

end
