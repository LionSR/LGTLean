/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusConnectivity

/-!
# Comparing links of the torus at the corners of faces

On the torus `LGT.squareTorus L` with the vertices `(x, y)`, `x, y : ZMod L`, the link
`((x, y), false)` leads to `(x + 1, y)` and the link `((x, y), true)` to `(x, y + 1)`.

This file selects `2 L²` pairs of links with a common vertex, two for each vertex `v = (x, y)`,
such that the pairs connect all links. The first pair consists of the two links that start at `v`,
which meet at the lower left corner of the face to the upper right of `v`. The second pair, for
`x ≠ 0`, consists of the horizontal link that ends at `v` and the vertical link that starts at `v`
(the lower right corner of a face); for `x = 0` it consists of the horizontal link that starts at
`v` and the vertical link that ends at `v` (the upper left corner of a face). If a function on the
links has equal values on both links of each pair, then it is constant.

## Main definitions

* `LGT.SquareTorus.Bend` — the three kinds of corners.
* `LGT.SquareTorus.cornerPair` — the selected pairs of links.

## Main results

* `LGT.SquareTorus.corner_connected` — the pairs connect all links.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- The corners of a face at which two of its links are compared. -/
inductive Bend
  /-- The lower left corner. -/
  | start
  /-- The lower right corner. -/
  | right
  /-- The upper left corner. -/
  | top

/-- The kind of the pair with the index `(v, b)`: the lower left corner for `b = false`, and for
`b = true` the lower right corner if `v.1 ≠ 0` and the upper left one if `v.1 = 0`. -/
def bend (i : ℰ) : Bend :=
  if i.2 then if i.1.1 = 0 then .top else .right else .start

/-- The lower left corner of the face that has `v` as its corner of the kind `s`. -/
def Bend.base (s : Bend) (v : 𝒱) : 𝒱 :=
  match s with
  | .start => v
  | .right => (v.1 - 1, v.2)
  | .top => (v.1, v.2 - 1)

/-- The two links that meet at the vertex `v` in a corner of the kind `s`, the horizontal one
first. -/
def Bend.links (s : Bend) (v : 𝒱) : ℰ × ℰ :=
  match s with
  | .start => ((v, false), (v, true))
  | .right => (((v.1 - 1, v.2), false), (v, true))
  | .top => ((v, false), ((v.1, v.2 - 1), true))

/-- The selected pairs of links, two for each vertex: the index is `(v, b)` with a vertex `v` and a
bit `b`. -/
def cornerPair (i : ℰ) := (bend i).links i.1

/-- A function on the links with values in `Bool` that has equal values on the two links of each
selected pair is constant. -/
theorem corner_connected (p : ℰ → Bool)
    (h : ∀ i, p (cornerPair i).1 = p (cornerPair i).2) (e : ℰ) :
    p e = p ((0, 0), false) := by
  have h0 (v : 𝒱) : p (v, false) = p (v, true) := h (v, false)
  have hx (x y : ZMod L) (hn : x ≠ 0) : p ((x - 1, y), false) = p ((x, y), false) := by
    have ht := h ((x, y), true)
    simpa only [cornerPair, bend, ite_eq_right hn, ↓reduceIte, Bend.links, ← h0] using ht
  have hy (y : ZMod L) : p ((0, y), false) = p ((0, y - 1), false) := by
    have ht := h ((0, y), true)
    simpa only [cornerPair, bend, ↓reduceIte, Bend.links, ← h0] using ht
  have hb (y) : p ((0, y), false) = p ((0, 0), false) :=
    (cyclic_iff' (fun y ↦ p ((0, y), false) = p ((0, 0), false)) 0
      (fun y _ ↦ by rw [hy y]) 0 y).1 rfl
  rcases e with ⟨⟨x, y⟩, b⟩
  have hh : p ((x, y), false) = p ((0, 0), false) :=
    (cyclic_iff' (fun x ↦ p ((x, y), false) = p ((0, 0), false)) 0
      (fun x hx' ↦ by rw [hx x y hx']) 0 x).1 (hb y)
  cases b
  · exact hh
  exact (h0 _).symm.trans hh

end LGT.SquareTorus

end
