/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Gauge.ForestLeaf

/-!
# The dual of the square lattice on a torus

On the torus `LGT.squareTorus L` the link `((x, y), false)` leads from `(x, y)` to `(x + 1, y)` and
the link `((x, y), true)` from `(x, y)` to `(x, y + 1)`. A face is named by its lower left corner.
The dual lattice `LGT.squareDual L` has the faces as its vertices and the same set of links. Its
link `e` crosses the link `e` of the torus: a horizontal link at `(x, y)` is crossed upwards, from
the face `(x, y - 1)` to `(x, y)`, and a vertical link to the right, from `(x - 1, y)` to `(x, y)`.

Each face `v` has four sides, `LGT.SquareDual.side v s d`: the direction `d` of the link, and
`s = false` for the lower or left side and `s = true` for the upper or right side. For `L = 1`
opposite sides coincide. The main result says that a nonempty set `D` of links without a closed
path in the dual lattice has, outside any given face `o`, a face with exactly one side in `D`. It
is a leaf of the forest `D`.

## Main definitions

* `LGT.squareDual` — the dual lattice.
* `LGT.SquareDual.side` — the four sides of a face.
* `LGT.SquareDual.face` — the two faces at a link.

## Main results

* `LGT.SquareDual.exists_single_side` — a face with exactly one side in a dual forest.
-/

open Finset

noncomputable section

namespace LGT

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-- The dual lattice of the square torus. Its vertices are the faces, named by their lower left
corners. The dual link `e` leads from the face below a horizontal link `e` to the face above it,
and from the face to the left of a vertical link `e` to the face to its right. -/
abbrev squareDual (L : ℕ) : Lattice (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) where
  src e := if e.2 then (e.1.1 - 1, e.1.2) else (e.1.1, e.1.2 - 1)
  dst e := e.1

namespace SquareDual

/-- The side of the face `v` in the direction `d` (`true` for vertical): the lower or left one for
`s = false`, the upper or right one for `s = true`. -/
def side (v : 𝒱) (s d : Bool) : ℰ :=
  (if s then if d then (v.1 + 1, v.2) else (v.1, v.2 + 1) else v, d)

/-- The face at the link `e` in which the dual link starts (`s = true`: below or to the left of
`e`) or ends (`s = false`: above or to the right of `e`). -/
def face (e : ℰ) (s : Bool) : 𝒱 :=
  if s then (squareDual L).src e else (squareDual L).dst e

/-- The side `side v s d` has the face `v` on the side given by `s`. -/
theorem face_side (v : 𝒱) (s d : Bool) : face (side v s d) s = v := by
  cases s <;> cases d <;> simp [face, side]

/-- A link `e` is a side, in its own direction, of each of its two faces. -/
theorem side_face (e : ℰ) (s : Bool) : side (face e s) s e.2 = e := by
  rcases e with ⟨⟨x, y⟩, d⟩
  cases s <;> cases d <;> simp [face, side]

/-- The faces at a link of `D` are ends of links of `D` in the dual lattice. -/
theorem face_mem {e : ℰ} {D : Finset ℰ} (he : e ∈ D) (s : Bool) :
    face e s ∈ (squareDual L).endpoints D := by
  cases s
  · exact Lattice.dst_mem_endpoints (Λ := squareDual L) he
  exact Lattice.src_mem_endpoints (Λ := squareDual L) he

/-- Let `D` be a nonempty set of links that contains no closed path of the dual lattice, and let
`o` be a face. Then some face `v ≠ o` has exactly one of its four sides in `D`, where the sides are
counted as pairs `(s, d)`. -/
theorem exists_single_side [NeZero L] (o : 𝒱) {D : Finset ℰ} (h : (squareDual L).ForestOn D)
    (hn : D.Nonempty) :
    ∃ (v : 𝒱) (s d : Bool), v ≠ o ∧ side v s d ∈ D ∧
      ∀ s' d', side v s' d' ∈ D → s' = s ∧ d' = d := by
  obtain ⟨e, he, hne, h⟩ := h.exists_leaf_avoiding hn o
  have hx : ∃ s, face e s ≠ o ∧ face e s ∉ (squareDual L).endpoints (D.erase e) := by
    rcases h with h | h
    · exact ⟨true, h⟩
    exact ⟨false, h⟩
  obtain ⟨s, ho, hs⟩ := hx
  refine ⟨face e s, s, e.2, ho, by rwa [side_face], fun s' d' h' ↦ ?_⟩
  have he' : side (face e s) s' d' = e := by
    by_contra hdiff
    apply hs
    simpa only [face_side] using face_mem (mem_erase.2 ⟨hdiff, h'⟩) s'
  have h1 : face e s' = face e s := by
    exact (congrArg (face · s') he').symm.trans (face_side _ _ _)
  refine ⟨?_, congrArg Prod.snd he'⟩
  cases s <;> cases s' <;> first | rfl | exact (hne h1).elim | exact (hne h1.symm).elim

end SquareDual

end LGT

end
