/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Gauge.ForestLeaf

/-!
# Incidence of the square lattice and its dual

Use the same set of links on the two lattices. The end of each dual
link is the base of the original link, viewed as the lower left corner
of a plaquette. Dual steps are positive coordinate steps in the other
direction, as in the definition of the dual link in the signed model.
-/

open Finset

noncomputable section

namespace LGT

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-- The faces adjacent to a horizontal link lie below and above it,
those adjacent to a vertical link to its left and right. -/
abbrev squareDual (L : ℕ) : Lattice (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) where
  src e := if e.2 then (e.1.1 - 1, e.1.2) else (e.1.1, e.1.2 - 1)
  dst e := e.1

namespace SquareDual

/-- The slot `(s,d)` on face `v`. The first bit specifies a dual source
(`true`) or destination, the second the original link direction. -/
def side (v : 𝒱) (s d : Bool) : ℰ :=
  (if s then if d then (v.1 + 1, v.2) else (v.1, v.2 + 1) else v, d)

def face (e : ℰ) (s : Bool) : 𝒱 :=
  if s then (squareDual L).src e else (squareDual L).dst e

theorem face_side (v : 𝒱) (s d : Bool) : face (side v s d) s = v := by
  cases s <;> cases d <;> simp [face, side]

theorem side_face (e : ℰ) (s : Bool) : side (face e s) s e.2 = e := by
  rcases e with ⟨⟨x, y⟩, d⟩
  cases s <;> cases d <;> simp [face, side]

theorem face_mem {e : ℰ} {D : Finset ℰ} (he : e ∈ D) (s : Bool) :
    face e s ∈ (squareDual L).endpoints D := by
  cases s
  · exact Lattice.dst_mem_endpoints (Λ := squareDual L) he
  exact Lattice.src_mem_endpoints (Λ := squareDual L) he

/-- A nonempty dual forest has a plaquette away from the chosen
face meeting it in exactly one of the four slots, counted with repetition. -/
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
