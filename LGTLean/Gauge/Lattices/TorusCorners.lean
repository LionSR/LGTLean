/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusConnectivity

/-!
# A connected family of comparisons at plaquette corners

One comparison joins the two outgoing links. A second joins an
incoming link to the transverse outgoing one. The incoming link
comes from the left, except at column zero where it comes from below.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- Three possible positions of a corner on a face. -/
inductive Bend
  | start
  | right
  | top

/-- The extra bit selects one of the two corners based at the vertex. -/
def bend (i : ℰ) : Bend :=
  if i.2 then if i.1.1 = 0 then .top else .right else .start

/-- The lower left corner of the relevant face. -/
def Bend.base (s : Bend) (v : 𝒱) : 𝒱 :=
  match s with
  | .start => v
  | .right => (v.1 - 1, v.2)
  | .top => (v.1, v.2 - 1)

/-- The two links meeting at the specified corner, horizontal first. -/
def Bend.links (s : Bend) (v : 𝒱) : ℰ × ℰ :=
  match s with
  | .start => ((v, false), (v, true))
  | .right => (((v.1 - 1, v.2), false), (v, true))
  | .top => ((v, false), ((v.1, v.2 - 1), true))

/-- A generating family of pairs of links indexed by two choices per vertex. -/
def cornerPair (i : ℰ) := (bend i).links i.1

/-- A coloring respecting all these comparisons is constant on all links. -/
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
