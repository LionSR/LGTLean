/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareDual
import LGTLean.Gauge.SpanningForest

/-!
# Sets of links without closed paths on the torus and its dual

On the torus `LGT.squareTorus L` with the vertices `(x, y)`, `x, y : ZMod L`, the link
`((x, y), false)` leads to `(x + 1, y)` and the link `((x, y), true)` to `(x, y + 1)`. The dual
lattice `LGT.squareDual L` has the faces as its vertices and the same set of links, where the dual
link `e` joins the two faces at the link `e`. For a set `D` of links consider two conditions: `D`
is a forest in both lattices (`LGT.SquareTorus.TwoForests`), and `D` is moreover a spanning tree of
both (`LGT.SquareTorus.TreeCut`). Each lattice has `L²` vertices, hence a forest has at most
`L² - 1` links, and a forest with `L² - 1` links is a spanning tree. Since the torus has `2 L²`
links, the complement of a simultaneous spanning tree has two links more than the tree.

## Main definitions

* `LGT.SquareTorus.TwoForests` — forests in both lattices.
* `LGT.SquareTorus.TreeCut` — spanning trees of both lattices.

## Main results

* `LGT.SquareTorus.TwoForests.card` — a forest in both lattices has at most `L² - 1` links.
* `LGT.SquareTorus.TreeCut.compl_size` — the complement of a spanning tree of both lattices.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- The links of `D` contain no closed path in the torus and none in the dual lattice. -/
def TwoForests (D : Finset ℰ) : Prop :=
  (squareTorus L).ForestOn D ∧ (squareDual L).ForestOn D

/-- A subset of a forest in both lattices is one too. -/
theorem TwoForests.mono {S : Finset ℰ} (hD : TwoForests D) (hs : S ⊆ D) :
    TwoForests S := ⟨hD.1.mono hs, hD.2.mono hs⟩

/-- A forest in both lattices has at most `L² - 1` links. -/
theorem TwoForests.card (hD : TwoForests D) : D.card ≤ L ^ 2 - 1 := by
  by_cases hn : D.Nonempty
  · have h := (hD.1.card_lt hn).trans_le (card_le_univ _)
    rw [Fintype.card_prod, ZMod.card, ← sq] at h
    omega
  simp [not_nonempty_iff_eq_empty.1 hn]

/-- `D` is a forest in both lattices with `L² - 1` links, that is, a spanning tree of the torus and
of the dual lattice. -/
def TreeCut (D : Finset ℰ) : Prop := TwoForests D ∧ D.card + 1 = L ^ 2

omit [NeZero L] in
/-- A spanning tree of both lattices has `L² - 1` links. -/
theorem TreeCut.size (h : TreeCut D) : D.card = L ^ 2 - 1 := by
  rw [← h.2, Nat.add_sub_cancel]

/-- The number of links of a spanning tree plus one is the number of vertices. -/
theorem TreeCut.card_vertices (h : TreeCut D) : D.card + 1 = Fintype.card 𝒱 := by
  rw [h.2, Fintype.card_prod, ZMod.card, sq]

/-- The complement of a spanning tree of both lattices has two links more than the tree. -/
theorem TreeCut.compl_size (h : TreeCut D) : Dᶜ.card = D.card + 2 := by
  rw [card_compl, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool,
    ← sq, ← h.2]
  omega

end LGT.SquareTorus

end
