/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Reads

/-!
# Grouping the updates of links by tiles

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Let `p ≥ 1`. Cutting both coordinates into intervals of `p` points, the last one
possibly shorter, divides the torus into at most `chunks L p ^ 2` tiles, where
`chunks L p = (L - 1) / p + 1`.

A gauge transformation is applied first at the sources and then at the targets of the links. The
update of a link `e` at one end `v` uses the register `e` and the register with the gauge at `v`,
which is a link that starts at `v` (`deps r c e`). The updates are collected in groups according to
the tile of the vertex `v`, and not of the link, so that a link between two tiles belongs to the
tile of the end in question. All registers of one group start within distance one of a vertex of the
tile. So they have distance at most `2 p` from each other, and one gate of this diameter can do all
updates of the group.

## Main definitions

* `LGT.QuantumDouble.Forest.address`, `LGT.QuantumDouble.Forest.block`: the tile of a vertex and of
  an end of a link.

## Main results

* `LGT.QuantumDouble.Forest.block_count`: the number of groups.
* `LGT.QuantumDouble.Forest.small`: the diameter of a group.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

variable {p b : ℕ} {e f z : (ZMod L × ZMod L) × Bool} {c : Bool}

/-- The tile of side `p` that contains the vertex `v`, given by the numbers of its two intervals. -/
def address (p : ℕ) (v : 𝒱) := (bucket p v.1, bucket p v.2)

/-- The tile of side `p` that contains the target of `e` for `c = true`, and the source for
`c = false`. -/
def block (p : ℕ) (c : Bool) (e : ℰ) := address p (endpoint c e)

/-- The chosen ends of the links in a set lie in at most `chunks L p ^ 2` tiles. -/
theorem block_count (S : Finset ℰ) (p : ℕ) (c : Bool) :
    (S.image (block p c)).card ≤ chunks L p ^ 2 := by
  simpa [sq] using card_le_univ (S.image (block p c))

/-- Every register used by the update at `e` starts at distance at most one from the chosen end
of `e`. -/
theorem near_center (hz : z ∈ deps r c e) :
    (linkGeometry L).dist z (endpoint c e, false) ≤ 1 := by
  rcases mem_insert.1 hz with rfl | h
  · rw [(linkGeometry L).symm]
    cases c
    · exact ((linkGeometry L).refl _).trans_le (by decide)
    exact unit_step _
  rw [(mem_useAt.1 h).2]
  exact ((linkGeometry L).refl (endpoint c e, false)).trans_le (by decide)

/-- Let `p ≥ 1` and `2 p ≤ t`. If the chosen ends of all links in `S` lie in one tile of side
`p`, then the registers used by the updates at these links have distance at most `t` from
each other. -/
theorem small (hp : 0 < p) (ht : 2 * p ≤ t) (r : ℕ) (c : Bool)
    (S : Finset ℰ) (i : ℰ) (h : ∀ e ∈ S, block p c e = block p c i) :
    Small (linkGeometry L) t (S.biUnion (deps r c)) := by
  intro x hx y hy
  obtain ⟨e, he, hxe⟩ := mem_biUnion.1 hx
  obtain ⟨f, hf, hyf⟩ := mem_biUnion.1 hy
  obtain ⟨ha, hb⟩ := Prod.mk.inj ((h e he).trans (h f hf).symm)
  let u := (endpoint c e, false)
  let v := (endpoint c f, false)
  have huv : (linkGeometry L).dist u v ≤ (p - 1) + (p - 1) :=
    Nat.add_le_add (chunk_diam hp (congrArg Fin.val ha)) (chunk_diam hp (congrArg Fin.val hb))
  have hxu : (linkGeometry L).dist x u ≤ 1 := near_center hxe
  have hvy : (linkGeometry L).dist v y ≤ 1 := by rw [(linkGeometry L).symm]; exact near_center hyf
  exact ((linkGeometry L).triangle x u y).trans ((Nat.add_le_add hxu
    (((linkGeometry L).triangle u v y).trans (Nat.add_le_add huv hvy))).trans (by omega))

end LGT.QuantumDouble.Forest

end
