/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Cone

/-!
# The size of light cones

A circuit geometry `Γ` on the sites `V` is a family of cells on which gates act, each with a cost.
The depth of a layer is one if it contains a gate of positive cost and zero otherwise, so gates of
cost zero may occur arbitrarily often without increasing the depth. Assume `Fan Γ a`: every cell
has at most `a` sites, and every cell of cost zero has at most one site.

In a layer a site lies in at most one cell. So the light cone of one site through a layer of depth
`e` has at most `a ^ e` sites, and through a list of layers it has at most `a ^ d` sites, where
`d` is the sum of their depths. In particular this holds for the forward light cone of a site
through a unitary circuit of depth `d`, the cone through the layers of the adjoint circuit.

## Main definitions

* `ManyBody.Visibility.Fan`: the bounds on the sizes of the cells.

## Main results

* `ManyBody.Visibility.Fan.layer`: the growth of a set through one layer.
* `ManyBody.Visibility.Fan.card`, `ManyBody.Visibility.Fan.growth`: the cone of one site through a
  list of layers and through a circuit.
-/

open Finset Matrix QuantumCircuit
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {X Y : V → Type} {R S : Finset V} {x y : V}

local notation "𝓛" => Layer Γ KrausGate X X

/-- Every cell has at most `a` sites, every cell of cost zero has at most one site, and `a` is
positive. -/
structure Fan (Γ : QuantumCircuit.Geometry V) (a : ℕ) : Prop where
  /-- The bound `a` is positive. -/
  pos : 0 < a
  /-- A cell has at most `a` sites. -/
  size : ∀ b, (Γ.cell b).card ≤ a
  /-- A cell of cost zero has at most one site. -/
  free : ∀ b, Γ.cost b = 0 → (Γ.cell b).card ≤ 1

variable {a : ℕ}

omit [Fintype V] in
/-- A layer that uses a cell of positive cost has depth one. -/
theorem step_depth (l : Layer Γ KrausGate X Y) {b : Γ.Cell} (hb : b ∈ l.cells) (hp : 0 < Γ.cost b) :
    l.depth = 1 :=
  ite_eq_left ⟨b, mem_filter.2 ⟨hb, hp⟩⟩

omit [Fintype V] in
/-- The light cone of a single site through a layer of depth `e` has at most `a ^ e` sites. -/
theorem Fan.one (h : Fan Γ a) (l : Layer Γ KrausGate X Y) (x : V) :
    (l.lightCone {x}).card ≤ a ^ l.depth := by
  by_cases hm : ∃ b ∈ l.cells, x ∈ Γ.cell b
  · obtain ⟨b, hb, hx⟩ := hm
    have hs : l.lightCone {x} ⊆ Γ.cell b := by
      intro y hy
      rcases mem_union.1 hy with hy | hy
      · rwa [mem_singleton.1 hy]
      obtain ⟨c, hc, hy⟩ := mem_biUnion.1 hy
      obtain ⟨hc, z, hz⟩ := mem_filter.1 hc
      obtain ⟨hz, he⟩ := mem_inter.1 hz
      rw [mem_singleton.1 he] at hz
      have heq : c = b := by
        by_contra hn
        exact disjoint_left.1 (l.pairwiseDisjoint hc hb hn) hz hx
      rwa [← heq]
    refine (card_le_card hs).trans ?_
    rcases (Nat.zero_le (Γ.cost b)).eq_or_lt with hz | hp
    · exact (h.free _ hz.symm).trans (Nat.one_le_pow _ _ h.pos)
    rw [step_depth l hb hp, pow_one]
    exact h.size _
  have hs : l.lightCone {x} ⊆ ({x} : Finset V) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact hy
    obtain ⟨b, hb, _⟩ := mem_biUnion.1 hy
    obtain ⟨hb, z, hz⟩ := mem_filter.1 hb
    obtain ⟨hz, he⟩ := mem_inter.1 hz
    exact (hm ⟨b, hb, mem_singleton.1 he ▸ hz⟩).elim
  exact (card_le_card hs).trans ((card_singleton _).trans_le (Nat.one_le_pow _ _ h.pos))

omit [Fintype V] in
/-- The light cone of `S` through a layer of depth `e` has at most `a ^ e |S|` sites. -/
theorem Fan.layer (h : Fan Γ a) (l : Layer Γ KrausGate X Y) (S : Finset V) :
    (l.lightCone S).card ≤ a ^ l.depth * S.card := by
  have hs : l.lightCone S ⊆ S.biUnion (fun x ↦ l.lightCone {x}) :=
    fun _ hx ↦ mem_biUnion.2 (layer_source l hx)
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const, smul_eq_mul, mul_comm S.card] using
    sum_le_sum (s := S) fun x _ ↦ h.one l x

omit [Fintype V] in
/-- The light cone of a single site through a list of layers has at most `a ^ d` sites, where `d`
is the sum of the depths of the layers. -/
theorem Fan.card (h : Fan Γ a) (ls : List 𝓛) (x : V) :
    (cone ls {x}).card ≤ a ^ (ls.map Layer.depth).sum := by
  induction ls with
  | nil => simp [cone]
  | cons l ls ih =>
    rw [cone, List.map_cons, List.sum_cons, pow_add]
    exact (h.layer _ _).trans (Nat.mul_le_mul_left _ ih)

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The forward light cone of a single site through a unitary circuit `c` has at most
`a ^ c.depth` sites. -/
theorem Fan.growth (h : Fan Γ a) (c : UnitaryCircuit Γ X) (x : V) :
    (cone c.adjoint.layers {x}).card ≤ a ^ c.depth := by
  have he := h.card c.adjoint.layers x
  rwa [← UnitaryCircuit.depth_eq_sum, UnitaryCircuit.depth_adjoint] at he

end ManyBody.Visibility

end
