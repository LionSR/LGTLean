/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Combinatorics.ConnectedSetCount
import QICLean.ManyBody.Dynamics.GraphGrowth

/-!
# Colourings that are injective on the connected sets of bounded size

Let `Γ` be a graph on a finite set of sites in which every ball of radius `R - 1` has at most `N`
sites. Then the sites can be coloured with `N` colours so that two sites of one colour have a
distance of at least `R`, by the greedy colouring of the graph of the pairs at distance less than
`R`. A connected set with at most `R` sites has diameter less than `R`, so the colouring is
injective on it. For a graph of degree at most `g` one can take `N = (g + 1)^{R - 1}`; for a
lattice in `d` dimensions the balls, and hence `N`, grow like `R^d`. The number of sites does not
enter.

The graph used for the terms of an interaction with supports `T_i` is the graph of the pairs
of sites that lie in a common support. The supports are connected in it, and unions of
connected sets that meet are connected. Its degree is at most `g (s - 1)` if every site lies in at
most `g` supports and these have at most `s` sites.

This file mentions no gauge theory and belongs in QICLean. The bound on the balls
(`ManyBody.card_graphBall_le`) and the greedy colouring
(`SimpleGraph.colorable_succ_of_forall_degree_le`) are those of QICLean.

## Main definitions

* `ManyBody.supportGraph` — sites are adjacent when they lie in a common support.
* `ManyBody.IsConnectedIn` — the set induces a connected graph; the empty set is included.

## Main results

* `ManyBody.exists_coloring_injOn` — `N` colours suffice if the balls of radius `R - 1` have at most
  `N` sites.
* `ManyBody.exists_coloring_injOn_of_degree_le` — `(g + 1)^{R - 1}` colours suffice.
* `ManyBody.isConnectedIn_support`, `ManyBody.IsConnectedIn.union`.
* `ManyBody.degree_supportGraph_le`.
-/

open Finset

namespace ManyBody

variable {V : Type*}

/-- **A set of sites is connected in `Γ`**: any two of its sites are joined by a path inside the
set. The empty set is included. -/
def IsConnectedIn (Γ : SimpleGraph V) (Z : Finset V) : Prop :=
  (Γ.induce (Z : Set V)).Preconnected

/-- **The union of two connected sets that meet is connected.** -/
theorem IsConnectedIn.union [DecidableEq V] {Γ : SimpleGraph V} {Z₁ Z₂ : Finset V}
    (h₁ : IsConnectedIn Γ Z₁) (h₂ : IsConnectedIn Γ Z₂) (h : ¬Disjoint Z₁ Z₂) :
    IsConnectedIn Γ (Z₁ ∪ Z₂) := by
  obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp h
  have h3 := (SimpleGraph.induce_union_connected h₁ h₂ ⟨x, hx1, hx2⟩).preconnected
  rw [IsConnectedIn, coe_union]
  exact h3

theorem isConnectedIn_singleton (Γ : SimpleGraph V) (x : V) : IsConnectedIn Γ {x} := by
  rintro ⟨y, hy⟩ ⟨z, hz⟩
  obtain rfl : y = x := by simpa using hy
  obtain rfl : z = y := by simpa using hz
  exact SimpleGraph.Reachable.refl _

/-- Two adjacent sites are connected. -/
theorem isConnectedIn_pair [DecidableEq V] {Γ : SimpleGraph V} {x y : V} (h : Γ.Adj x y) :
    IsConnectedIn Γ {x, y} := by
  rw [IsConnectedIn, coe_pair]
  exact (SimpleGraph.induce_pair_connected_of_adj h).preconnected

/-- Two sites of a connected set with at most `R` sites have a distance of at most `R - 1`. -/
theorem IsConnectedIn.edist_le {Γ : SimpleGraph V} {Z : Finset V} (h : IsConnectedIn Γ Z) {R : ℕ}
    (hR : #Z ≤ R) {x y : V} (hx : x ∈ Z) (hy : y ∈ Z) : Γ.edist x y ≤ (R - 1 : ℕ) := by
  classical
  obtain ⟨p, hp⟩ := (h ⟨x, hx⟩ ⟨y, hy⟩).exists_isPath
  have h1 : p.length < #Z := by simpa using hp.length_lt
  have h2 := (p.map (SimpleGraph.Embedding.induce (Z : Set V)).toHom).edist_le
  rw [SimpleGraph.Walk.length_map] at h2
  exact h2.trans (by exact_mod_cast (by omega : p.length ≤ R - 1))

section Colouring

variable [Fintype V]

/-- **A colouring that is injective on the connected sets with at most `R` sites**, with `N`
colours, if every ball of radius `R - 1` has at most `N` sites. -/
theorem exists_coloring_injOn (Γ : SimpleGraph V) {R N : ℕ}
    (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ χ : V → ℕ, (∀ v, χ v < N) ∧
      ∀ Z, IsConnectedIn Γ Z → #Z ≤ R → Set.InjOn χ (Z : Set V) := by
  classical
  let Δ : SimpleGraph V :=
    { Adj := fun x y ↦ x ≠ y ∧ Γ.edist x y ≤ (R - 1 : ℕ)
      symm := ⟨fun x y h ↦ ⟨h.1.symm, by rw [Γ.edist_comm]; exact h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have h1 : ∀ x, Δ.degree x ≤ N - 1 := fun x ↦ by
    have h2 : Δ.neighborFinset x = (graphBall Γ x (R - 1)).erase x := by
      ext y
      rw [Δ.mem_neighborFinset, mem_erase, mem_graphBall]
      exact and_congr_left' ne_comm
    have hx : x ∈ graphBall Γ x (R - 1) := mem_graphBall.mpr (by simp)
    rw [← Δ.card_neighborFinset_eq_degree, h2, card_erase_of_mem hx]
    exact Nat.sub_le_sub_right (hN x) 1
  obtain ⟨c⟩ := Δ.colorable_succ_of_forall_degree_le h1
  refine ⟨fun v ↦ (c v).val, fun v ↦ ?_, fun Z hZ hZR x hx y hy hxy ↦ ?_⟩
  · have h2 : 0 < N := (card_pos.mpr ⟨v, mem_graphBall.mpr (by simp)⟩).trans_le (hN v)
    have h3 := (c v).isLt
    lia
  · by_contra hne
    exact c.valid (show Δ.Adj x y from ⟨hne, hZ.edist_le hZR hx hy⟩) (Fin.ext hxy)

/-- **The number of colours in terms of the degree**: on a graph of degree at most `g` there is
a colouring with `(g + 1)^{R - 1}` colours that is injective on the connected sets with at most
`R` sites. -/
theorem exists_coloring_injOn_of_degree_le (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {g : ℕ}
    (hg : ∀ x, Γ.degree x ≤ g) (R : ℕ) :
    ∃ χ : V → ℕ, (∀ v, χ v < (g + 1) ^ (R - 1)) ∧
      ∀ Z, IsConnectedIn Γ Z → #Z ≤ R → Set.InjOn χ (Z : Set V) := by
  classical
  exact exists_coloring_injOn Γ fun x ↦ card_graphBall_le Γ g hg x (R - 1)

end Colouring

section Support

variable {ι : Type*} (T : ι → Finset V)

/-- **The graph of a family of supports**: two sites are adjacent when they lie in a common
support. -/
def supportGraph : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ i, x ∈ T i ∧ y ∈ T i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ h ↦ h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {T} in
theorem supportGraph_adj {x y : V} :
    (supportGraph T).Adj x y ↔ x ≠ y ∧ ∃ i, x ∈ T i ∧ y ∈ T i :=
  Iff.rfl

instance [DecidableEq V] [Fintype ι] : DecidableRel (supportGraph T).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- **The supports are connected in their graph.** -/
theorem isConnectedIn_support (i : ι) : IsConnectedIn (supportGraph T) (T i) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  by_cases hxy : x = y
  · subst hxy
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (show (supportGraph T).Adj x y from ⟨hxy, i, hx, hy⟩)

/-- A connected set stays connected in a larger graph. -/
theorem IsConnectedIn.mono {Γ Γ' : SimpleGraph V} (h : Γ ≤ Γ') {Z : Finset V}
    (hZ : IsConnectedIn Γ Z) : IsConnectedIn Γ' Z :=
  SimpleGraph.Preconnected.mono (SimpleGraph.comap_monotone _ h) hZ

/-- **The degree of the graph of the supports** is at most `g (s - 1)` if every site lies in at most
`g` supports and every support has at most `s` sites. -/
theorem degree_supportGraph_le [Fintype V] [DecidableEq V] [Fintype ι] {g s : ℕ}
    (hg : ∀ x, #{i | x ∈ T i} ≤ g) (hs : ∀ i, #(T i) ≤ s) (x : V) :
    (supportGraph T).degree x ≤ g * (s - 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : (supportGraph T).neighborFinset x ⊆
      ({i | x ∈ T i} : Finset ι).biUnion fun i ↦ (T i).erase x := fun y hy ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨hne, i, hx, hy⟩ := hy
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, mem_erase.mpr ⟨hne.symm, hy⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (s - 1) fun i hi ↦ ?_).trans
    (Nat.mul_le_mul_right _ (hg x)))
  rw [card_erase_of_mem (mem_filter.mp hi).2]
  exact Nat.sub_le_sub_right (hs i) 1

end Support

end ManyBody
