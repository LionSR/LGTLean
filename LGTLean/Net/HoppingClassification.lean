/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingCycle
import LGTLean.Net.HoppingMiddle
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The Lie algebra of hopping on a connected graph

Let `G` be a simple graph on a finite set `V`. For an edge `{i, j}` let
`T_{ij} = σ⁺_i σ⁻_j - σ⁻_i σ⁺_j` be the real antisymmetric hopping matrix on the occupation
configurations, the subsets of `V`. These matrices generate the real Lie algebra
`ManyBody.Hopping.algebra G`, which acts on all particle numbers simultaneously and is contained in
the algebra `ManyBody.numberLie V` of all real antisymmetric matrices that conserve the particle
number.

For a connected graph with at least four vertices, equality holds if and only if `G` contains an odd
cycle and a vertex with at least three neighbours. The remaining cases are

* a path: the algebra is `so(V)`, acting on the exterior powers of `ℝ^V`;
* a cycle: it is `so(V) × so(V)`, acting on the odd and on the even exterior powers;
* a bipartite graph with a vertex of degree at least three: the blocks for `k` and `|V| - k`
  particles are related by a signed particle–hole transformation, which for `2 k = |V|` is a
  condition on the block itself, and the only further condition is that a trace vanishes at half
  filling.

A path or a cycle is described by an order of its vertices, `ManyBody.Hopping.Layout G`, which is
`Closed` for a cycle. This addresses the graph-dependence question in arXiv:2309.15547v4
(Quantum.tex line 267).

## Main results

* `ManyBody.Hopping.full_iff`: the criterion for the full algebra.
* `ManyBody.Hopping.classification`: the four cases.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} {i j k l : V}

omit [Fintype V] [DecidableEq V] in
/-- A graph has a cycle of odd length if and only if it is not bipartite. -/
theorem odd_cycle_iff :
    (∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ Odd w.length) ↔ ¬G.IsBipartite := by
  classical
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
  constructor
  · rintro ⟨x, w, _, ho⟩ h
    exact (Nat.not_even_iff_odd.mpr ho) (h x w)
  intro h
  push Not at h
  let P (n : ℕ) := ∃ (x : V) (w : G.Walk x x), w.length = n ∧ Odd n
  obtain ⟨x, w, hw⟩ := h
  have hex : ∃ n, P n := ⟨_, x, w, rfl, hw⟩
  obtain ⟨v, p, e, ho⟩ := Nat.find_spec hex
  rw [← e] at ho
  have he (u : V) (q : G.Walk u u) (hlt : q.length < p.length) : Even q.length := by
    by_contra ht
    have := Nat.find_min' hex (show P q.length from ⟨u, q, rfl, Nat.not_even_iff_odd.mp ht⟩)
    lia
  have hl : 3 ≤ p.length := by have := p.length_ne_one; rw [Nat.odd_iff] at ho; lia
  refine ⟨v, p, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hl⟩, ho⟩
  have sep {a b : ℕ} (ha : 0 < a) (hb : b ≤ p.length) (hab : a < b)
      (h : p.getVert a = p.getVert b) : False := by
    have e' : (p.drop a).getVert (b - a) = p.getVert a := by
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hab.le, ← h]
    have h₁ := he _ (((p.drop a).take (b - a)).copy rfl e') (by simp; lia)
    have h₂ := he _ ((p.take a).append ((p.drop b).copy h.symm rfl)) (by simp; lia)
    simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.drop_length, SimpleGraph.Walk.length_append, Nat.even_iff] at h₁ h₂
    rw [Nat.odd_iff] at ho
    lia
  apply (SimpleGraph.Walk.IsPath.getVert_injOn_iff p.tail).mp
  intro a ha b hb h
  simp only [Set.mem_Iic, SimpleGraph.Walk.length_tail] at ha hb
  simp only [SimpleGraph.Walk.tail, SimpleGraph.Walk.drop_getVert] at h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (sep (by lia) (by lia) (by lia) h).elim
  · exact hab
  · exact (sep (by lia) (by lia) (by lia) h.symm).elim

/-- If `S` and `T` have the same number of elements, the elementary antisymmetric matrix of the
configurations `S` and `T` conserves the particle number. -/
theorem plane_number {S T : Finset V} (h : S.card = T.card) : plane S T ∈ numberLie V := by
  refine ⟨?_, fun U W hne ↦ ?_⟩
  · ext U W
    rw [Matrix.transpose_apply, Matrix.neg_apply, plane_apply, plane_apply, neg_sub]
    congr 1 <;> refine if_congr ?_ rfl rfl <;> tauto
  rw [plane_apply, ite_eq_right (by grind), ite_eq_right (by grind), sub_zero]

omit [DecidableEq V] in
private theorem four_sites (hn : 4 ≤ Fintype.card V) :
    ∃ i j k l : V, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by lia : 0 < Fintype.card V)
  have e : 2 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    lia
  obtain ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩ := Finset.two_lt_card_iff.mp e
  exact ⟨i, j, k, l, by grind⟩

private theorem wedge_zero (p : Layout G) (A : Matrix V V ℝ)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    p.wedge A {i, j} {k, l} = 0 := by
  simp only [Layout.wedge, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, move]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  rw [ite_eq_right, mul_zero]
  rintro ⟨_, _, e⟩
  have := Finset.ext_iff.mp e i
  have := Finset.ext_iff.mp e j
  grind

/-- If the vertices of `G` can be ordered as a path or a cycle and there are at least four, the
hopping matrices do not generate all antisymmetric matrices that conserve the particle number. -/
theorem Layout.not_full (p : Layout G) (hn : 4 ≤ Fintype.card V) :
    algebra G ≠ numberLie V := by
  obtain ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ := four_sites hn
  intro h
  have e : plane ({i, j} : Finset V) {k, l} ∈ algebra G := by
    rw [h]
    exact plane_number (by rw [Finset.card_pair hij, Finset.card_pair hkl])
  obtain ⟨A, B, _, _, _, eq⟩ := p.upper e
  have t := congrFun (congrFun eq {i, j}) {k, l}
  have ne : ({i, j} : Finset V) ≠ {k, l} := by
    intro eq
    have := Finset.ext_iff.mp eq i
    grind
  simp [Layout.parity, byWeight, wedge_zero p _ hij hik hil hjk hjl, plane_apply, ne] at t

/-- For a bipartite graph with at least four vertices, the hopping matrices do not generate all
antisymmetric matrices that conserve the particle number. -/
theorem not_full_of_bipartite (hn : 4 ≤ Fintype.card V) (h : G.IsBipartite) :
    algebra G ≠ numberLie V := by
  obtain ⟨i, j, _, _, hij, -⟩ := four_sites hn
  let f : G.Coloring Bool := h.toColoring (by simp)
  intro e
  have m : plane ({i} : Finset V) {j} ∈ algebra G := by rw [e]; exact plane_number (by simp)
  have t := (upper (f := f) (by lia) (fun _ _ h ↦ f.valid h) m).1 {i} {j}
  have ne (k : V) : ({i} : Finset V)ᶜ ≠ {k} := by
    intro he
    have := congrArg Finset.card he
    rw [Finset.card_compl, Finset.card_singleton, Finset.card_singleton] at this
    lia
  simp [plane_apply, ne, hij, phase_ne_zero] at t

/-- **Criterion for the full algebra.** For a connected graph with at least four vertices, the
hopping matrices on the edges generate all real antisymmetric matrices that conserve the particle
number if and only if the graph has a cycle of odd length and a vertex with at least three
neighbours. -/
theorem full_iff (hG : G.Connected) (hn : 4 ≤ Fintype.card V) :
    algebra G = numberLie V ↔
      (∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ Odd w.length) ∧ Branching G := by
  rw [odd_cycle_iff]
  refine ⟨fun h ↦ ⟨fun hb ↦ not_full_of_bipartite hn hb h, ?_⟩,
    fun ⟨h, hb⟩ ↦ full_of_branching hG hb h⟩
  by_contra hb
  obtain ⟨p⟩ := exists_layout hG hb
  exact p.not_full hn h

omit [DecidableEq V] in
/-- For a connected graph with an even number of vertices, the product over the vertices of the
signs of a proper two-colouring is the same for all proper two-colourings. -/
theorem phase_independent (hG : G.Connected) (hn : Even (Fintype.card V))
    {f g : V → Bool} (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    (hg : ∀ ⦃i j⦄, G.Adj i j → g i ≠ g j) :
    phase f Finset.univ = phase g Finset.univ := by
  have step : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a = c ↔ b = d) := by decide
  have eq {i j : V} (w : G.Walk i j) : (f i = g i) ↔ (f j = g j) := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (step _ _ _ _ (hf h) (hg h)).trans ih
  obtain ⟨i⟩ := hG.nonempty
  have rel (j : V) := eq (hG.preconnected i j).some
  by_cases h : f i = g i
  · rw [show f = g by funext j; exact (rel j).mp h]
  have e : f = (fun j ↦ !(g j)) := by
    funext j
    have flip : ∀ a b : Bool, a ≠ b → a = (!b) := by decide
    exact flip _ _ (mt (rel j).mpr h)
  rw [e]
  simp [phase, Finset.prod_neg, hn.neg_one_pow]

/-- **Classification of the hopping algebras.** Let `G` be connected with at least four vertices.
Then one of the following holds. (1) `G` is a path, and the algebra consists of the exterior actions
`p.wedge A` of the antisymmetric matrices `A` on `ℝ^V`. (2) `G` is a cycle, and it consists of the
matrices that act as `p.wedge A` for odd and as `p.wedge B` for even particle number, with
independent antisymmetric `A` and `B`. (3) `G` has a vertex with three neighbours and is not
bipartite, and the algebra contains all antisymmetric matrices that conserve the particle number.
(4) `G` has a vertex with three neighbours and a proper two-colouring `f`, and for every vertex `t`
the algebra consists of the matrices `assemble t f X Y` with `Blocks t f X Y`. Here the
antisymmetric matrix `X` acts on one set of each pair `{S, Sᶜ}` and conserves the particle number;
so the blocks below half filling are independent, and they determine those above it. The matrix `Y`
only acts at half filling and satisfies `Yᵀ = -φ(V) Y`, `φ(V) = ±1` the sign `phase f` of `V`, and
`tr Y = 0`. -/
theorem classification (hG : G.Connected) (hn : 4 ≤ Fintype.card V) :
    (∃ p : Layout G, ¬p.Closed ∧ ∀ X, X ∈ algebra G ↔
      ∃ A : Matrix V V ℝ, Aᵀ = -A ∧ X = p.wedge A) ∨
    (∃ p : Layout G, p.Closed ∧ ∀ X, X ∈ algebra G ↔
      ∃ A B : Matrix V V ℝ, Aᵀ = -A ∧ Bᵀ = -B ∧ X = p.parity A B) ∨
    (Branching G ∧ ¬G.IsBipartite ∧ algebra G = numberLie V) ∨
    (Branching G ∧ ∃ f : V → Bool, (∀ ⦃i j⦄, G.Adj i j → f i ≠ f j) ∧
      ∀ t A, A ∈ algebra G ↔ ∃ X Y, Blocks t f X Y ∧ A = assemble t f X Y) := by
  by_cases hb : Branching G
  · right; right
    by_cases h : G.IsBipartite
    · let f : G.Coloring Bool := h.toColoring (by simp)
      exact Or.inr ⟨hb, f, fun _ _ he ↦ f.valid he,
        fun t _ ↦ blocks_iff t hG hb (by lia) (fun _ _ he ↦ f.valid he)⟩
    exact Or.inl ⟨hb, h, full_of_branching hG hb h⟩
  obtain ⟨p⟩ := exists_layout hG hb
  by_cases hc : p.Closed
  · exact Or.inr (Or.inl ⟨p, hc, fun _ ↦ p.cycle hc⟩)
  exact Or.inl ⟨p, hc, fun _ ↦ p.path hc⟩

end ManyBody.Hopping
