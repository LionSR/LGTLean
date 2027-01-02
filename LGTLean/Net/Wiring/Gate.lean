/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.JoinCost

/-!
# The partition of the sites given by a layer of gates

A layer of a circuit on the finite set of sites `V` consists of gates on pairwise disjoint sets of
sites, the cells, and of operations on the single sites met by no cell, the free sites. The
nonempty cells and the singletons of the free sites partition `V`. The parts are indexed by
`Parts L`, and `owner L v` is the part containing the site `v`. The number of parts satisfies

    |V| = |Parts L| + ∑ over the cells b, (|b| - 1),

so the number of sites minus the number of parts is the cost of the layer in the sense of
`QuantumCircuit.Cut.joinCost`.

## Main definitions

* `QuantumCircuit.Wiring.Parts`, `QuantumCircuit.Wiring.sites`, `QuantumCircuit.Wiring.owner`.

## Main results

* `QuantumCircuit.Wiring.membership`: every site lies in exactly one part.
* `QuantumCircuit.Wiring.card_parts`: the number of parts.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Wiring

variable {V : Type} [DecidableEq V] {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]

variable (L : Layer Γ G X Y)

/-- The parts of the partition: the nonempty cells of the layer and the free sites. -/
abbrev Parts (L : Layer Γ G X Y) :=
  ↥(L.cells.filter fun b ↦ (Γ.cell b).Nonempty) ⊕ L.Free

/-- The set of sites of a part: the cell, or the single free site. -/
def sites : Parts L → Finset V
  | .inl b => Γ.cell b
  | .inr v => {v.val}

omit [GateFamily G] in
theorem sites_nonempty (i : Parts L) : (sites L i).Nonempty := by
  cases i with
  | inl b => exact (mem_filter.1 b.property).2
  | inr v => exact singleton_nonempty _

omit [GateFamily G] in
/-- Every site lies in exactly one part. -/
theorem membership (v : V) : ∃! i, v ∈ sites L i := by
  by_cases h : v ∈ L.cells.biUnion Γ.cell
  · obtain ⟨b, hb, hv⟩ := mem_biUnion.1 h
    refine ⟨.inl ⟨b, mem_filter.2 ⟨hb, v, hv⟩⟩, hv, fun i hi ↦ ?_⟩
    cases i with
    | inl j =>
      have he : j.val = b := by
        by_contra hn
        exact disjoint_left.1 (L.pairwiseDisjoint (mem_filter.1 j.property).1 hb hn) hi hv
      exact congrArg Sum.inl (Subtype.ext he)
    | inr u =>
      exact (u.property ((mem_singleton.1 hi) ▸ h)).elim
  refine ⟨.inr ⟨v, h⟩, mem_singleton_self _, fun i hi ↦ ?_⟩
  cases i with
  | inl j => exact (h (mem_biUnion.2 ⟨j, (mem_filter.1 j.property).1, hi⟩)).elim
  | inr u => exact congrArg Sum.inr (Subtype.ext (mem_singleton.1 hi).symm)

/-- The part containing the site `v`. -/
def owner (v : V) := (membership L v).choose

omit [GateFamily G] in
/-- The part containing `v` is `i` if and only if `v` is one of the sites of `i`. -/
theorem owner_eq (v : V) (i : Parts L) : owner L v = i ↔ v ∈ sites L i :=
  ⟨fun h ↦ h ▸ (membership L v).choose_spec.1,
    fun h ↦ ((membership L v).choose_spec.2 i h).symm⟩

omit [GateFamily G] in
/-- Every part contains a site. -/
theorem owner_onto : Function.Surjective (owner L) := by
  intro i
  obtain ⟨v, hv⟩ := sites_nonempty L i
  exact ⟨v, (owner_eq L v i).2 hv⟩

omit [GateFamily G] in
/-- Two sites of one cell lie in the same part. -/
theorem owner_constant {b : Γ.Cell} (hb : b ∈ L.cells) {u v : V} (hu : u ∈ Γ.cell b)
    (hv : v ∈ Γ.cell b) : owner L u = owner L v := by
  let i : Parts L := .inl ⟨b, mem_filter.2 ⟨hb, u, hu⟩⟩
  exact ((owner_eq L u i).2 hu).trans ((owner_eq L v i).2 hv).symm

variable [Fintype V]

omit [GateFamily G] in
/-- The sites whose part is `i` are the sites of `i`. -/
theorem owner_fiber (i : Parts L) : univ.filter (fun v ↦ owner L v = i) = sites L i := by
  ext v
  simp [owner_eq]

omit [GateFamily G] in
/-- If every cell has at most `a` sites and `a > 0`, every part has at most `a` sites. -/
theorem owner_size {a : ℕ} (ha : 0 < a) (h : ∀ b ∈ L.cells, (Γ.cell b).card ≤ a)
    (i : Parts L) : (univ.filter fun v ↦ owner L v = i).card ≤ a := by
  rw [owner_fiber]
  cases i with
  | inl b => exact h b (mem_filter.1 b.property).1
  | inr v => simpa [sites] using (show 1 ≤ a from ha)

omit [GateFamily G] in
/-- The number of sites is the number of parts plus the sum of `|b| - 1` over the cells `b`. -/
theorem card_parts :
    Fintype.card V = Fintype.card (Parts L) + ∑ b ∈ L.cells, Cut.joinCost Γ b := by
  have h1 : Fintype.card V = ∑ i : Parts L, (sites L i).card := by
    simp_rw [← owner_fiber]
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
  have h2 : ∑ i : Parts L, ((sites L i).card - 1) = ∑ b ∈ L.cells, Cut.joinCost Γ b := by
    rw [Fintype.sum_sum_type]
    simp only [sites, card_singleton, Nat.sub_self, sum_const_zero, add_zero, Cut.joinCost]
    refine (sum_attach (L.cells.filter (fun b ↦ (Γ.cell b).Nonempty))
      (fun b ↦ (Γ.cell b).card - 1)).trans ?_
    refine sum_subset (filter_subset ..) (fun b hb he ↦ ?_)
    have hn : ¬ (Γ.cell b).Nonempty := fun h ↦ he (mem_filter.2 ⟨hb, h⟩)
    simp [not_nonempty_iff_eq_empty.1 hn]
  rw [h1, ← h2, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have := card_pos.2 (sites_nonempty L i)
  omega

end QuantumCircuit.Wiring

end
