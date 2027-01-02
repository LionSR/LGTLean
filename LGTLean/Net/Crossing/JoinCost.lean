/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BranchCost

/-!
# The pairs of sites joined along a branch of a circuit

Follow one branch of an adaptive circuit, that is, one sequence of outcomes. A cell with `m` sites
is replaced by `m - 1` pairs, joining one chosen site to each of the others (`ties`). The union
over the branch is a set of pairs `relations c z`, with at most

    work (joinCost Γ) c z = ∑ over the cells b of the branch, (|b| - 1)

elements. If a set of sites `D` contains both or neither of the two sites of each of these pairs,
then no cell of the branch meets both `D` and its complement. So a product input over the sites
gives an output that is a product between `D` and the other sites.

## Main definitions

* `QuantumCircuit.Cut.ties`, `QuantumCircuit.Cut.relations`, `QuantumCircuit.Cut.joinCost`.

## Main results

* `QuantumCircuit.Cut.card_relations`: the bound on the number of pairs.
* `QuantumCircuit.Cut.avoid_relations`, `QuantumCircuit.Cut.product_of_relations`: a set that
  respects the pairs is not crossed, and the output factors across it.
-/

open Finset Matrix ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]

/-- The pairs joining one chosen site of a nonempty set `S` to each other site of `S`; empty if
`S` is empty. -/
def ties (S : Finset V) : Finset (V × V) :=
  if h : S.Nonempty then (S.erase h.choose).image (Prod.mk h.choose) else ∅

omit [Fintype V] in
/-- There are `|S| - 1` such pairs. -/
theorem card_ties (S : Finset V) : (ties S).card = S.card - 1 := by
  unfold ties
  split_ifs with h
  · rw [card_image_of_injective _ (fun _ _ he ↦ (Prod.mk.inj he).2),
      card_erase_of_mem h.choose_spec]
  simp [not_nonempty_iff_eq_empty.1 h]

omit [Fintype V] in
/-- If `D` contains both or neither site of each pair in `ties S`, then `S ⊆ D` or `S` is disjoint
from `D`. -/
theorem ties_agree (h : ∀ e ∈ ties S, e.1 ∈ D ↔ e.2 ∈ D) :
    S ⊆ D ∨ Disjoint S D := by
  by_cases hs : S.Nonempty
  · have ht (i) (hi : i ∈ S) : hs.choose ∈ D ↔ i ∈ D := by
      by_cases he : i = hs.choose
      · rw [he]
      rw [ties, dite_eq_left hs] at h
      exact h (hs.choose, i) (mem_image_of_mem _ (mem_erase.2 ⟨he, hi⟩))
    by_cases hd : hs.choose ∈ D
    · exact .inl fun _ hi ↦ (ht _ hi).1 hd
    exact .inr (disjoint_left.2 fun _ hi he ↦ hd ((ht _ hi).2 he))
  exact .inl (not_nonempty_iff_eq_empty.1 hs ▸ empty_subset D)

/-- The set of all pairs of `ties` for the cells used in the branch `z`. -/
def relations : {X Z : V → Type} → (c : Circuit Γ G X Z) → c.Index → Finset (V × V)
  | _, _, Circuit.done _, _ => ∅
  | _, _, Circuit.step L next, z =>
    (L.cells.biUnion fun b ↦ ties (Γ.cell b)) ∪ relations (next z.1) z.2

/-- The number of sites of a cell minus one. A cell on one site has cost zero. -/
def joinCost (Γ : Geometry V) (b : Γ.Cell) := (Γ.cell b).card - 1

omit [Fintype V] in
/-- The branch joins at most `∑ b, (|b| - 1)` pairs, summed over its cells. -/
theorem card_relations :
    {X Z : V → Type} → (c : Circuit Γ G X Z) → ∀ z,
      (relations c z).card ≤ work (joinCost Γ) c z
  | _, _, Circuit.done _, _ => le_rfl
  | _, _, Circuit.step L next, z => by
    rw [relations, work]
    refine (card_union_le ..).trans (Nat.add_le_add ?_ (card_relations (next z.1) z.2))
    exact card_biUnion_le.trans (sum_le_sum fun _ _ ↦ (card_ties _).le)

variable {ι : Type*} [Fintype ι] {C : ι → Finset V} {i : ι}

omit [Fintype V] in
/-- If `C i` contains both or neither site of each pair joined along the branch `z`, no cell of
the branch crosses `C i`. -/
theorem avoid_relations :
    {X Z : V → Type} → (c : Circuit Γ G X Z) → ∀ z,
      (∀ e ∈ relations c z, e.1 ∈ C i ↔ e.2 ∈ C i) → i ∉ covered C c z
  | _, _, Circuit.done _, _, _ => notMem_empty _
  | _, _, Circuit.step L next, z, h => by
    classical
    rw [relations] at h
    rw [covered]
    intro hi
    rcases mem_union.1 hi with hl | ht
    · obtain ⟨b, hb, h'⟩ := mem_biUnion.1 hl
      exact mem_crossed.1 h' (ties_agree fun e he ↦ h _ (mem_union_left _
        (mem_biUnion.2 ⟨b, hb, he⟩)))
    exact avoid_relations (next z.1) z.2 (fun _ he ↦ h _ (mem_union_right _ he)) ht

omit [Fintype ι] in
/-- If `D` contains both or neither site of each pair joined along the branch `z`, every multiple
of the output of the branch on a product input factors across `D`. -/
theorem product_of_relations [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ev : Interpretation G) (c : Circuit Γ G X Z) (z : c.Index)
    (h : ∀ e ∈ relations c z, e.1 ∈ D ↔ e.2 ∈ D) (f : ∀ i, X i → ℂ) (α : ℂ) :
    Factors Z D (α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) :=
  (factors_branch ev c z (avoid_relations (C := fun _ : Unit ↦ D) (i := ()) c z h)
    (factors_product _ f)).smul α

end QuantumCircuit.Cut

end
