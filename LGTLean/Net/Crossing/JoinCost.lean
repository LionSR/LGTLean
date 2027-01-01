/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BranchCost

/-!
# How much work can join disconnected sets of wires?

Each cell is represented by pairs from an arbitrary base wire to the
other wires in the cell. This costs one fewer pair than the cell size,
even when the local dimensions change and controls are adaptive.

This belongs with the circuit model in QICLean.
-/

open Finset Matrix ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]

/-- A spanning star in a nonempty cell. -/
def ties (S : Finset V) : Finset (V × V) :=
  if h : S.Nonempty then (S.erase h.choose).image (Prod.mk h.choose) else ∅

omit [Fintype V] in
theorem card_ties (S : Finset V) : (ties S).card = S.card - 1 := by
  unfold ties
  split_ifs with h
  · rw [card_image_of_injective _ (fun _ _ he ↦ (Prod.mk.inj he).2),
      card_erase_of_mem h.choose_spec]
  simp [not_nonempty_iff_eq_empty.1 h]

omit [Fintype V] in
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

/-- All equality constraints along one branch. Repeated pairs cost nothing extra. -/
def relations : {X Z : V → Type} → (c : Circuit Γ G X Z) → c.Index → Finset (V × V)
  | _, _, Circuit.done _, _ => ∅
  | _, _, Circuit.step L next, z =>
    (L.cells.biUnion fun b ↦ ties (Γ.cell b)) ∪ relations (next z.1) z.2

/-- A single wire cannot join components. -/
def joinCost (Γ : Geometry V) (b : Γ.Cell) := (Γ.cell b).card - 1

omit [Fintype V] in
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
theorem product_of_relations [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ev : Interpretation G) (c : Circuit Γ G X Z) (z : c.Index)
    (h : ∀ e ∈ relations c z, e.1 ∈ D ↔ e.2 ∈ D) (f : ∀ i, X i → ℂ) (α : ℂ) :
    Factors Z D (α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) :=
  (factors_branch ev c z (avoid_relations (C := fun _ : Unit ↦ D) (i := ()) c z h)
    (factors_product _ f)).smul α

end QuantumCircuit.Cut

end
