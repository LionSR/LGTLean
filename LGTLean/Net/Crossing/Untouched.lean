/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.JoinCost

/-!
# All subcuts among wires untouched by joint gates

Deleting both endpoints of each equality constraint leaves at least
the number of wires minus twice the join cost. Every subset of the
remaining wires factors off the rest, on the actual selected branch.

This belongs with the circuit model in QICLean.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]

theorem untouched (c : Circuit Γ G X Z) (z : c.Index) :
    ∃ I : Finset V, Fintype.card V ≤ I.card + 2 * work (joinCost Γ) c z ∧
      ∀ D ⊆ I, ∀ e ∈ relations c z, e.1 ∈ D ↔ e.2 ∈ D := by
  let T := relations c z
  let J := T.image Prod.fst ∪ T.image Prod.snd
  have h : J.card ≤ 2 * work (joinCost Γ) c z := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_relations c z))
      (card_image_le.trans (card_relations c z)))
  refine ⟨Jᶜ, ?_, fun D hd e he ↦ ?_⟩
  · rw [card_compl]
    omega
  have hf : e.1 ∉ D := fun h ↦ mem_compl.1 (hd h) (mem_union_left _ (mem_image_of_mem _ he))
  have hs : e.2 ∉ D := fun h ↦ mem_compl.1 (hd h) (mem_union_right _ (mem_image_of_mem _ he))
  simp [hf, hs]

end QuantumCircuit.Cut

end
