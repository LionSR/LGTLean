/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.JoinCost

/-!
# Sites not touched by the joint gates of a branch

Follow one branch `z` of an adaptive circuit on the finite set of sites `V`, and let `m` be the
sum of `|b| - 1` over the cells `b` used in it. The cells with at least two sites are described by
at most `m` pairs of sites (`QuantumCircuit.Cut.relations`). Removing both sites of each pair
leaves a set `I` with

    |V| ≤ |I| + 2 m.

A subset `D ⊆ I` contains no site of any pair, so the output of the branch on a product input is a
product between `D` and the rest, by `QuantumCircuit.Cut.product_of_relations`.

## Main results

* `QuantumCircuit.Cut.untouched`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]

/-- For every branch `z` there is a set `I` of sites with `|V| ≤ |I| + 2 · work (joinCost Γ) c z`
such that every `D ⊆ I` contains both or neither site of each pair joined along the branch. -/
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
