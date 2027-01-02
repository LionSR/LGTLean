/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.Coloring
import LGTLean.Net.Crossing.JoinCost

/-!
# A product cut separating many pairs of sites

Let `c` be an adaptive circuit on the finite set of sites `V` and `z` one of its branches, a
sequence of outcomes. Let `m` be the sum of `|b| - 1` over the cells `b` used in the branch
(`QuantumCircuit.Cut.work (QuantumCircuit.Cut.joinCost Γ) c z`). Let `a i`, `i ∈ ι`, be pairs of
sites that connect `V`: a function `V → Bool` constant on each pair is constant. Then there are a
set of sites `D` and a set `S` of indices with

    |V| ≤ m + 1 + |S|

such that `D` separates the two sites of `a i` for each `i ∈ S`, and the output of the branch on
any product input is a product between `D` and the other sites. The pairs need have no relation to
the circuit.

The set `D` is one color class of a two-coloring constant on every cell of the branch, obtained
from `QuantumCircuit.Cut.many_disagreements`.

## Main results

* `QuantumCircuit.Cut.product_cut`.
-/

open Finset Matrix ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]

/-- Let the pairs `a i` connect `V`. For every branch `z` of a circuit there are a set `D` of
sites and a set `S` of indices with `|V| ≤ work (joinCost Γ) c z + 1 + |S|` such that `D` contains
exactly one site of each pair `a i`, `i ∈ S`, and every multiple of the output of the branch on a
product input factors across `D`. Here `D` and `S` do not depend on the input or on the matrices
of the gates. -/
theorem product_cut {ι : Type*} (o : V) (a : ι → V × V)
    (ha : ∀ p : V → Bool, (∀ i, p (a i).1 = p (a i).2) → ∀ v, p v = p o)
    (c : Circuit Γ G X Z) (z : c.Index) :
    ∃ (D : Finset V) (S : Finset ι),
      Fintype.card V ≤ work (joinCost Γ) c z + 1 + S.card ∧
      (∀ i ∈ S, ¬ ((a i).1 ∈ D ↔ (a i).2 ∈ D)) ∧
      ∀ [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        (ev : Interpretation G) (f : ∀ i, X i → ℂ) (α : ℂ),
        Factors Z D (α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) := by
  obtain ⟨p, S, hs, hp, ht⟩ := many_disagreements (R := relations c z) o a ha le_rfl
  let D := univ.filter fun v ↦ p v = true
  have h (u v) : (u ∈ D ↔ v ∈ D) ↔ p u = p v := by simp [D]
  refine ⟨D, S, ?_, fun i hi he ↦ ht i hi ((h _ _).1 he), ?_⟩
  · have := card_relations c z
    omega
  intro _ _ ev f α
  exact product_of_relations ev c z (fun e he ↦ (h _ _).2 (hp e he)) f α

end QuantumCircuit.Cut

end
