/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.Coloring
import LGTLean.Net.Crossing.JoinCost

/-!
# Many simultaneous separated pairs across a product cut

For the actual path through an adaptive circuit, separate sites
according to a two-coloring which is constant on every gate that
occurred. The pair tests can be chosen independently of the circuit.

This belongs with the circuit model in QICLean.
-/

open Finset Matrix ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]

/-- Separate many comparisons at once while keeping a product across the cut. -/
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
