/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Layer
import LGTLean.Net.Wiring.Wires
import LGTLean.Net.Crossing.RankOne

/-!
# A rank certificate for each adaptive computation path

Record the actual sizes of all intermediate wire alphabets, independently
of the input. For any bipartition of the gates and output terminals,
every wire crossing contributes at most one dimension factor.

The circuit estimates belong in QICLean with the cut-rank interface.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Wiring

variable {V : Type} [Fintype V] [DecidableEq V] {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  {a χ : ℕ}

/-- On one selected branch all gates have arity at most `a`, and all
wires leaving layers have dimension at most `χ`. -/
def Fits (a χ : ℕ) : {X Z : V → Type} → (c : Circuit Γ G X Z) → c.Index → Prop
  | _, _, Circuit.done _, _ => True
  | _, _, Circuit.step (Y := Y) L next, z =>
    (∀ b ∈ L.cells, (Γ.cell b).card ≤ a) ∧
      (∀ v, Fintype.card (Y v) ≤ χ) ∧ Fits a χ (next z.1) z.2

/-- A single finite graph certifies every cut, simultaneously for all
interpretations of the gates and all input states. -/
theorem contraction (ha : 0 < a) :
    {X Z : V → Type} → [∀ v, Fintype (X v)] → [∀ v, DecidableEq (X v)] →
      (c : Circuit Γ G X Z) → ∀ z, Fits a χ c z →
      ∃ d : Diagram V, d.Budget a (Cut.work (Cut.joinCost Γ) c z) ∧
        ∀ (ev : Interpretation G) (u : Config X → ℂ) (p : d.Node → Bool),
          cutRank (side (p ∘ d.output)) (c.kraus ev z *ᵥ u) ≤
            χ ^ splits d.ends p * cutRank (side (p ∘ d.input)) u
  | _, _, _, _, Circuit.done _, z, _ => by
    refine ⟨Diagram.terminals V, Diagram.terminals_budget ha, fun ev u p ↦ ?_⟩
    have h : splits (Diagram.terminals V).ends p = 0 :=
      (splits_eq_zero ..).2 fun e ↦ Empty.elim e
    rw [Circuit.kraus_done, one_mulVec, h, pow_zero, one_mul]
    exact le_rfl
  | _, _, _, _, Circuit.step L next, z, h => by
    obtain ⟨hsize, hχ, h⟩ := h
    obtain ⟨d, hd, ht⟩ := contraction ha (next z.1) z.2 h
    have hh (i : Parts L) : load (owner L) i ≤ a := by
      rw [load_eq]
      exact owner_size L ha hsize _
    refine ⟨d.prepend (owner_onto L),
      Diagram.Budget.prepend (owner_onto L) hd (card_parts L) hh, fun ev u p ↦ ?_⟩
    rw [Circuit.kraus, ← mulVec_mulVec]
    have hr := layer_rank L ev z.1 (p ∘ Sum.inl) ((p ∘ Sum.inr) ∘ d.input) hχ u
    refine (ht ev _ (p ∘ Sum.inr)).trans ?_
    rw [Diagram.splits_prepend, pow_add, mul_comm (_ ^ _) (_ ^ _), mul_assoc]
    exact Nat.mul_le_mul_left _ hr

variable [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- Product inputs cost no rank, including when the branch is rescaled
after the measurement. -/
theorem branch_diagram (ha : 0 < a) (ev : Interpretation G) (c : Circuit Γ G X Z)
    (z : c.Index) (h : Fits a χ c z) (α : ℂ) (f : ∀ i, X i → ℂ)
    {u : Config Z → ℂ} (he : u = α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) :
    ∃ d : Diagram V, d.Budget a (Cut.work (Cut.joinCost Γ) c z) ∧
      ∀ p : d.Node → Bool, cutRank (side (p ∘ d.output)) u ≤ χ ^ splits d.ends p := by
  obtain ⟨d, hd, ht⟩ := contraction ha c z h
  refine ⟨d, hd, fun p ↦ ?_⟩
  rw [he, ← mulVec_smul]
  refine (ht ev _ p).trans ?_
  exact mul_le_of_le_one_right (Nat.zero_le _) ((Cut.factors_product _ f).smul α).rank

end QuantumCircuit.Wiring

end
