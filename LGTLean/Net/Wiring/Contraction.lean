/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Layer
import LGTLean.Net.Wiring.Wires
import LGTLean.Net.Crossing.RankOne

/-!
# Bounding Schmidt ranks by cuts of the wiring graph

Let `c` be a circuit on the finite set of wires `V`, whose layers may depend on earlier outcomes,
and `z` a branch of it, that is, a sequence of outcomes. Suppose that along the branch every gate
acts on at most `a` wires, where `a > 0`, and every wire leaving a layer has dimension at most `χ`
(`Fits a χ c z`). Then there is a wiring graph `d` (`QuantumCircuit.Wiring.Diagram`), whose nodes
are the gates, the single wires idle in a layer, and the output ends of the wires, such that for
every two-coloring `p` of its nodes

    rank across the cut of the outputs ≤ χ ^ (split edges) · rank across the cut of the inputs.

Here the output of the branch is cut according to the colors of the output nodes, the input
according to those of the input nodes, and an edge is split if its ends have different colors. The
graph depends on the branch only, not on the matrices of the gates or the input. It satisfies

    (edges) + |V| = (nodes) + ∑ over the gates, (arity - 1),

and has degrees at most `2a`. For a product input the last factor is at most one.

The graph is built by induction, adding the first layer with `Diagram.prepend` and using the rank
inequality for one layer.

## Main definitions

* `QuantumCircuit.Wiring.Fits`.

## Main results

* `QuantumCircuit.Wiring.contraction`: the inequality for arbitrary inputs.
* `QuantumCircuit.Wiring.branch_diagram`: product inputs.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Wiring

variable {V : Type} [Fintype V] [DecidableEq V] {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  {a χ : ℕ}

/-- Along the branch `z` every gate acts on at most `a` wires, and every wire leaving a layer has
dimension at most `χ`. -/
def Fits (a χ : ℕ) : {X Z : V → Type} → (c : Circuit Γ G X Z) → c.Index → Prop
  | _, _, Circuit.done _, _ => True
  | _, _, Circuit.step (Y := Y) L next, z =>
    (∀ b ∈ L.cells, (Γ.cell b).card ≤ a) ∧
      (∀ v, Fintype.card (Y v) ≤ χ) ∧ Fits a χ (next z.1) z.2

/-- If `0 < a` and `Fits a χ c z`, there is a wiring graph `d` with
`d.Budget a (work (joinCost Γ) c z)` such that, for all matrices of the gates, all inputs `u` and
all two-colorings `p` of the nodes, the cut rank of the output of the branch `z` along the colors
of the output nodes is at most `χ ^ splits d.ends p` times that of `u` along the colors of the
input nodes. -/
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

/-- Let `u` be a multiple of the output of the branch `z` on a product input, where `0 < a` and
`Fits a χ c z`. There is a wiring graph `d` with `d.Budget a (work (joinCost Γ) c z)` such that
the cut rank of `u` along the colors of the output nodes is at most `χ ^ splits d.ends p` for
every two-coloring `p`. -/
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
