/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.LayerCut

/-!
# The cuts crossed along one branch of an adaptive circuit

In a circuit each layer may depend on the outcomes of the earlier ones. A branch `z` is a complete
sequence of outcomes; it determines the layers that are applied and a Kraus matrix `K_z`. Let
`C i`, `i ∈ ι`, be sets of sites, each viewed as a cut. This file follows the cuts along a branch.

* `covered C c z` is the set of cuts crossed by some gate of the branch. A vector that is a
  product across a cut not in this set is mapped by `K_z` to a product across the same cut. No
  hypothesis on the gates is made: they may change dimensions and need not preserve the trace.
* `work w c z` is the sum of a cost `w b` over the cells `b` used in the branch. If each cell
  crosses at most `w b` of the cuts, then `|covered C c z| ≤ work w c z`. If also
  `w b ≤ t · cost b`, this is at most `t` times the gate count of the circuit, which is the cost
  of its most expensive branch.

## Main definitions

* `QuantumCircuit.Cut.covered`, `QuantumCircuit.Cut.work`.

## Main results

* `QuantumCircuit.Cut.covered_card_le`, `QuantumCircuit.Cut.work_le_gateCount`,
  `QuantumCircuit.Cut.covered_gateCount_le`: the counting bounds.
* `QuantumCircuit.Cut.factors_branch`: uncrossed product cuts stay product cuts.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  {ι : Type*} [Fintype ι] {C : ι → Finset V} {i : ι} {u : Config X → ℂ}

open scoped Classical in
/-- The indices of the cuts crossed by some cell used in the branch `z` of the circuit. -/
def covered (C : ι → Finset V) :
    {X Z : V → Type} → (c : Circuit Γ G X Z) → c.Index → Finset ι
  | _, _, Circuit.done _, _ => ∅
  | _, _, Circuit.step L next, z => layer C L ∪ covered C (next z.1) z.2

/-- The sum of the costs `w b` over all layers of the branch `z` and all cells `b` used in them. -/
def work (w : Γ.Cell → ℕ) : {X Z : V → Type} → (c : Circuit Γ G X Z) → c.Index → ℕ
  | _, _, Circuit.done _, _ => 0
  | _, _, Circuit.step L next, z => (∑ b ∈ L.cells, w b) + work w (next z.1) z.2

omit [Fintype V] in
/-- Multiplying the cost of every cell by `t` multiplies the cost of the branch by `t`. -/
theorem work_mul (w : Γ.Cell → ℕ) (t : ℕ) :
    {X Z : V → Type} → (c : Circuit Γ G X Z) → ∀ z,
      work (fun b ↦ w b * t) c z = work w c z * t
  | _, _, Circuit.done _, _ => by simp [work]
  | _, _, Circuit.step L next, z => by
    rw [work, work, work_mul w t (next z.1) z.2, Nat.add_mul, sum_mul]

omit [Fintype V] [GateFamily G] in
private theorem layer_card_le {w : Γ.Cell → ℕ} (L : Layer Γ G X Y)
    (h : ∀ b, (crossed C (Γ.cell b)).card ≤ w b) :
    (layer C L).card ≤ ∑ b ∈ L.cells, w b := by
  classical
  exact card_biUnion_le.trans (sum_le_sum fun b _ ↦ h b)

omit [Fintype V] in
/-- If each cell `b` crosses at most `w b` of the cuts, a branch crosses at most `work w c z` of
them. -/
theorem covered_card_le {w : Γ.Cell → ℕ} (h : ∀ b, (crossed C (Γ.cell b)).card ≤ w b) :
    {X Z : V → Type} → (c : Circuit Γ G X Z) → ∀ z, (covered C c z).card ≤ work w c z
  | _, _, Circuit.done _, _ => le_rfl
  | _, _, Circuit.step L next, z => by
    classical
    exact (card_union_le _ _).trans
      (Nat.add_le_add (layer_card_le L h) (covered_card_le h (next z.1) z.2))

/-- If `w b ≤ cost b · t` for every cell, the cost of each branch is at most `t` times the gate
count of the circuit. -/
theorem work_le_gateCount {w : Γ.Cell → ℕ} {t : ℕ} (h : ∀ b, w b ≤ Γ.cost b * t) :
    {X Z : V → Type} → (c : Circuit Γ G X Z) → ∀ z, work w c z ≤ c.gateCount * t
  | _, _, Circuit.done _, _ => by simp [work, Circuit.gateCount]
  | _, _, Circuit.step L next, z => by
    have h1 : ∑ b ∈ L.cells, w b ≤ L.gateCount * t := by
      rw [Layer.gateCount_eq_sum, sum_mul]
      exact sum_le_sum fun b _ ↦ h b
    have h2 : (next z.1).gateCount ≤ univ.sup fun i ↦ (next i).gateCount :=
      le_sup (f := fun i ↦ (next i).gateCount) (mem_univ _)
    change _ ≤ (L.gateCount + univ.sup fun i ↦ (next i).gateCount) * t
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 ((work_le_gateCount h (next z.1) z.2).trans (Nat.mul_le_mul_right _ h2))

/-- If each cell crosses at most `cost b · t` of the cuts, every branch crosses at most `t` times
the gate count of them. -/
theorem covered_gateCount_le {t : ℕ}
    (h : ∀ b, (crossed C (Γ.cell b)).card ≤ Γ.cost b * t) (c : Circuit Γ G X Z) (z : c.Index) :
    (covered C c z).card ≤ c.gateCount * t :=
  (covered_card_le h c z).trans (work_le_gateCount (fun _ ↦ le_rfl) c z)

/-- If no gate of the branch `z` crosses the cut `C i` and `u` factors across `C i`, then the
image of `u` under the Kraus matrix of `z` factors across `C i`. -/
theorem factors_branch (ev : Interpretation G) :
    {X Z : V → Type} → [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
      (c : Circuit Γ G X Z) → ∀ z, i ∉ covered C c z →
        ∀ {u : Config X → ℂ}, Factors X (C i) u → Factors Z (C i) (c.kraus ev z *ᵥ u)
  | _, _, _, _, Circuit.done _, _, _, _, hu => by rw [Circuit.kraus_done, one_mulVec]; exact hu
  | _, _, _, _, Circuit.step L next, z, hi, _, hu => by
    classical
    have hn : i ∉ layer C L ∪ covered C (next z.1) z.2 := hi
    rw [Circuit.kraus, ← mulVec_mulVec]
    exact factors_branch ev (next z.1) z.2 (fun h ↦ hn (mem_union_right _ h))
      (factors_layer ev L z.1 (fun h ↦ hn (mem_union_left _ h)) hu)

end QuantumCircuit.Cut

end
