/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.LayerCut

/-!
# A cut bound for adaptive circuit branches

Count the cuts crossed on the actual path of outcomes. Every other
factorization is preserved. Both the additive cell work on that path
and the circuit's worst-case cost give upper bounds.

This belongs with the circuit model in QICLean.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  {ι : Type*} [Fintype ι] {C : ι → Finset V} {i : ι} {u : Config X → ℂ}

open scoped Classical in
/-- Union of cuts crossed along a particular branch. -/
def covered (C : ι → Finset V) :
    {X Z : V → Type} → (c : Circuit Γ G X Z) → c.Index → Finset ι
  | _, _, Circuit.done _, _ => ∅
  | _, _, Circuit.step L next, z => layer C L ∪ covered C (next z.1) z.2

/-- Sum of arbitrary cell costs along the selected branch. -/
def work (w : Γ.Cell → ℕ) : {X Z : V → Type} → (c : Circuit Γ G X Z) → c.Index → ℕ
  | _, _, Circuit.done _, _ => 0
  | _, _, Circuit.step L next, z => (∑ b ∈ L.cells, w b) + work w (next z.1) z.2

omit [Fintype V] in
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
theorem covered_card_le {w : Γ.Cell → ℕ} (h : ∀ b, (crossed C (Γ.cell b)).card ≤ w b) :
    {X Z : V → Type} → (c : Circuit Γ G X Z) → ∀ z, (covered C c z).card ≤ work w c z
  | _, _, Circuit.done _, _ => le_rfl
  | _, _, Circuit.step L next, z => by
    classical
    exact (card_union_le _ _).trans
      (Nat.add_le_add (layer_card_le L h) (covered_card_le h (next z.1) z.2))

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

/-- The estimate charges no operations on individual sites. -/
theorem covered_gateCount_le {t : ℕ}
    (h : ∀ b, (crossed C (Γ.cell b)).card ≤ Γ.cost b * t) (c : Circuit Γ G X Z) (z : c.Index) :
    (covered C c z).card ≤ c.gateCount * t :=
  (covered_card_le h c z).trans (work_le_gateCount (fun _ ↦ le_rfl) c z)

/-- No assumption on the branch probability, classical control, intermediate
dimensions or unitarity. Normalization can be done after selecting the branch. -/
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
