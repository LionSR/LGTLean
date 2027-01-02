/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.MoveCut
import LGTLean.Net.Wiring.Gate

/-!
# Rank passing through one layer

Color a layer by assigning a single color to each gate. Since no gate
crosses this bipartition, first let it act without increasing the
rank. Then move to the cut given by the next layer.

The circuit estimates belong in QICLean with the cut-rank interface.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Wiring

variable {V : Type} [Fintype V] [DecidableEq V] {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  {D : Finset V} {χ : ℕ}

/-- The bipartition determined by a binary labeling. -/
def side (p : V → Bool) := univ.filter fun v ↦ p v = true

omit [∀ s, DecidableEq (X s)] [∀ s, DecidableEq (Y s)] [∀ s, Fintype (Y s)] in
variable [∀ s, Finite (Y s)] in
theorem split_rank {K : Matrix (Config Y) (Config X) ℂ} (h : Cut.Splits X Y D K)
    (u : Config X → ℂ) : cutRank D (K *ᵥ u) ≤ cutRank D u := by
  obtain ⟨A, B, he⟩ := h
  apply cutRank_mulVec_le_of_cutOperator_eq_kronecker (L := Matrix.of A) (R := Matrix.of B)
  ext ⟨a, b⟩ ⟨x, y⟩
  change K ((cutEquiv Y D).symm (a, b)) ((cutEquiv X D).symm (x, y)) = A a x * B b y
  rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem layer_rank (L : Layer Γ G X Y) (ev : Interpretation G) (i : L.Index)
    (p : Parts L → Bool) (q : V → Bool) (hχ : ∀ v, Fintype.card (Y v) ≤ χ)
    (u : Config X → ℂ) :
    cutRank (side q) (L.kraus ev i *ᵥ u) ≤
      χ ^ (univ.filter (fun v ↦ p (owner L v) ≠ q v)).card * cutRank (side (p ∘ owner L)) u := by
  let D := side (p ∘ owner L)
  have hf : () ∉ Cut.layer (fun _ : Unit ↦ D) L := by
    have hs (b) (hb : b ∈ L.cells) : Γ.cell b ⊆ D ∨ Disjoint (Γ.cell b) D := by
      by_cases hn : Disjoint (Γ.cell b) D
      · exact .inr hn
      obtain ⟨v, hv, hd⟩ := not_disjoint_iff.1 hn
      refine .inl fun a ha ↦ ?_
      simpa only [D, side, mem_filter, Function.comp_apply, owner_constant L hb hv ha,
        mem_univ] using hd
    let : DecidableEq Unit := fun a b ↦ Classical.propDecidable (a = b)
    intro h
    obtain ⟨b, hb, hc⟩ := mem_biUnion.1 h
    exact Cut.mem_crossed.1 hc (hs b hb)
  have h := split_rank (Cut.splits_layer ev L i hf) u
  refine (rank_move _ (D := D) (fun v hv ↦ ?_) (fun v _ ↦ hχ v)).trans
    (Nat.mul_le_mul_left _ h)
  have he : p (owner L v) = q v := by simpa using hv
  simp [D, side, he]

end QuantumCircuit.Wiring

end
