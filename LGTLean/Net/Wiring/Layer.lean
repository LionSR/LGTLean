/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.MoveCut
import LGTLean.Net.Wiring.Gate

/-!
# The Schmidt rank after one layer of gates

Let `L` be a layer of a circuit on the finite set of sites `V`, and `K` its Kraus matrix for some
outcome. The layer partitions the sites into its nonempty cells and the free single sites;
`owner L v` is the part containing `v`. Color the parts by `p` and the sites by `q`, with two
colors each. A coloring of the sites gives a cut, `side q = {v | q v = true}`, and `cutRank D u`
is the rank of the matrix `u(x_D, x_D')` across the cut. If the output dimensions are at most `χ`,
then

    cutRank (side q) (K u) ≤ χ ^ m · cutRank (side (p ∘ owner L)) u,

where `m` is the number of sites `v` with `p (owner L v) ≠ q v`.

No cell crosses the cut `side (p ∘ owner L)`, so `K` splits as a product across it and does not
increase the rank there. Passing to the cut `side q` moves `m` sites, each at the cost of its
dimension.

## Main definitions

* `QuantumCircuit.Wiring.side`.

## Main results

* `QuantumCircuit.Wiring.split_rank`, `QuantumCircuit.Wiring.layer_rank`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Wiring

variable {V : Type} [Fintype V] [DecidableEq V] {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  {D : Finset V} {χ : ℕ}

/-- The set of sites `v` with `p v = true`. -/
def side (p : V → Bool) := univ.filter fun v ↦ p v = true

omit [∀ s, DecidableEq (X s)] [∀ s, DecidableEq (Y s)] [∀ s, Fintype (Y s)] in
variable [∀ s, Finite (Y s)] in
/-- A matrix that splits as a product of kernels across `D` does not increase the cut rank across
`D`. -/
theorem split_rank {K : Matrix (Config Y) (Config X) ℂ} (h : Cut.Splits X Y D K)
    (u : Config X → ℂ) : cutRank D (K *ᵥ u) ≤ cutRank D u := by
  obtain ⟨A, B, he⟩ := h
  apply cutRank_mulVec_le_of_cutOperator_eq_kronecker (L := Matrix.of A) (R := Matrix.of B)
  ext ⟨a, b⟩ ⟨x, y⟩
  change K ((cutEquiv Y D).symm (a, b)) ((cutEquiv X D).symm (x, y)) = A a x * B b y
  rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Let the output sites have dimension at most `χ`. For colorings `p` of the parts of the layer
and `q` of the sites, the cut rank of `K u` across `side q` is at most `χ ^ m` times that of `u`
across `side (p ∘ owner L)`, where `m` counts the sites whose color under `q` differs from that of
their part. Here `K` is the Kraus matrix for any outcome. -/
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
