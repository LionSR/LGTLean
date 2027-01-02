/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.KrausSplit
import QICLean.Circuit.Core.Cost

/-!
# The cuts crossed by a layer of gates

Let `C i`, `i ∈ ι`, be sets of sites, each viewed as a cut between `C i` and its complement. A
layer of a circuit consists of gates on pairwise disjoint sets of sites, the cells, and of
operations on the remaining single sites; it may change the local dimensions, and each gate has a
set of outcomes with one Kraus matrix each. A cell crosses the cut `C i` if it is neither
contained in `C i` nor disjoint from it.

If no cell of the layer crosses `C i`, then for every outcome the Kraus matrix of the layer splits
as a product of a kernel on `C i` and one on the complement, and it maps vectors that factor
across `C i` to such vectors. Operations on single sites cross no cut.

## Main definitions

* `QuantumCircuit.Cut.crossed`: the cuts crossed by a set of sites.
* `QuantumCircuit.Cut.layer`: the cuts crossed by some cell of a layer.

## Main results

* `QuantumCircuit.Cut.splits_layer`, `QuantumCircuit.Cut.factors_layer`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  {ι : Type*} [Fintype ι] {C : ι → Finset V} {i : ι} {u : Config X → ℂ}

/-- The indices `i` such that `S` is neither contained in `C i` nor disjoint from it. -/
def crossed (C : ι → Finset V) (S : Finset V) : Finset ι := by
  classical
  exact univ.filter fun i ↦ ¬ (S ⊆ C i ∨ Disjoint S (C i))

omit [Fintype V] in
theorem mem_crossed : i ∈ crossed C S ↔ ¬ (S ⊆ C i ∨ Disjoint S (C i)) := by
  classical
  simp [crossed]

/-- The indices of the cuts crossed by at least one cell of the layer `L`. -/
def layer (C : ι → Finset V) (L : Layer Γ G X Y) : Finset ι := by
  classical
  exact L.cells.biUnion fun b ↦ crossed C (Γ.cell b)

variable [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]

/-- If no cell of the layer crosses `C i`, its Kraus matrix for any outcome splits across `C i`. -/
theorem splits_layer (ev : Interpretation G) (L : Layer Γ G X Y) (z : L.Index)
    (hi : i ∉ layer C L) : Splits X Y (C i) (L.kraus ev z) := by
  classical
  have h (b : L.cells) : Γ.cell b ⊆ C i ∨ Disjoint (Γ.cell b) (C i) := by
    by_contra he
    exact hi (mem_biUnion.2 ⟨b, b.property, mem_crossed.2 he⟩)
  exact (splits_prod _ (fun b : L.cells ↦
    splits_cell (X := X) (Y := Y) (ev (L.gate b) (z.1 b)) (h b))).mul
    (splits_prod _ (fun s : L.Free ↦
      splits_site (X := X) (Y := Y) s ((L.onsite s).op (z.2 s))))

/-- If no cell of the layer crosses `C i`, the layer maps vectors that factor across `C i` to
vectors that factor across `C i`, for any outcome. -/
theorem factors_layer (ev : Interpretation G) (L : Layer Γ G X Y) (z : L.Index)
    (hi : i ∉ layer C L) (hu : Factors X (C i) u) :
    Factors Y (C i) (L.kraus ev z *ᵥ u) :=
  (splits_layer ev L z hi).mulVec hu

end QuantumCircuit.Cut

end
