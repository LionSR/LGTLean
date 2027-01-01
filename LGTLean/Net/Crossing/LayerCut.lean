/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.KrausSplit
import QICLean.Circuit.Core.Cost

/-!
# Which cuts can a layer entangle?

A cell must meet both sides of a cut to spoil a tensor factorization.
All operations at individual sites are unrestricted, including changes
of dimension and postselection.

This belongs with the circuit model in QICLean.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  {ι : Type*} [Fintype ι] {C : ι → Finset V} {i : ι} {u : Config X → ℂ}

/-- All cuts that a single cell straddles. -/
def crossed (C : ι → Finset V) (S : Finset V) : Finset ι := by
  classical
  exact univ.filter fun i ↦ ¬ (S ⊆ C i ∨ Disjoint S (C i))

omit [Fintype V] in
theorem mem_crossed : i ∈ crossed C S ↔ ¬ (S ⊆ C i ∨ Disjoint S (C i)) := by
  classical
  simp [crossed]

/-- The union of the affected cuts in one layer. -/
def layer (C : ι → Finset V) (L : Layer Γ G X Y) : Finset ι := by
  classical
  exact L.cells.biUnion fun b ↦ crossed C (Γ.cell b)

variable [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]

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

theorem factors_layer (ev : Interpretation G) (L : Layer Γ G X Y) (z : L.Index)
    (hi : i ∉ layer C L) (hu : Factors X (C i) u) :
    Factors Y (C i) (L.kraus ev z *ᵥ u) :=
  (splits_layer ev L z hi).mulVec hu

end QuantumCircuit.Cut

end
