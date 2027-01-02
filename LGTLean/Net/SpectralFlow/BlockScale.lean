/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockCircuit
import QICLean.Circuit.Model.UnitaryPlacement

/-!
# Circuits with a larger bound on the gate diameter

Let `g` be a pseudodistance on a finite set of sites (`Geometry V D m`). In the circuit geometry
`blocks g t` the cells are the nonempty sets of sites of diameter at most `t`, and each costs one.
For `r ≤ t` every cell of `blocks g r` is a cell of `blocks g t`. Hence a unitary circuit with gates
of diameter at most `r` is also one with gates of diameter at most `t`, with the same operator,
depth and gate count.

## Main definitions

* `ManyBody.SpectralFlow.Regional.includeBlocks`: the inclusion of the circuit geometries.

## Main results

* `ManyBody.SpectralFlow.Regional.widen_blocks`: the corresponding circuit.
-/

open QuantumCircuit QuantumCircuit.UnitaryCircuit
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D : ℝ} {m t r : ℕ}
  {g : ManyBody.SpectralFlow.Geometry V D m}

/-- For `r ≤ t`, the morphism of circuit geometries from `blocks g r` to `blocks g t` that is the
identity on sites and sends each cell to the same set of sites. -/
def includeBlocks (g : ManyBody.SpectralFlow.Geometry V D m) (h : r ≤ t) :
    (blocks g r).Hom (blocks g t) (Equiv.refl V).toEmbedding where
  cellMap := ⟨fun b ↦ ⟨b.val, b.property.1, fun x hx y hy ↦
    (b.property.2 x hx y hy).trans h⟩, fun _ _ he ↦
    Subtype.ext (congrArg (fun b : (blocks g t).Cell ↦ b.val) he)⟩
  cell_cellMap _ := Finset.map_refl.symm

/-- For `r ≤ t`, every unitary circuit for `blocks g r` has the same operator, depth and gate count
as some circuit for `blocks g t`. -/
theorem widen_blocks (c : UnitaryCircuit (blocks g r) X) (h : r ≤ t) :
    ∃ c' : UnitaryCircuit (blocks g t) X,
      c'.op = c.op ∧ c'.depth = c.depth ∧ c'.gateCount = c.gateCount := by
  let ι := includeBlocks g h
  have he : siteConfigurationEquiv (X := X) (X' := X) (Equiv.refl V)
      (fun _ ↦ Equiv.refl _) = Equiv.refl (Config X) := by
    apply Equiv.symm_bijective.injective
    exact Equiv.ext fun _ ↦ rfl
  refine ⟨c.relabel (Y := X) ι, ?_, c.depth_relabel (Y := X) ι (fun _ ↦ rfl),
    c.gateCount_relabel (Y := X) ι (fun _ ↦ rfl)⟩
  have hop := c.op_relabel (Y := X) ι
  exact hop.trans (congrArg (fun e ↦ Matrix.reindex e e c.op) he)

end ManyBody.SpectralFlow.Regional

end
