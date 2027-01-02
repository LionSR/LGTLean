/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BranchCost
import LGTLean.Net.Crossing.PureBlock
import QICLean.Circuit.Model.Unitary

/-!
# Regions left pure by a circuit

Let a circuit act on a vector `u`, and let `C i`, `i ∈ ι`, be regions. If `u` is a product between
`C i` and the other sites, and no gate of the branch `z` meets both `C i` and its complement
(`i ∉ QuantumCircuit.Cut.covered C c z`), then the output of the branch is again such a product.
Hence it is fixed by a pinning projection for `C i`, a projection `P` on `C i` with the property
that `P A P = Y P`, with `Y` on `S \ C i`, for every operator `A` on a region `S`
(`ManyBody.Crossing.Pinned`). This holds for every multiple of the output, in particular for the
normalized one.

A circuit of unitary gates has a single branch. The regions it crosses number at most `t` times
its gate count if each gate crosses at most `t` times its cost.

## Main definitions

* `QuantumCircuit.Cut.unitaryCovered`: the regions crossed by a unitary circuit.

## Main results

* `QuantumCircuit.Cut.pinned_branch`, `QuantumCircuit.Cut.pinned_unitary`,
  `QuantumCircuit.Cut.unitaryCovered_card_le`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

open ManyBody.Crossing

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  {ι : Type*} [Fintype ι] {C : ι → Finset V} {i : ι} {u : Config X → ℂ}

/-- A vector that factors across `D` is fixed by a pinning projection for `D`. -/
theorem Factors.pinned [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] (h : Factors X D u) : Pinned X D u := by
  obtain ⟨f, g, he⟩ := h
  rw [funext he]
  exact pinned_of_tensor D f g

variable [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- Let `u` factor across `C i`, and let no gate of the branch `z` cross `C i`. Then every
multiple of the output of the branch is fixed by a pinning projection for `C i`. -/
theorem pinned_branch [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)] [∀ v, Nonempty (Z v)]
    (ev : Interpretation G) (c : Circuit Γ G X Z) (z : c.Index)
    (hi : i ∉ covered C c z) (hu : Factors X (C i) u) (a : ℂ) :
    Pinned Z (C i) (a • (c.kraus ev z *ᵥ u)) :=
  ((factors_branch ev c z hi hu).smul a).pinned

/-- The indices `i` such that some gate of the unitary circuit `c` meets both `C i` and its
complement. -/
def unitaryCovered (C : ι → Finset V) (c : UnitaryCircuit Γ X) :=
  covered C c.toCircuit default

/-- If each cell `b` crosses at most `cost b · t` of the regions, a unitary circuit crosses at
most `t` times its gate count of them. -/
theorem unitaryCovered_card_le {t : ℕ}
    (h : ∀ b, (crossed C (Γ.cell b)).card ≤ Γ.cost b * t) (c : UnitaryCircuit Γ X) :
    (unitaryCovered C c).card ≤ c.gateCount * t :=
  covered_gateCount_le h c.toCircuit default

/-- If no gate of the unitary circuit `c` crosses `C i` and `u` factors across `C i`, the output
`c u` is fixed by a pinning projection for `C i`. -/
theorem pinned_unitary [∀ v, Nonempty (X v)] (c : UnitaryCircuit Γ X)
    (hi : i ∉ unitaryCovered C c) (hu : Factors X (C i) u) :
    Pinned X (C i) (c.op *ᵥ u) := by
  rw [c.op_eq_smul_kraus default, Matrix.smul_mulVec]
  exact pinned_branch KrausGate.ev c.toCircuit default hi hu c.phase

end QuantumCircuit.Cut

end
