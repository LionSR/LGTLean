/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BranchCost
import LGTLean.Net.Crossing.PureBlock
import QICLean.Circuit.Model.Unitary

/-!
# Certifying pure blocks in circuit outputs

Every uncovered cut that was factored initially gives a pinning test
on the output. This holds after arbitrary rescaling of the branch,
including normalization on a postselected outcome.

This belongs with the circuit model in QICLean.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

open ManyBody.Crossing

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  {ι : Type*} [Fintype ι] {C : ι → Finset V} {i : ι} {u : Config X → ℂ}

theorem Factors.pinned [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] (h : Factors X D u) : Pinned X D u := by
  obtain ⟨f, g, he⟩ := h
  rw [funext he]
  exact pinned_of_tensor D f g

variable [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

theorem pinned_branch [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)] [∀ v, Nonempty (Z v)]
    (ev : Interpretation G) (c : Circuit Γ G X Z) (z : c.Index)
    (hi : i ∉ covered C c z) (hu : Factors X (C i) u) (a : ℂ) :
    Pinned Z (C i) (a • (c.kraus ev z *ᵥ u)) :=
  ((factors_branch ev c z hi hu).smul a).pinned

/-- A unitary circuit has just one branch. Its global phase costs no gates. -/
def unitaryCovered (C : ι → Finset V) (c : UnitaryCircuit Γ X) :=
  covered C c.toCircuit default

theorem unitaryCovered_card_le {t : ℕ}
    (h : ∀ b, (crossed C (Γ.cell b)).card ≤ Γ.cost b * t) (c : UnitaryCircuit Γ X) :
    (unitaryCovered C c).card ≤ c.gateCount * t :=
  covered_gateCount_le h c.toCircuit default

theorem pinned_unitary [∀ v, Nonempty (X v)] (c : UnitaryCircuit Γ X)
    (hi : i ∉ unitaryCovered C c) (hu : Factors X (C i) u) :
    Pinned X (C i) (c.op *ᵥ u) := by
  rw [c.op_eq_smul_kraus default, Matrix.smul_mulVec]
  exact pinned_branch KrausGate.ev c.toCircuit default hi hu c.phase

end QuantumCircuit.Cut

end
