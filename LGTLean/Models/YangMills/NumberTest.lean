/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Reduction.FluxTailDynamics

/-!
# Projections on events of the fermion numbers

The states of a lattice gauge theory with fermions are here the square-summable functions of the
labels of the links `e ∈ E` and of the sets of occupied modes at the vertices `v ∈ V`. For a
property `P` of the numbers of fermions at the vertices, a predicate on functions `V → ℕ`,
`LGT.YangMills.MatterSites.numberTest n κ E P` multiplies a function by `1` on the configurations
whose occupation numbers satisfy `P`, and by `0` on the others. It is an orthogonal projection. Its
compression to a band of states on a ring is computed in `Examples/QuarkWall/WallArc.lean`.

## Main results

* `LGT.YangMills.MatterSites.isSelfAdjoint_numberTest`,
  `LGT.YangMills.MatterSites.numberTest_mul_self`: the operator is an orthogonal projection.
-/

open ManyBody LGT.FluxTail Finset
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.YangMills.MatterSites

variable {V : Type*} (n κ E : Type*)

open scoped Classical in
/-- The projection on the configurations whose numbers of fermions at the vertices satisfy `P`. -/
def numberTest (P : (V → ℕ) → Prop) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  mulOp (fun z ↦ if P (fun w ↦ (z (.inr w)).2.card) then 1 else 0) 1
    (fun z ↦ by split <;> norm_num)

variable {n κ E} {P : (V → ℕ) → Prop}

/-- The projection keeps the value of `ψ` at the configurations whose fermion numbers satisfy `P`
and replaces the others by zero. -/
theorem numberTest_apply [DecidablePred P] (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) (x) :
    numberTest n κ E P ψ x = if P (fun w ↦ (x (.inr w)).2.card) then ψ x else 0 := by
  unfold numberTest
  rw [mulOp_apply]
  split <;> simp_all

theorem isSelfAdjoint_numberTest (P : (V → ℕ) → Prop) :
    IsSelfAdjoint (numberTest n κ E P) :=
  isSelfAdjoint_mulOp _ _ _

theorem numberTest_mul_self (P : (V → ℕ) → Prop) :
    numberTest n κ E P * numberTest n κ E P = numberTest n κ E P := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  rw [mul_apply_eq_comp, numberTest_apply, numberTest_apply]
  split <;> rfl

end LGT.YangMills.MatterSites

end
