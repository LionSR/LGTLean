/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Reduction.FluxTailDynamics

/-!
# Testing events on the quark counts

A number event is an orthogonal projection. See `QuarkWall/WallArc.lean` for
its compression to the one-wall band on a staggered ring.
-/

open ManyBody LGT.FluxTail Finset
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.YangMills.MatterSites

variable {V : Type*} (n κ E : Type*)

open scoped Classical in
/-- Project onto the states where the vertex counts satisfy `P`. -/
def numberTest (P : (V → ℕ) → Prop) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  mulOp (fun z ↦ if P (fun w ↦ (z (.inr w)).2.card) then 1 else 0) 1
    (fun z ↦ by split <;> norm_num)

variable {n κ E} {P : (V → ℕ) → Prop}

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
