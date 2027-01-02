/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.LowForests

/-!
# Indexing an electric band by forests

In the Casimir convention of arXiv:hep-lat/0107007v2, Appendix A.3,
(56)–(59), the costs of two conjugate representations agree. But
on a forest the divergence determines the flow, so even the set of
links with positive cost determines the whole label.
-/

open Finset LGT.Lattice

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  {Λ : Lattice V E} {Q : V → ZMod N} {w : E → ℝ} {I : Set ℝ}

/-- Forests of central flux with prescribed sources and cost in `I`. -/
def electricForests (Λ : Lattice V E) (w : E → ℝ) (Q : V → ZMod N) (I : Set ℝ) :
    Set (E → ZMod N) :=
  {l | Λ.divergence l = Q ∧
    (Λ.sublattice (univ.filter fun e ↦ l e ≠ 0) id).IsForest ∧
    ∑ e, w e * fluxCost (l e) ∈ I}

omit [DecidableEq V] [DecidableEq E] in
theorem support_fluxCost (l : E → ZMod N) :
    (univ.filter fun e ↦ fluxCost (l e) ≠ 0) = univ.filter fun e ↦ l e ≠ 0 := by
  refine filter_congr fun e _ ↦ ?_
  by_cases he : l e = 0
  · simp [he, fluxCost_zero]
  exact iff_of_true (fluxCost_pos he).ne' he

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem two_le_of_residue_ne_zero {a : ZMod N} (ha : a ≠ 0) : 2 ≤ N := by
  have := a.val_lt
  have hv : a.val ≠ 0 := mt (ZMod.val_eq_zero a).mp ha
  omega

variable [Finite V]

omit [NeZero N] in
/-- At fixed divergence it suffices to know which links are occupied. -/
theorem electricForests_support_injective :
    Function.Injective (fun l : electricForests Λ w Q I ↦ univ.filter fun e ↦ l.val e ≠ 0) := by
  intro l k h
  dsimp only at h
  let S := univ.filter fun e ↦ l.val e ≠ 0
  have hl (e) (he : e ∉ S) : l.val e = 0 := by simpa [S] using he
  have hk (e) (he : e ∉ S) : k.val e = 0 := by
    change e ∉ univ.filter _ at he
    rw [h] at he
    simpa using he
  have he : (fun e : S ↦ l.val e) = (fun e : S ↦ k.val e) := by
    apply l.property.2.1.divergence_injective
    beta_reduce
    rw [divergence_sublattice hl, divergence_sublattice hk, l.property.1, k.property.1]
  refine Subtype.ext (funext fun e ↦ ?_)
  by_cases hm : e ∈ S
  · exact congrFun he ⟨e, hm⟩
  exact (hl e hm).trans (hk e hm).symm

theorem electricForests_cost_injective :
    Function.Injective (fun l : electricForests Λ w Q I ↦ fun e ↦ fluxCost (l.val e)) := by
  intro l k h
  apply electricForests_support_injective
  change (univ.filter fun e ↦ l.val e ≠ 0) = univ.filter fun e ↦ k.val e ≠ 0
  rw [← support_fluxCost, ← support_fluxCost k.val]
  exact filter_congr fun e _ ↦ by rw [show fluxCost (l.val e) = _ from congrFun h e]

end LGT.RepFunctions
