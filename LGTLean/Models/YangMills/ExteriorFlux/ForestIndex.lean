/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.LowForests

/-!
# A flux on a forest is determined by its support

Let `l : E → ℤ/N` be a flux on the links of a finite lattice with a prescribed divergence `Q`,
outgoing minus incoming, at the vertices. If the links with `l e ≠ 0` form a forest, a graph without
cycles, then `l` is the only such flux with this support. The least Casimir `fluxCost (l e)` of a
link of residue `l e`, in the convention of arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59),
vanishes only for `l e = 0`. Although opposite residues have the same cost, the costs of all links
therefore also determine `l`.

`LGT.RepFunctions.electricForests Λ w Q I` is the set of the fluxes of divergence `Q` whose support
is a forest and whose energy `∑_e w_e fluxCost (l e)` lies in `I`. It labels the low electric
levels.

## Main definitions

* `LGT.RepFunctions.electricForests`

## Main results

* `LGT.RepFunctions.electricForests_support_injective`,
  `LGT.RepFunctions.electricForests_cost_injective`: a flux in this set is determined by its
  support, and by its costs.
-/

open Finset LGT.Lattice

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  {Λ : Lattice V E} {Q : V → ZMod N} {w : E → ℝ} {I : Set ℝ}

/-- The fluxes `l : E → ℤ/N` with the divergence `Q` whose support contains no cycle and whose
energy `∑_e w_e fluxCost (l e)` lies in `I`. -/
def electricForests (Λ : Lattice V E) (w : E → ℝ) (Q : V → ZMod N) (I : Set ℝ) :
    Set (E → ZMod N) :=
  {l | Λ.divergence l = Q ∧
    (Λ.sublattice (univ.filter fun e ↦ l e ≠ 0) id).IsForest ∧
    ∑ e, w e * fluxCost (l e) ∈ I}

omit [DecidableEq V] [DecidableEq E] in
/-- The links of nonzero cost are the links of nonzero residue. -/
theorem support_fluxCost (l : E → ZMod N) :
    (univ.filter fun e ↦ fluxCost (l e) ≠ 0) = univ.filter fun e ↦ l e ≠ 0 := by
  refine filter_congr fun e _ ↦ ?_
  by_cases he : l e = 0
  · simp [he, fluxCost_zero]
  exact iff_of_true (fluxCost_pos he).ne' he

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- If `ℤ/N` has a nonzero element and `N ≠ 0`, then `N ≥ 2`. -/
theorem two_le_of_residue_ne_zero {a : ZMod N} (ha : a ≠ 0) : 2 ≤ N := by
  have := a.val_lt
  have hv : a.val ≠ 0 := mt (ZMod.val_eq_zero a).mp ha
  omega

variable [Finite V]

omit [NeZero N] in
/-- Two fluxes of the same divergence whose supports are forests are equal if their supports are. -/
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

/-- Two fluxes of the same divergence whose supports are forests are equal if they have the same
cost on every link. -/
theorem electricForests_cost_injective :
    Function.Injective (fun l : electricForests Λ w Q I ↦ fun e ↦ fluxCost (l.val e)) := by
  intro l k h
  apply electricForests_support_injective
  change (univ.filter fun e ↦ l.val e ≠ 0) = univ.filter fun e ↦ k.val e ≠ 0
  rw [← support_fluxCost, ← support_fluxCost k.val]
  exact filter_congr fun e _ ↦ by rw [show fluxCost (l.val e) = _ from congrFun h e]

end LGT.RepFunctions
