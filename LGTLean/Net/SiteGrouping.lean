/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteProducts
import QICLean.ManyBody.Sites.RegionState

/-!
# Grouping the sites of a finite system by their positions

Let every element `e` of a finite set `𝔼` have a position `pos e` in a finite set `V`, and let `Y e`
be the finite set of its states. The states of the whole system are the functions `∀ e, Y e`. Taken
together, the elements at the position `v` have `ManyBody.groupDim pos Y v` states, and
`ManyBody.groupEquiv pos Y` identifies the states of the system with those of a system with one site
for every position. No position need be occupied, and different positions may have different numbers
of states.

* A sum of `N` Kronecker products of contractions over the elements, `ManyBody.HasKroneckerTerms`,
  is one over the positions (`ManyBody.HasKroneckerTerms.reindex_groupEquiv`), with the same
  numbers. It has norm at most `N J` and is a sum of `N` products across every cut.
* The entropy of a set `B` of positions is that of the elements at these positions
  (`ManyBody.regionEntropy_groupEquiv`).

This file mentions no gauge theory and belongs in QICLean, together with
`LGTLean/Net/SiteProducts.lean`.
-/

open Matrix
open scoped lp Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

/-! ### The grouping -/

section Group

variable {𝔼 V : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype V] [DecidableEq V] (pos : 𝔼 → V)
  (Y : 𝔼 → Type*) [∀ e, Fintype (Y e)] [∀ e, DecidableEq (Y e)]

/-- The number of the states of the elements at the position `v`. -/
def groupDim (v : V) : ℕ := Fintype.card (∀ e : {e // pos e = v}, Y e)

/-- The states of the elements at the position `v`, numbered. -/
def groupState (v : V) : (∀ e : {e // pos e = v}, Y e) ≃ Fin (groupDim pos Y v) :=
  Fintype.equivFin _

/-- **The states of the system as states of the positions.** -/
def groupEquiv : (∀ e, Y e) ≃ ∀ v, Fin (groupDim pos Y v) where
  toFun x v := groupState pos Y v fun e ↦ x e
  invFun c e := (groupState pos Y (pos e)).symm (c (pos e)) ⟨e, rfl⟩
  left_inv x := funext fun e ↦ by simp
  right_inv c := funext fun v ↦ by
    rw [← Equiv.eq_symm_apply]
    funext ⟨e, he⟩
    subst he
    rfl

variable {pos Y}

omit [Fintype V] [∀ e, DecidableEq (Y e)] in
theorem groupEquiv_symm_apply (c : ∀ v, Fin (groupDim pos Y v)) (v : V) (e : {e // pos e = v}) :
    (groupEquiv pos Y).symm c e = (groupState pos Y v).symm (c v) e := by
  obtain ⟨e, rfl⟩ := e
  rfl

/-- **A sum of Kronecker products over the elements is one over the positions.** -/
theorem HasKroneckerTerms.reindex_groupEquiv {S : Finset 𝔼} {A : Matrix (∀ e, Y e) (∀ e, Y e) ℂ}
    {J : ℝ} {N : ℕ} (h : HasKroneckerTerms S A J N) :
    HasKroneckerTerms (S.image pos) (reindex (groupEquiv pos Y) (groupEquiv pos Y) A) J N := by
  obtain ⟨ι, _, z, K, h1, h2, h3, h4, rfl⟩ := h
  refine ⟨ι, inferInstance, z, fun a v ↦ reindex (groupState pos Y v) (groupState pos Y v)
    (piKronecker fun e : {e // pos e = v} ↦ K a e), h1, h2, fun a v ↦ ?_, fun a v hv ↦ ?_, ?_⟩
  · exact (Matrix.l2_opNorm_reindex_equiv _ _).trans_le (norm_piKronecker_le_one fun e ↦ h3 a e)
  · have h5 : (fun e : {e // pos e = v} ↦ K a e) = fun e : {e // pos e = v} ↦
        (1 : Matrix (Y e) (Y e) ℂ) := funext fun e ↦ h4 a e fun he ↦
          hv (Finset.mem_image.2 ⟨e, he, e.property⟩)
    change reindex _ _ (piKronecker fun e : {e // pos e = v} ↦ K a e) = 1
    rw [h5, piKronecker_one, reindex_apply, submatrix_one_equiv]
  · ext x y
    rw [reindex_apply, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, piKronecker_apply, piKronecker_apply,
      ← Fintype.prod_fiberwise pos]
    refine congrArg (z a • ·) (Finset.prod_congr rfl fun v _ ↦ ?_)
    change _ = reindex _ _ (piKronecker fun e : {e // pos e = v} ↦ K a e) (x v) (y v)
    rw [reindex_apply, submatrix_apply, piKronecker_apply]
    exact Finset.prod_congr rfl fun e _ ↦ by
      rw [groupEquiv_symm_apply, groupEquiv_symm_apply]

/-- **The entropy of a set of positions** is that of the elements at these positions. -/
theorem regionEntropy_groupEquiv (χ : EuclideanSpace ℂ (∀ e, Y e)) (B : Finset V) :
    regionEntropy (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (groupEquiv pos Y) χ) B =
      regionEntropy χ (Finset.univ.filter fun e ↦ pos e ∈ B) := by
  -- The configurations of the elements at the positions with a property `P'`.
  let F : ∀ (P : 𝔼 → Prop) (P' : V → Prop) (_ : ∀ e, P e ↔ P' (pos e)),
      (∀ e : {e // P e}, Y e) ≃ ∀ v : {v // P' v}, Fin (groupDim pos Y v) := fun P P' h ↦
    { toFun a v := groupState pos Y v fun e ↦ a ⟨e, (h e).2 (e.property.symm ▸ v.property)⟩
      invFun c e := (groupState pos Y (pos e)).symm (c ⟨pos e, (h e).1 e.property⟩) ⟨e, rfl⟩
      left_inv a := funext fun e ↦ by simp
      right_inv c := funext fun ⟨v, hv⟩ ↦ by
        rw [← Equiv.eq_symm_apply]
        have h1 : ∀ (v : V) (hv : P' v) (e : 𝔼) (he : pos e = v),
            (groupState pos Y (pos e)).symm (c ⟨pos e, he.symm ▸ hv⟩) ⟨e, rfl⟩ =
              (groupState pos Y v).symm (c ⟨v, hv⟩) ⟨e, he⟩ := by
          rintro _ _ e rfl
          rfl
        exact funext fun e ↦ h1 v hv e e.property }
  have hB : ∀ e, e ∈ Finset.univ.filter (fun e ↦ pos e ∈ B) ↔ pos e ∈ B := fun e ↦ by simp
  set A := Finset.univ.filter fun e ↦ pos e ∈ B
  let eA := F _ _ hB
  let eC := F (fun e ↦ e ∉ A) (fun v ↦ v ∉ B) fun e ↦ not_congr (hB e)
  have hG : ∀ a c, (groupEquiv pos Y).symm ((cutEquiv _ B).symm (a, c)) =
      (cutEquiv _ A).symm (eA.symm a, eC.symm c) := fun a c ↦ funext fun e ↦ by
    change (groupState pos Y (pos e)).symm _ ⟨e, rfl⟩ = _
    by_cases he : e ∈ A
    · rw [cutEquiv_symm_apply_mem _ _ ((hB e).1 he), cutEquiv_symm_apply_mem _ _ he]
      rfl
    · rw [cutEquiv_symm_apply_not_mem _ _ (fun h ↦ he ((hB e).2 h)),
        cutEquiv_symm_apply_not_mem _ _ he]
      rfl
  have hρ : regionState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (groupEquiv pos Y) χ) B =
      (regionState χ A).submatrix eA.symm eA.symm := by
    ext a a'
    rw [submatrix_apply, regionState, regionState, regionMatrix_apply, regionMatrix_apply,
      ← eC.symm.sum_comp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← hG, ← hG]
    rfl
  rw [regionEntropy, regionEntropy]
  simp only [hρ]
  exact vonNeumannEntropy_submatrix_equiv eA.symm _ (regionState_isHermitian _ _)

end Group

end ManyBody

end
