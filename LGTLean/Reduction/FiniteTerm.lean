/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.FermionNet
import LGTLean.Reduction.SiteTerms

/-!
# Bounded operators between finitely many states of a few sites

A bounded operator on the sites in `S` need not be a finite sum of products over the sites, and it
can raise the height of a site by any amount, if a site has infinitely many states. Both properties
hold if the operator acts between finitely many states of the sites of `S` only
(`LGT.LocalCutoff.exists_isSiteTerm_of_finite`): it is a sum of at most `|K|^{2 |S|}` products of
matrix units, `K` the set of these states, and it does not raise a height that vanishes on `K`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### Operators with finite columns -/

section Columns

variable {X : Type*} {M : Type*} [AddCommGroup M] [Module ℂ M] (B : Module.Basis X ℂ M)

/-- The operator on the vectors of finite support, if its columns have finite support. -/
def columnEnd (U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (h : ∀ y, {x | U (ketL2 y) x ≠ 0}.Finite) :
    Module.End ℂ M :=
  B.constr ℂ fun y ↦ ∑ x ∈ (h y).toFinset, U (ketL2 y) x • B x

variable {B} {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {h : ∀ y, {x | U (ketL2 y) x ≠ 0}.Finite}

theorem toL2_columnEnd (v : M) : toL2 B (columnEnd B U h v) = U (toL2 B v) := by
  classical
  have key : toL2 B ∘ₗ columnEnd B U h = U.toLinearMap ∘ₗ toL2 B := B.ext fun y ↦ by
    change toL2 B (columnEnd B U h (B y)) = U (toL2 B (B y))
    rw [columnEnd, B.constr_basis, map_sum, toL2_basis_eq_ketL2]
    refine lp.ext (funext fun x ↦ ?_)
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [map_smul, toL2_basis_eq_ketL2, lp.coeFn_smul, Pi.smul_apply, ketL2_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h1
    · rfl
    · exact (not_not.1 fun h2 ↦ h1 ((h y).mem_toFinset.2 h2)).symm
  exact LinearMap.congr_fun key v

theorem isL2Bounded_columnEnd : IsL2Bounded B (columnEnd B U h) ‖U‖ := fun v ↦ by
  rw [toL2_columnEnd]
  exact U.le_opNorm _

theorem extendL2_columnEnd : extendL2 B (columnEnd B U h) = U :=
  extendL2_eq_of_toL2 isL2Bounded_columnEnd fun v ↦ (toL2_columnEnd v).symm

theorem repr_columnEnd (x y : X) : B.repr (columnEnd B U h (B y)) x = U (ketL2 y) x := by
  rw [← toL2_apply, toL2_columnEnd, toL2_basis_eq_ketL2]

end Columns

/-! ### Matrix units -/

section Unit

variable {κ : Type*}

/-- The operator `|a⟩⟨b|`. -/
def unitOp (a b : κ) : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := (innerSL ℂ (ketL2 b)).smulRight (ketL2 a)

theorem norm_ketL2_eq_one {X : Type*} (a : X) : ‖(ketL2 a : ℓ²(X, ℂ))‖ = 1 := by
  classical
  have h1 : ⟪(ketL2 a : ℓ²(X, ℂ)), ketL2 a⟫_ℂ = 1 := by rw [inner_ketL2, ketL2_apply]; simp
  have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (ketL2 a : ℓ²(X, ℂ))
  rw [h1, RCLike.one_re] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2.symm

/-- A matrix element is at most the norm. -/
theorem norm_ketL2_apply_le {X : Type*} (U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (x y : X) :
    ‖U (ketL2 y) x‖ ≤ ‖U‖ := by
  rw [← inner_ketL2]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_ketL2_eq_one, one_mul]
  exact (U.le_opNorm _).trans (by rw [norm_ketL2_eq_one, mul_one])

theorem norm_unitOp_le (a b : κ) : ‖unitOp a b‖ ≤ 1 := by
  rw [unitOp, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
    norm_ketL2_eq_one, norm_ketL2_eq_one, one_mul]

theorem unitOp_apply [DecidableEq κ] (a b x y : κ) :
    unitOp a b (ketL2 y) x = if x = a ∧ y = b then 1 else 0 := by
  change (⟪ketL2 b, ketL2 y⟫_ℂ • ketL2 a : ℓ²(κ, ℂ)) x = _
  rw [inner_ketL2, lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ketL2_apply, smul_eq_mul]
  by_cases h1 : x = a <;> by_cases h2 : y = b
  · rw [ite_eq_left h2.symm, ite_eq_left h1, ite_eq_left (⟨h1, h2⟩ : x = a ∧ y = b), one_mul]
  · rw [ite_eq_right (Ne.symm h2), ite_eq_right (fun h ↦ h2 h.2 : ¬(x = a ∧ y = b)), zero_mul]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1 : ¬(x = a ∧ y = b)), mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1 : ¬(x = a ∧ y = b)), mul_zero]

end Unit

/-! ### The term -/

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼]

/-- **An operator between finitely many states of the sites of `S` is a finite sum of products.** -/
theorem hasSiteProducts_of_finite {S : Finset 𝔼} {K : Finset κ}
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hU : U ∈ (configNet 𝔼 κ).region S) (hU1 : ‖U‖ ≤ 1)
    (hK : ∀ x y, U (ketL2 y) x ≠ 0 → ∀ e ∈ S, x e ∈ K ∧ y e ∈ K) :
    HasSiteProducts S U 1 (K.card ^ (2 * S.card)) := by
  classical
  rcases isEmpty_or_nonempty (𝔼 → κ) with hem | ⟨⟨c₀⟩⟩
  · exact ⟨Empty, inferInstance, Empty.elim, fun a ↦ a.elim, by simp, fun a ↦ a.elim,
      fun a ↦ a.elim, fun a ↦ a.elim, fun x ↦ hem.elim x⟩
  rw [mem_configNet_region_iff] at hU
  let J := (S → K) × (S → K)
  let ext : (S → K) → 𝔼 → κ := fun a e ↦ if he : e ∈ S then (a ⟨e, he⟩ : κ) else c₀ e
  let φ := Fintype.equivFin J
  refine ⟨Fin (Fintype.card J), inferInstance,
    fun i ↦ U (ketL2 (ext (φ.symm i).2)) (ext (φ.symm i).1),
    fun i e ↦ if e ∈ S then unitOp (ext (φ.symm i).1 e) (ext (φ.symm i).2 e) else 1, ?_, fun i ↦ ?_,
    fun i e ↦ ?_, fun i e he ↦ ite_eq_right he, fun x y ↦ ?_⟩
  · rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      ← pow_add, two_mul]
  · exact (norm_ketL2_apply_le U _ _).trans hU1
  · dsimp only
    split_ifs
    exacts [norm_unitOp_le _ _, ContinuousLinearMap.norm_id_le]
  · -- the products vanish unless the states of the sites agree
    have h1 (i : J) :
        ∏ e, (if e ∈ S then unitOp (ext i.1 e) (ext i.2 e) else 1) (ketL2 (y e)) (x e) =
        if (∀ e ∈ S, x e = ext i.1 e ∧ y e = ext i.2 e) ∧ ∀ e ∉ S, x e = y e then 1 else 0 := by
      have h2 (e : 𝔼) : (if e ∈ S then unitOp (ext i.1 e) (ext i.2 e) else 1) (ketL2 (y e)) (x e) =
          if (e ∈ S → x e = ext i.1 e ∧ y e = ext i.2 e) ∧ (e ∉ S → x e = y e)
            then (1 : ℂ) else 0 := by
        by_cases he : e ∈ S
        · simp only [he, ite_true, unitOp_apply, true_imp_iff, not_true, false_imp_iff, and_true]
        · simp only [he, ite_false, false_imp_iff, not_false_iff, true_imp_iff, true_and]
          exact ketL2_apply _ _
      rw [Finset.prod_congr rfl fun e _ ↦ h2 e, Finset.prod_ite_zero]
      simp only [Finset.prod_const_one, Finset.mem_univ, true_imp_iff]
      exact if_congr ⟨fun h ↦ ⟨fun e ↦ (h e).1, fun e ↦ (h e).2⟩, fun h e ↦ ⟨h.1 e, h.2 e⟩⟩ rfl rfl
    rw [φ.symm.sum_comp fun i : J ↦ U (ketL2 (ext i.2)) (ext i.1) *
      ∏ e, (if e ∈ S then unitOp (ext i.1 e) (ext i.2 e) else 1) (ketL2 (y e)) (x e)]
    simp only [h1, mul_ite, mul_one, mul_zero]
    by_cases h0 : U (ketL2 y) x = 0
    · rw [h0]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      split_ifs with h2
      · rw [← h0]
        refine hU.2 _ _ _ _ (fun e he ↦ (h2.1 e he).1.symm) (fun e he ↦ (h2.1 e he).2.symm)
          (fun e he ↦ ?_) h2.2
        simp [ext, he]
      · rfl
    · have h2 := hK x y h0
      have h3 : ∀ e ∉ S, x e = y e := fun e he ↦ by_contra fun hne ↦ h0 (hU.1 x y ⟨e, he, hne⟩)
      set i₀ : J := (fun e ↦ ⟨x e, (h2 e e.property).1⟩,
        fun e ↦ ⟨y e, (h2 e e.property).2⟩) with hi₀
      have h4 : ∀ e ∈ S, x e = ext i₀.1 e ∧ y e = ext i₀.2 e := fun e he ↦ by
        simp [ext, he, hi₀]
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left ⟨h4, h3⟩]
        exact hU.2 _ _ _ _ (fun e he ↦ (h4 e he).1) (fun e he ↦ (h4 e he).2) h3 fun e he ↦ by
          simp [ext, he]
      · intro i _ hne
        refine ite_eq_right fun h ↦ hne (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
        · refine Subtype.ext ?_
          have h5 := (h.1 e e.property).1
          simp only [ext, e.property, dite_true] at h5
          exact h5.symm
        · refine Subtype.ext ?_
          have h5 := (h.1 e e.property).2
          simp only [ext, e.property, dite_true] at h5
          exact h5.symm
      · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The columns of an operator between finitely many states of a few sites are finite. -/
theorem finite_column {S : Finset 𝔼} {K : Finset κ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : ∀ x y : 𝔼 → κ, (∃ e ∉ S, x e ≠ y e) → U (ketL2 y) x = 0)
    (hK : ∀ x y, U (ketL2 y) x ≠ 0 → ∀ e ∈ S, x e ∈ K ∧ y e ∈ K) (y : 𝔼 → κ) :
    {x | U (ketL2 y) x ≠ 0}.Finite := by
  classical
  refine (Fintype.piFinset fun e ↦ insert (y e) K).finite_toSet.subset fun x hx ↦ ?_
  refine Fintype.mem_piFinset.2 fun e ↦ ?_
  by_cases he : e ∈ S
  · exact Finset.mem_insert_of_mem (hK x y hx e he).1
  · exact Finset.mem_insert.2 (.inl (by_contra fun hne ↦ hx (hU x y ⟨e, he, hne⟩)))

/-- **A bounded operator between finitely many states of the sites of `S` is a term made of
operators on single sites**, with at most `|K|^{2 |S|}` products, for every height that vanishes on
these states. -/
theorem exists_isSiteTerm_of_finite {S : Finset 𝔼} {K : Finset κ} {f : κ → ℕ}
    (hf : ∀ l ∈ K, f l = 0) {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : U ∈ (configNet 𝔼 κ).region S) (hU1 : ‖U‖ ≤ 1)
    (hK : ∀ x y, U (ketL2 y) x ≠ 0 → ∀ e ∈ S, x e ∈ K ∧ y e ∈ K) :
    ∃ X X' : Module.End ℂ ((𝔼 → κ) →₀ ℂ), extendL2 (configBasisL2 𝔼 κ) X = U ∧
      extendL2 (configBasisL2 𝔼 κ) X' = star U ∧ IsSiteTerm f S X X' 1 (K.card ^ (2 * S.card)) := by
  classical
  have h0 := (mem_configNet_region_iff.1 hU).1
  have hK' : ∀ x y, star U (ketL2 y) x ≠ 0 → ∀ e ∈ S, x e ∈ K ∧ y e ∈ K := fun x y h e he ↦ by
    rw [star_ketL2_apply] at h
    exact (hK y x (star_ne_zero.1 h) e he).symm
  have h0' : ∀ x y : 𝔼 → κ, (∃ e ∉ S, x e ≠ y e) → star U (ketL2 y) x = 0 :=
    fun x y ⟨e, he, hne⟩ ↦ by rw [star_ketL2_apply, h0 y x ⟨e, he, hne.symm⟩, star_zero]
  have hU' : star U ∈ (configNet 𝔼 κ).region S := by
    have h := mem_configNet_region_iff.1 hU
    refine mem_configNet_region_iff.2 ⟨h0', fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
    rw [star_ketL2_apply, star_ketL2_apply, h.2 y x y' x' h2 h1 (fun e he ↦ (h3 e he).symm)
      fun e he ↦ (h4 e he).symm]
  have hU1' : ‖star U‖ ≤ 1 := by
    rwa [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
  have hraise : ∀ {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      (h1 : ∀ x y : 𝔼 → κ, (∃ e ∉ S, x e ≠ y e) → W (ketL2 y) x = 0)
      (h2 : ∀ x y, W (ketL2 y) x ≠ 0 → ∀ e ∈ S, x e ∈ K ∧ y e ∈ K) (s : 𝔼),
      RaisesBy (configBasisL2 𝔼 κ) (fun k ↦ f (k s)) 1
        (columnEnd (configBasisL2 𝔼 κ) W (finite_column h1 h2)) := fun h1 h2 s k j hj ↦ by
    rw [repr_columnEnd] at hj
    change f (j s) ≤ f (k s) + 1
    by_cases hs : s ∈ S
    · rw [hf _ (h2 j k hj s hs).1]
      exact Nat.zero_le _
    · rw [by_contra fun hne ↦ hj (h1 j k ⟨s, hs, fun h ↦ hne h⟩)]
      exact Nat.le_succ _
  refine ⟨columnEnd _ U (finite_column h0 hK), columnEnd _ (star U) (finite_column h0' hK'),
    extendL2_columnEnd, extendL2_columnEnd,
    { isAdjoint := isAdjoint_iff.2 fun k l ↦ ?_
      nonneg := zero_le_one
      isL2Bounded := isL2Bounded_columnEnd.mono hU1
      products := ⟨⟨1, zero_le_one, isL2Bounded_columnEnd.mono hU1⟩, ?_⟩
      products_adjoint := ⟨⟨1, zero_le_one, isL2Bounded_columnEnd.mono hU1'⟩, ?_⟩
      raisesBy := hraise h0 hK
      raisesBy_adjoint := hraise h0' hK' }⟩
  · rw [repr_columnEnd, repr_columnEnd, star_ketL2_apply]
  · rw [extendL2_columnEnd]
    exact hasSiteProducts_of_finite hU hU1 hK
  · rw [extendL2_columnEnd]
    exact hasSiteProducts_of_finite hU' hU1' hK'

end LocalCutoff

end LGT

end
