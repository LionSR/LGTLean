/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Reduction.ProductVacuum.ProductIsometry

/-!
# The change of the basis of a site

The operators on `ℓ²(𝔼 → κ)` describe a system whose sites have the states `b_k`, `k ∈ κ`, an
orthonormal basis of a vector space `S` with an inner product. Let `b'_k`, `k ∈ κ'`, be another
basis for the same inner product, and `σ : κ ≃ κ'` a bijection. For every finite set `B` of sites
the unitary

`W_B : ℓ²(𝔼 → κ) → ℓ²(𝔼 → κ')`

changes the basis at the sites of `B`, and relabels the basis vectors by `σ` at the other sites
(`ManyBody.siteBasisChange`). If `𝔼` is infinite there is no unitary that changes the basis at all
sites. But for an operator `X` on the sites of `A` the operator `W_B X W_B*` does not depend on
`B ⊇ A` (`ManyBody.conj_siteBasisChange_eq`), and it is an operator on the sites of `A`
(`ManyBody.conj_siteBasisChange_mem`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter LGT LGT.ProductVacuum Topology
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {𝔼 κ κ' S : Type*}

/-! ### Unitary products -/

section Unitary

variable [AddCommGroup S] [Module ℂ S] {b : Module.Basis κ ℂ S} {u : S ≃ₗ[ℂ] S}
  (hu : ∀ f f', basisInner b (u f) (u f') = basisInner b f f')

include hu in
theorem basisInner_symm_map (f f' : S) :
    basisInner b (u.symm f) (u.symm f') = basisInner b f f' := by
  rw [← hu, u.apply_symm_apply, u.apply_symm_apply]

/-- The product of the inverse is the adjoint of the product. -/
theorem inner_productIsometry_symm (B : Finset 𝔼) (f g : ConfigL2 𝔼 κ) :
    ⟪f, productIsometry B (w := fun _ ↦ (u.symm : Module.End ℂ S))
      (fun _ ↦ basisInner_symm_map hu) g⟫_ℂ =
      ⟪productIsometry B (w := fun _ ↦ (u : Module.End ℂ S)) (fun _ ↦ hu) f, g⟫_ℂ := by
  classical
  set P := productIsometry (𝔼 := 𝔼) B (w := fun _ ↦ (u : Module.End ℂ S)) fun _ ↦ hu
  set P' := productIsometry (𝔼 := 𝔼) B (w := fun _ ↦ (u.symm : Module.End ℂ S))
    fun _ ↦ basisInner_symm_map hu
  have key : P'.toContinuousLinearMap = ContinuousLinearMap.adjoint P.toContinuousLinearMap := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    rw [← inner_ketL2 x (ContinuousLinearMap.adjoint _ _), ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, inner_ketL2]
    change P' (ketL2 y) x = star (P (ketL2 x) y)
    rw [productIsometry_ketL2_apply, productIsometry_ketL2_apply]
    by_cases h : ∀ t ∉ B, x t = y t
    · rw [ite_eq_left h, ite_eq_left fun t ht ↦ (h t ht).symm, star_prod]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [← basisInner_basis_right, ← basisInner_basis_left]
      change basisInner b (b (x t)) (u.symm (b (y t))) = basisInner b (u (b (x t))) (b (y t))
      rw [← hu, u.apply_symm_apply]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h fun t ht ↦ (h' t ht).symm, star_zero]
  change ⟪f, P'.toContinuousLinearMap g⟫_ℂ = _
  rw [key, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- **The unitary product `∏_{t ∈ B} u`** of a unitary map `u` of the states of a site. -/
def productUnitary (B : Finset 𝔼) : ConfigL2 𝔼 κ ≃ₗᵢ[ℂ] ConfigL2 𝔼 κ :=
  .ofLinearIsometry (productIsometry B (w := fun _ ↦ (u : Module.End ℂ S)) fun _ ↦ hu)
    (productIsometry B (w := fun _ ↦ (u.symm : Module.End ℂ S))
      fun _ ↦ basisInner_symm_map hu).toLinearMap
    (LinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ by
      have h1 := inner_productIsometry_symm (basisInner_symm_map hu) B g
        (productIsometry B (w := fun _ ↦ (u.symm : Module.End ℂ S))
          (fun _ ↦ basisInner_symm_map hu) f)
      rw [LinearIsometry.inner_map_map] at h1
      exact h1)
    (LinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦
      (inner_productIsometry_symm hu B g _).trans (LinearIsometry.inner_map_map _ _ _))

theorem productUnitary_apply (B : Finset 𝔼) (f : ConfigL2 𝔼 κ) : productUnitary hu B f =
    productIsometry B (w := fun _ ↦ (u : Module.End ℂ S)) (fun _ ↦ hu) f := rfl

theorem productUnitary_mem (B : Finset 𝔼) :
    ((productUnitary hu B : ConfigL2 𝔼 κ ≃ₗᵢ[ℂ] ConfigL2 𝔼 κ) :
      ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region B :=
  productIsometry_mem (w := fun _ ↦ (u : Module.End ℂ S)) fun _ ↦ hu

theorem productUnitary_symm_mem (B : Finset 𝔼) :
    ((productUnitary hu B : ConfigL2 𝔼 κ ≃ₗᵢ[ℂ] ConfigL2 𝔼 κ).symm :
      ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region B :=
  productIsometry_mem (w := fun _ ↦ (u.symm : Module.End ℂ S)) fun _ ↦ basisInner_symm_map hu

/-- The product over a disjoint union. -/
theorem productUnitary_union [DecidableEq 𝔼] {A B : Finset 𝔼} (hAB : Disjoint A B)
    (f : ConfigL2 𝔼 κ) :
    productUnitary hu (A ∪ B) f = productUnitary hu A (productUnitary hu B f) := by
  classical
  refine DFunLike.congr_fun (ext_ketL2 (S := ((productUnitary hu (A ∪ B) :
    ConfigL2 𝔼 κ ≃ₗᵢ[ℂ] ConfigL2 𝔼 κ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (T := ((productUnitary hu A : ConfigL2 𝔼 κ ≃ₗᵢ[ℂ] ConfigL2 𝔼 κ) :
      ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) * (productUnitary hu B : ConfigL2 𝔼 κ ≃ₗᵢ[ℂ] _))
    fun y ↦ lp.ext (funext fun x ↦ ?_)) f
  rw [configNet_mul_apply hAB (productUnitary_mem hu A) (productUnitary_mem hu B)]
  change productIsometry _ (fun _ ↦ hu) (ketL2 y) x = productIsometry _ (fun _ ↦ hu) (ketL2 _) x *
    productIsometry _ (fun _ ↦ hu) (ketL2 y) _
  rw [productIsometry_ketL2_apply, productIsometry_ketL2_apply, productIsometry_ketL2_apply]
  have hB : ∀ t ∈ B, t ∉ A := fun t h h' ↦ Finset.disjoint_left.1 hAB h' h
  have h1 : ∀ t ∉ A, x t = A.piecewise y x t := fun t ht ↦ by
    rw [Finset.piecewise_eq_of_notMem _ _ _ ht]
  rw [ite_eq_left h1, Finset.prod_union hAB]
  by_cases h : ∀ t ∉ A ∪ B, x t = y t
  · rw [ite_eq_left h, ite_eq_left fun t ht ↦ ?_]
    · refine congrArg₂ _ (Finset.prod_congr rfl fun t ht ↦ ?_)
        (Finset.prod_congr rfl fun t ht ↦ ?_)
      · rw [Finset.piecewise_eq_of_mem _ _ _ ht]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ (hB t ht)]
    · by_cases htA : t ∈ A
      · rw [Finset.piecewise_eq_of_mem _ _ _ htA]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ htA]
        exact h t (by simp [ht, htA])
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h fun t ht ↦ ?_, mul_zero]
    rw [Finset.mem_union, not_or] at ht
    have h2 := h' t ht.2
    rwa [Finset.piecewise_eq_of_notMem _ _ _ ht.1] at h2

/-- The conjugation with the product maps the operators on `A` to operators on `A`. -/
theorem conj_productUnitary_mem {A : Finset 𝔼} {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region A) :
    (productUnitary hu A).conjStarAlgEquiv X ∈ (configNet 𝔼 κ).region A :=
  mul_mem (productUnitary_mem hu A) (mul_mem hX (productUnitary_symm_mem hu A))

/-- The conjugation of an operator on `A` depends on the sites of `A` only. -/
theorem conj_productUnitary_eq {A B : Finset 𝔼} (hAB : A ⊆ B)
    {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hX : X ∈ (configNet 𝔼 κ).region A) :
    (productUnitary hu B).conjStarAlgEquiv X = (productUnitary hu A).conjStarAlgEquiv X := by
  classical
  have h1 : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have h2 : ∀ f, productUnitary hu (B \ A) (X f) = X (productUnitary hu (B \ A) f) := fun f ↦
    DFunLike.congr_fun ((configNet 𝔼 κ).commute_of_disjoint h1.symm
      (productUnitary_mem hu (B \ A)) hX).eq f
  refine ContinuousLinearMap.ext fun f ↦ ?_
  obtain ⟨g, rfl⟩ := (productUnitary hu B).surjective f
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  have h3 : ∀ f, productUnitary hu B f = productUnitary hu A (productUnitary hu (B \ A) f) :=
    fun f ↦ by rw [← productUnitary_union hu h1, Finset.union_sdiff_of_subset hAB]
  rw [h3, h3, LinearIsometryEquiv.symm_apply_apply, h2]

end Unitary

/-! ### The change of the basis -/

section Relabel

variable (𝔼) in
/-- The configurations after a relabelling of the states of the sites. -/
def stateRelabel (σ : κ ≃ κ') : (𝔼 → κ) ↪ (𝔼 → κ') :=
  ⟨fun x t ↦ σ (x t), fun _ _ h ↦ funext fun t ↦ σ.injective (congrFun h t)⟩

theorem embedL2_stateRelabel_symm (σ : κ ≃ κ') (f : ConfigL2 𝔼 κ) :
    embedL2 (stateRelabel 𝔼 σ.symm) (embedL2 (stateRelabel 𝔼 σ) f) = f :=
  DFunLike.congr_fun (ext_ketL2 (S := (embedL2 (stateRelabel 𝔼 σ.symm)).toContinuousLinearMap ∘L
    (embedL2 (stateRelabel 𝔼 σ)).toContinuousLinearMap) (T := ContinuousLinearMap.id ℂ _)
    fun y ↦ by
      change embedL2 _ (embedL2 _ (ketL2 y)) = ketL2 y
      rw [embedL2_ketL2, embedL2_ketL2]
      exact congrArg ketL2 (funext fun t ↦ σ.symm_apply_apply _)) f

variable (𝔼) in
/-- The unitary of a relabelling of the states of the sites. -/
def stateRelabelL2 (σ : κ ≃ κ') : ConfigL2 𝔼 κ ≃ₗᵢ[ℂ] ConfigL2 𝔼 κ' :=
  .ofLinearIsometry (embedL2 (stateRelabel 𝔼 σ)) (embedL2 (stateRelabel 𝔼 σ.symm)).toLinearMap
    (LinearMap.ext (embedL2_stateRelabel_symm σ.symm))
    (LinearMap.ext (embedL2_stateRelabel_symm σ))

theorem stateRelabelL2_apply (σ : κ ≃ κ') (f : ConfigL2 𝔼 κ) (x : 𝔼 → κ') :
    stateRelabelL2 𝔼 σ f x = f fun t ↦ σ.symm (x t) := by
  have h := embedL2_apply_map (stateRelabel 𝔼 σ) f fun t ↦ σ.symm (x t)
  have hx : stateRelabel 𝔼 σ (fun t ↦ σ.symm (x t)) = x := funext fun t ↦ σ.apply_symm_apply _
  rw [hx] at h
  exact h

theorem conj_stateRelabelL2_mem (σ : κ ≃ κ') {A : Finset 𝔼}
    {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hX : X ∈ (configNet 𝔼 κ).region A) :
    (stateRelabelL2 𝔼 σ).conjStarAlgEquiv X ∈ (configNet 𝔼 κ').region A := by
  have key : ∀ x y : 𝔼 → κ', (stateRelabelL2 𝔼 σ).conjStarAlgEquiv X (ketL2 y) x =
      X (ketL2 fun t ↦ σ.symm (y t)) fun t ↦ σ.symm (x t) := fun x y ↦ by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, stateRelabelL2_apply]
    refine congrArg (fun f : ConfigL2 𝔼 κ ↦ X f _) ?_
    exact embedL2_ketL2 (stateRelabel 𝔼 σ.symm) y
  rw [mem_configNet_region_iff] at hX ⊢
  refine ⟨fun x y ⟨t, ht, hxy⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [key]
    exact hX.1 _ _ ⟨t, ht, fun h ↦ hxy (σ.symm.injective h)⟩
  · rw [key, key]
    exact hX.2 _ _ _ _ (fun t ht ↦ congrArg _ (hx t ht)) (fun t ht ↦ congrArg _ (hy t ht))
      (fun t ht ↦ congrArg _ (hxy t ht)) fun t ht ↦ congrArg _ (hxy' t ht)

end Relabel

section BasisChange

variable [AddCommGroup S] [Module ℂ S] {b : Module.Basis κ ℂ S} {b' : Module.Basis κ' ℂ S}
  (h : ∀ f f', basisInner b f f' = basisInner b' f f') (σ : κ ≃ κ')

/-- The coefficients in the first basis of the image under `b'_{σ k} ↦ b_k` are the coefficients in
the second basis. -/
theorem repr_reindex_equiv (f : S) : (b.reindex σ).repr (b'.equiv b σ.symm f) = b'.repr f := by
  have key : (b.reindex σ).repr.toLinearMap ∘ₗ (b'.equiv b σ.symm).toLinearMap =
      b'.repr.toLinearMap := b'.ext fun j ↦ by
    change (b.reindex σ).repr (b'.equiv b σ.symm (b' j)) = b'.repr (b' j)
    rw [Module.Basis.equiv_apply, ← Module.Basis.reindex_apply, Module.Basis.repr_self,
      Module.Basis.repr_self]
  exact LinearMap.congr_fun key f

theorem repr_equiv_apply (f : S) (k : κ) : b.repr (b'.equiv b σ.symm f) k = b'.repr f (σ k) := by
  rw [← repr_reindex_equiv (b := b) σ f, Module.Basis.repr_reindex_apply, σ.symm_apply_apply]

include h in
theorem basisInner_equiv (f f' : S) :
    basisInner b (b'.equiv b σ.symm f) (b'.equiv b σ.symm f') = basisInner b f f' := by
  rw [h f f', ← basisInner_reindex b σ, basisInner_apply, basisInner_apply, repr_reindex_equiv,
    repr_reindex_equiv]

/-- **The change of the basis at the sites of `B`**, from `b` to `b'`; at the other sites the basis
vectors are relabelled by `σ`. -/
def siteBasisChange (B : Finset 𝔼) : ConfigL2 𝔼 κ ≃ₗᵢ[ℂ] ConfigL2 𝔼 κ' :=
  (productUnitary (basisInner_equiv h σ) B).trans (stateRelabelL2 𝔼 σ)

open Classical in
/-- **The matrix elements of the change of the basis.** -/
theorem siteBasisChange_ketL2_apply (B : Finset 𝔼) (x : 𝔼 → κ') (y : 𝔼 → κ) :
    siteBasisChange h σ B (ketL2 y) x =
      if ∀ t ∉ B, x t = σ (y t) then ∏ t ∈ B, b'.repr (b (y t)) (x t) else 0 := by
  change stateRelabelL2 𝔼 σ (productIsometry B (fun _ ↦ basisInner_equiv h σ) (ketL2 y)) x = _
  rw [stateRelabelL2_apply, productIsometry_ketL2_apply]
  refine ite_congr (propext (forall₂_congr fun t _ ↦ σ.symm_apply_eq)) (fun _ ↦ ?_) fun _ ↦ rfl
  refine Finset.prod_congr rfl fun t _ ↦ (repr_equiv_apply σ _ _).trans ?_
  rw [σ.apply_symm_apply]

/-- The conjugation with the change of the basis maps the operators on `A` to operators on `A`. -/
theorem conj_siteBasisChange_mem {A : Finset 𝔼} {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region A) :
    (siteBasisChange h σ A).conjStarAlgEquiv X ∈ (configNet 𝔼 κ').region A := by
  rw [siteBasisChange, LinearIsometryEquiv.conjStarAlgEquiv_trans, StarAlgEquiv.trans_apply]
  exact conj_stateRelabelL2_mem σ (conj_productUnitary_mem _ hX)

/-- **The conjugation of an operator on `A` depends on the sites of `A` only.** -/
theorem conj_siteBasisChange_eq {A B : Finset 𝔼} (hAB : A ⊆ B)
    {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hX : X ∈ (configNet 𝔼 κ).region A) :
    (siteBasisChange h σ B).conjStarAlgEquiv X = (siteBasisChange h σ A).conjStarAlgEquiv X := by
  rw [siteBasisChange, siteBasisChange, LinearIsometryEquiv.conjStarAlgEquiv_trans,
    LinearIsometryEquiv.conjStarAlgEquiv_trans, StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply,
    conj_productUnitary_eq _ hAB hX]

/-- **The inverse is the change from `b'` to `b`.** -/
theorem siteBasisChange_symm (B : Finset 𝔼) :
    (siteBasisChange h σ B).symm = siteBasisChange (fun f f' ↦ (h f f').symm) σ.symm B := by
  classical
  have key : ∀ y, (siteBasisChange h σ B).symm (ketL2 y) =
      siteBasisChange (fun f f' ↦ (h f f').symm) σ.symm B (ketL2 y) := fun y ↦ by
    refine lp.ext (funext fun x ↦ ?_)
    rw [← inner_ketL2 x ((siteBasisChange h σ B).symm _), ← (siteBasisChange h σ B).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply, ← inner_conj_symm, inner_ketL2]
    change star _ = _
    rw [siteBasisChange_ketL2_apply, siteBasisChange_ketL2_apply]
    by_cases h' : ∀ t ∉ B, y t = σ (x t)
    · rw [ite_eq_left h', ite_eq_left fun t ht ↦ (σ.symm_apply_eq.2 (h' t ht)).symm, star_prod]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [← basisInner_basis_right, ← basisInner_basis_left, h]
    · rw [ite_eq_right h', ite_eq_right fun h1 ↦ h' fun t ht ↦ σ.symm_apply_eq.1 (h1 t ht).symm,
        star_zero]
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  exact DFunLike.congr_fun (ext_ketL2
    (S := ((siteBasisChange h σ B).symm : ConfigL2 𝔼 κ' →L[ℂ] ConfigL2 𝔼 κ))
    (T := (siteBasisChange (fun f f' ↦ (h f f').symm) σ.symm B :
      ConfigL2 𝔼 κ' →L[ℂ] ConfigL2 𝔼 κ)) key) f

end BasisChange

end ManyBody

end
