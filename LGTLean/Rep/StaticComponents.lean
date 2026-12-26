/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.ChargeScreening

/-!
# The components of a state with static charges

A state `Φ` of a gauge theory with fermions and static charges `W_v` at the vertices is a family of
states `Φ_k` of the theory without the charges, its components in a product basis of the spaces of
the charges (`LGT.GaugeSystem.staticComponent`). The Hamiltonian does not act on the charges:

* `(H Φ)_k = H Φ_k` (`LGT.GaugeSystem.fermionicHamiltonian_staticComponent`);
* `⟨Φ, Φ'⟩ = Σ_k ⟨Φ_k, Φ'_k⟩` (`LGT.GaugeSystem.sum_basisInner_staticComponent`);
* if a gauge transformation `g` acts on the charges by the scalars `ω_v`, then
  `(∏_v ω_v) Θ(g) Φ_k = (Θ(g) Φ)_k` (`LGT.GaugeSystem.gauge_staticComponent`). For a central element
  at one vertex this gives the central charge of the components of a gauge-invariant state.

So the energy with static charges is bounded below by the energies of the states without them that
have the opposite central charges.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [DecidableEq E] {Λ : Lattice V E}
  {ML : E → Type*} {MM W : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] [∀ v, AddCommGroup (W v)]
  [∀ v, Module ℂ (W v)] {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM κW : V → Type*} {κL : E → Type*}
  {R : ∀ v, G →* Module.End ℂ (W v)} {P H : Type*}

/-- The component of a state of a vertex in a basis of the space of its static charge. -/
def chargeCoord (M : Type*) {W κ : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup W]
    [Module ℂ W] (b : Module.Basis κ ℂ W) (k : κ) : M ⊗[ℂ] W →ₗ[ℂ] M :=
  (TensorProduct.rid ℂ M).toLinearMap ∘ₗ (b.coord k).lTensor M

section Coord

variable {M W κ : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
  (b : Module.Basis κ ℂ W) (k : κ)

theorem chargeCoord_tmul (x : M) (w : W) : chargeCoord M b k (x ⊗ₜ[ℂ] w) = b.repr w k • x := by
  simp [chargeCoord]

/-- The operators of the matter commute with the component maps. -/
theorem comp_chargeCoord (A : Module.End ℂ M) :
    A ∘ₗ chargeCoord M b k = chargeCoord M b k ∘ₗ A.rTensor W :=
  TensorProduct.ext' fun x w ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, chargeCoord_tmul,
      chargeCoord_tmul, map_smul]

/-- The scalar product of the states of a vertex is the sum over the components. -/
theorem sum_basisInner_chargeCoord [Fintype κ] {κM : Type*} (bM : Module.Basis κM ℂ M) (x x' : M)
    (w w' : W) : ∑ k, basisInner bM (chargeCoord M b k (x ⊗ₜ[ℂ] w))
      (chargeCoord M b k (x' ⊗ₜ[ℂ] w')) =
        basisInner (bM.tensorProduct b) (x ⊗ₜ[ℂ] w) (x' ⊗ₜ[ℂ] w') := by
  rw [basisInner_tensorProduct_tmul, basisInner_eq_sum b (Finset.subset_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [chargeCoord_tmul, chargeCoord_tmul, map_smul (basisInner bM _), map_smulₛₗ (basisInner bM),
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Complex.star_def]
  ring

end Coord

variable (ML MM) in
/-- **The component of a state with static charges** in the product of the bases `bW v` of the
spaces of the charges. -/
def staticComponent (bW : ∀ v, Module.Basis (κW v) ℂ (W v)) (k : ∀ v, κW v) :
    (⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] e, ML e) →ₗ[ℂ] (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e) :=
  siteMap ML fun v ↦ chargeCoord (MM v) (bW v) (k v)

variable (bW : ∀ v, Module.Basis (κW v) ℂ (W v)) (k : ∀ v, κW v)

section Hamiltonian

variable [Fintype V] {τ : ∀ v, Module.End ℂ (MM v)}

/-- Without signs the dressed maps are the maps. -/
theorem dressedSite_one {MM' : V → Type*} [∀ v, AddCommGroup (MM' v)] [∀ v, Module ℂ (MM' v)]
    (s : ∀ v, MM v →ₗ[ℂ] MM' v) : dressedSite τ (fun _ ↦ 1) s = s :=
  funext fun v ↦ by
    rw [dressedSite, Finset.prod_const_one]
    exact LinearMap.comp_id _

/-- The terms of the Hamiltonian do not act on the static charges. -/
theorem fermionicTerm_comp_staticComponent (K : (tensor Λ link matter).KogutSusskind P H)
    (hτ : ∀ v, (matter v).IsJWString (τ v)) (t : E ⊕ V ⊕ P ⊕ H) :
    K.fermionicTerm τ t ∘ₗ staticComponent ML MM bW k = staticComponent ML MM bW k ∘ₗ
      (K.withStatic R).fermionicTerm (fun v ↦ (τ v).rTensor (W v)) t := by
  rcases t with e | v | p | h
  · exact linkEmb_comp_siteMap Λ link _ _ _ e _
  · have h1 := matterEmb_comp_siteMap Λ link (fun v ↦ (matter v).withStatic (R v)) matter
      (c := 1) (s := fun v ↦ chargeCoord (MM v) (bW v) (k v)) (A := (K.mass v).rTensor (W v))
      (A' := K.mass v) (v := v) (by rw [one_smul]; exact comp_chargeCoord _ _ _)
    rwa [one_smul] at h1
  · change (K.plaquetteCoupling p • _) ∘ₗ _ = _ ∘ₗ (K.plaquetteCoupling p • _)
    rw [LinearMap.smul_comp, LinearMap.comp_smul]
    exact congrArg _ (wilsonLoop_comp_siteMap Λ link _ _ _ _)
  · change (K.hopCoupling h • _) ∘ₗ _ = _ ∘ₗ (K.hopCoupling h • _)
    rw [LinearMap.smul_comp, LinearMap.comp_smul]
    have hτ' := fun v ↦ (hτ v).withStatic (R v)
    have h1 := fermionHopping_comp_dressedSiteMap Λ link
      (matter := fun v ↦ (matter v).withStatic (R v)) (matter' := matter)
      (τ := fun v ↦ (τ v).rTensor (W v)) (τ' := τ) (σ := fun _ ↦ 1)
      (s := fun v ↦ chargeCoord (MM v) (bW v) (k v))
      (fun v ↦ by
        rw [comp_chargeCoord]
        simp [signScalar]) (x := (K.hop h).1) (y := (K.hop h).2.1) rfl rfl
      ((hτ' _).anticomm_ψdag) ((hτ' _).anticomm_ψ) (fun a ↦ comp_chargeCoord _ _ _)
      (fun a ↦ comp_chargeCoord _ _ _) (K.hop h).2.2
    rw [dressedSite_one] at h1
    exact congrArg _ h1

/-- **The Hamiltonian does not act on the static charges.** -/
theorem fermionicHamiltonian_staticComponent [Fintype E] [Fintype P] [Fintype H]
    (K : (tensor Λ link matter).KogutSusskind P H) (hτ : ∀ v, (matter v).IsJWString (τ v))
    (Φ : (⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    K.fermionicHamiltonian τ (staticComponent ML MM bW k Φ) = staticComponent ML MM bW k
      ((K.withStatic R).fermionicHamiltonian (fun v ↦ (τ v).rTensor (W v)) Φ) := by
  rw [KogutSusskind.fermionicHamiltonian, KogutSusskind.fermionicHamiltonian,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ ↦
    LinearMap.congr_fun (fermionicTerm_comp_staticComponent bW k K hτ t) Φ

/-- **The central charge of a component**: a gauge transformation that acts on the static charges by
scalars acts on a component by the inverse of their product, up to the action on the state. -/
theorem gauge_staticComponent [Fintype E] {g : V → G} {ω : V → ℂ}
    (hω : ∀ v w, R v (g v) w = ω v • w)
    (Φ : (⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    (∏ v, ω v) • ((tensor Λ link matter).gauge g : Module.End ℂ _)
        (staticComponent ML MM bW k Φ) = staticComponent ML MM bW k
      (((tensor Λ link fun v ↦ (matter v).withStatic (R v)).gauge g : Module.End ℂ _) Φ) := by
  have h : (∏ v, ω v) • (((tensor Λ link matter).gauge g : Module.End ℂ _) ∘ₗ
      staticComponent ML MM bW k) = staticComponent ML MM bW k ∘ₗ
        ((tensor Λ link fun v ↦ (matter v).withStatic (R v)).gauge g : Module.End ℂ _) := by
    refine ext_tprod fun m l ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, staticComponent, siteMap_tprod,
      tensor_gauge_tprod]
    rw [TensorProduct.smul_tmul']
    refine congrArg (· ⊗ₜ[ℂ] _) (((PiTensorProduct.tprod ℂ).map_smul_univ ω _).symm.trans ?_)
    congr 1
    funext v
    have h1 : ω v • ((matter v).charge (g v) : Module.End ℂ (MM v)) ∘ₗ
        chargeCoord (MM v) (bW v) (k v) = chargeCoord (MM v) (bW v) (k v) ∘ₗ
          (((matter v).withStatic (R v)).charge (g v) : Module.End ℂ _) :=
      TensorProduct.ext' fun x w ↦ by
        change ω v • ((matter v).charge (g v) : Module.End ℂ (MM v))
          (chargeCoord (MM v) (bW v) (k v) (x ⊗ₜ[ℂ] w)) = _
        rw [LinearMap.comp_apply, Matter.coe_charge_withStatic, TensorProduct.map_tmul,
          chargeCoord_tmul, chargeCoord_tmul, hω, LinearEquiv.map_smul, Finsupp.smul_apply,
          map_smul, smul_eq_mul, mul_smul]
    exact LinearMap.congr_fun h1 (m v)
  exact LinearMap.congr_fun h Φ

/-- **The components of a gauge-invariant state** have the opposite of the charges of the static
charges. -/
theorem prod_smul_gauge_staticComponent [Fintype E] {g : V → G} {ω : V → ℂ}
    (hω : ∀ v w, R v (g v) w = ω v • w)
    {Φ : (⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] e, ML e)}
    (hΦ : Φ ∈ (tensor Λ link fun v ↦ (matter v).withStatic (R v)).physical) :
    (∏ v, ω v) • ((tensor Λ link matter).gauge g : Module.End ℂ _)
      (staticComponent ML MM bW k Φ) = staticComponent ML MM bW k Φ := by
  rw [gauge_staticComponent bW k hω, (mem_physical_iff _ Φ).1 hΦ g]

end Hamiltonian

/-- **The scalar product is the sum over the components.** -/
theorem sum_basisInner_staticComponent [Fintype V] [Finite E] [∀ v, Fintype (κW v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (bL : ∀ e, Module.Basis (κL e) ℂ (ML e))
    (Φ Φ' : (⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    ∑ k, basisInner (productBasis bM bL) (staticComponent ML MM bW k Φ)
        (staticComponent ML MM bW k Φ') =
      basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL) Φ Φ' := by
  have : Fintype E := Fintype.ofFinite E
  have h : ∑ k, ((basisInner (productBasis bM bL)).comp (staticComponent ML MM bW k)).compl₂
      (staticComponent ML MM bW k) =
        basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL) := by
    refine LinearMap.ext_basis (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL)
      (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL) fun p q ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      productBasis_apply, staticComponent, siteMap_tprod]
    simp only [productBasis, basisInner_tensorProduct_tmul, basisInner_piTensorProduct_tprod]
    rw [← Finset.sum_mul]
    refine congrArg (· * _) ?_
    simp only [Module.Basis.tensorProduct_apply']
    rw [← Finset.prod_congr rfl fun v _ ↦ sum_basisInner_chargeCoord (bW v) (bM v) _ _ _ _,
      Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h Φ) Φ'
  simpa only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply] using h1

end GaugeSystem

end LGT

end
