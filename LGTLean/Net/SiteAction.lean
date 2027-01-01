/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisL2
import LGTLean.Net.ConfigurationSpace
import LGTLean.Net.Leakage.Adjoint
import LGTLean.Net.Leakage.DiagonalEnd
import LGTLean.Net.Leakage.Window
import LGTLean.Net.ProductFormula.DrivenWeights

/-!
# An operator of one site on the configurations of infinitely many sites

Let every site of a set `𝔼`, which may be infinite, carry a copy of a vector space `M` with the
basis `b` indexed by `κ`. The configurations `𝔼 → κ` index an orthonormal basis of
`ManyBody.ConfigL2 𝔼 κ`.

* `ManyBody.siteAction b x`: the action of an operator of `M` on the site `x`, an algebra
  homomorphism into the operators on the finitely supported functions of the configurations. It is
  an action on one factor (`ManyBody.isFactorAction_siteAction`), and so inherits adjoints and
  heights from `M`.
* `ManyBody.extendL2_siteAction_mem`: if it is bounded, its extension to `ConfigL2` belongs to the
  local algebra of `{x}` of `ManyBody.configNet`.

These statements mention no gauge theory and belong in QICLean, next to
`LGTLean.Net.ConfigurationSpace`.
-/

open LGT
open scoped lp

noncomputable section

namespace ManyBody

variable {𝔼 κ M : Type*}

variable (𝔼 κ) in
/-- The basis of the finitely supported functions of the configurations. -/
def configBasisL2 : Module.Basis (𝔼 → κ) ℂ ((𝔼 → κ) →₀ ℂ) := Finsupp.basisSingleOne

theorem configBasisL2_apply (k : 𝔼 → κ) : configBasisL2 𝔼 κ k = Finsupp.single k 1 := by
  rw [configBasisL2, Finsupp.coe_basisSingleOne]

theorem toL2_configBasisL2 (k : 𝔼 → κ) :
    toL2 (configBasisL2 𝔼 κ) (configBasisL2 𝔼 κ k) = ketL2 k :=
  lp.ext (funext fun k' ↦ by
    classical
    rw [toL2_apply, Module.Basis.repr_self, ketL2_apply, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl)

variable [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- The states of the site `x` placed in the configuration `y`. -/
def placeSite (x : 𝔼) (y : 𝔼 → κ) : M →ₗ[ℂ] ((𝔼 → κ) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (Function.update y x) ∘ₗ b.repr.toLinearMap

theorem placeSite_basis (x : 𝔼) (y : 𝔼 → κ) (a : κ) :
    placeSite b x y (b a) = configBasisL2 𝔼 κ (Function.update y x a) := by
  rw [placeSite, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, b.repr_self,
    configBasisL2_apply]
  exact Finsupp.mapDomain_single

theorem placeSite_update (x : 𝔼) (y : 𝔼 → κ) (a : κ) :
    placeSite b x (Function.update y x a) = placeSite b x y :=
  b.ext fun a' ↦ by rw [placeSite_basis, placeSite_basis, Function.update_idem]

/-- The linear map underlying `ManyBody.siteAction`. -/
def siteActionLinear (x : 𝔼) : Module.End ℂ M →ₗ[ℂ] Module.End ℂ ((𝔼 → κ) →₀ ℂ) where
  toFun A := (configBasisL2 𝔼 κ).constr ℂ fun y ↦ placeSite b x y (A (b (y x)))
  map_add' A B := (configBasisL2 𝔼 κ).ext fun y ↦ by
    simp only [Module.Basis.constr_basis, LinearMap.add_apply, map_add]
  map_smul' c A := (configBasisL2 𝔼 κ).ext fun y ↦ by
    simp only [Module.Basis.constr_basis, LinearMap.smul_apply, map_smul, RingHom.id_apply]

theorem siteActionLinear_basis (x : 𝔼) (A : Module.End ℂ M) (y : 𝔼 → κ) :
    siteActionLinear b x A (configBasisL2 𝔼 κ y) = placeSite b x y (A (b (y x))) :=
  (configBasisL2 𝔼 κ).constr_basis ℂ _ y

theorem siteActionLinear_placeSite (x : 𝔼) (A : Module.End ℂ M) (y : 𝔼 → κ) (m : M) :
    siteActionLinear b x A (placeSite b x y m) = placeSite b x y (A m) := by
  have h : siteActionLinear b x A ∘ₗ placeSite b x y = placeSite b x y ∘ₗ A := b.ext fun a ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, placeSite_basis, siteActionLinear_basis,
      placeSite_update, Function.update_self]
  exact LinearMap.congr_fun h m

/-- **The action of an operator on the site `x`** of the configurations of all sites. -/
def siteAction (x : 𝔼) : Module.End ℂ M →ₐ[ℂ] Module.End ℂ ((𝔼 → κ) →₀ ℂ) :=
  AlgHom.ofLinearMap (siteActionLinear b x)
    ((configBasisL2 𝔼 κ).ext fun y ↦ by
      rw [siteActionLinear_basis, one_apply_eq_self, placeSite_basis, Function.update_eq_self]
      rfl)
    fun A B ↦ (configBasisL2 𝔼 κ).ext fun y ↦ by
      rw [siteActionLinear_basis, mul_apply_eq_comp, mul_apply_eq_comp,
        siteActionLinear_basis, siteActionLinear_placeSite]

theorem siteAction_basis (x : 𝔼) (A : Module.End ℂ M) (y : 𝔼 → κ) :
    siteAction b x A (configBasisL2 𝔼 κ y) = placeSite b x y (A (b (y x))) :=
  siteActionLinear_basis b x A y

/-- The action on a site is an action on one factor. -/
theorem isFactorAction_siteAction (x : 𝔼) :
    IsFactorAction (configBasisL2 𝔼 κ) b (fun k ↦ k x) (fun k a ↦ Function.update k x a)
      (siteAction b x) where
  coord_upd k m := Function.update_self _ _ _
  upd_coord k := Function.update_eq_self _ _
  upd_upd k m m' := Function.update_idem _ _ _
  apply_basis A k := by
    rw [siteAction_basis, placeSite, LinearMap.comp_apply]
    refine Finsupp.sum_congr fun m _ ↦ ?_
    rw [configBasisL2_apply, Finsupp.smul_single, smul_eq_mul, mul_one]

variable {b}

/-- **An operator on a site is local.** -/
theorem extendL2_siteAction_mem (x : 𝔼) {A : Module.End ℂ M} {C : ℝ}
    (hA : IsL2Bounded (configBasisL2 𝔼 κ) (siteAction b x A) C) :
    extendL2 (configBasisL2 𝔼 κ) (siteAction b x A) ∈ (configNet 𝔼 κ).region {x} := by
  classical
  have h : ∀ k y : 𝔼 → κ, extendL2 (configBasisL2 𝔼 κ) (siteAction b x A) (ketL2 y) k =
      if k = Function.update y x (k x) then b.repr (A (b (y x))) (k x) else 0 := fun k y ↦ by
    rw [← toL2_configBasisL2, extendL2_toL2 hA, toL2_apply,
      (isFactorAction_siteAction b x).repr_apply]
  refine mem_configNet_region_iff.2 ⟨fun k y ⟨z, hz, hkz⟩ ↦ ?_, fun k y k' y' h1 h2 h3 h4 ↦ ?_⟩
  · rw [h, ite_eq_right]
    intro e
    rw [Finset.mem_singleton] at hz
    exact hkz (by rw [e, Function.update_of_ne hz])
  · have h5 : ∀ {k y : 𝔼 → κ}, (∀ e ∉ ({x} : Finset 𝔼), k e = y e) →
        k = Function.update y x (k x) := fun {k y} hky ↦ funext fun e ↦ by
      by_cases he : e = x
      · subst he; rw [Function.update_self]
      · rw [Function.update_of_ne he]; exact hky e (by simpa using he)
    rw [h, h, ite_eq_left (h5 h3), ite_eq_left (h5 h4), h1 x (Finset.mem_singleton_self x),
      h2 x (Finset.mem_singleton_self x)]

/-! ### Bounded local operators -/

/-- A bounded operator on the finitely supported functions of the configurations whose extension is
an operator of the sites of `Λ`. -/
def IsBoundedLocal (Λ : Finset 𝔼) (A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) : Prop :=
  ∃ C, 0 ≤ C ∧ IsL2Bounded (configBasisL2 𝔼 κ) A C ∧
    extendL2 (configBasisL2 𝔼 κ) A ∈ (configNet 𝔼 κ).region Λ

namespace IsBoundedLocal

variable {Λ : Finset 𝔼} {A B : Module.End ℂ ((𝔼 → κ) →₀ ℂ)}

omit [DecidableEq 𝔼]

theorem mono {Λ' : Finset 𝔼} (h : IsBoundedLocal Λ A) (hΛ : Λ ⊆ Λ') : IsBoundedLocal Λ' A :=
  let ⟨C, hC, h1, h2⟩ := h
  ⟨C, hC, h1, (configNet 𝔼 κ).mono hΛ h2⟩

theorem mul (h : IsBoundedLocal Λ A) (h' : IsBoundedLocal Λ B) : IsBoundedLocal Λ (A * B) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  obtain ⟨C', hC', h1', h2'⟩ := h'
  exact ⟨C * C', by positivity, h1.mul hC h1', extendL2_mul hC h1 h1' ▸ mul_mem h2 h2'⟩

theorem add (h : IsBoundedLocal Λ A) (h' : IsBoundedLocal Λ B) : IsBoundedLocal Λ (A + B) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  obtain ⟨C', hC', h1', h2'⟩ := h'
  exact ⟨C + C', by positivity, h1.add h1', extendL2_add h1 h1' ▸ add_mem h2 h2'⟩

theorem smul (h : IsBoundedLocal Λ A) (z : ℂ) : IsBoundedLocal Λ (z • A) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  exact ⟨_, by positivity, h1.smul z, extendL2_smul h1 z ▸ Subalgebra.smul_mem _ h2 z⟩

theorem one : IsBoundedLocal Λ (1 : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) :=
  ⟨1, zero_le_one, .one, by
    rw [extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl]
    exact one_mem _⟩

theorem zero : IsBoundedLocal Λ (0 : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) := by
  simpa using (one (Λ := Λ) (κ := κ)).smul 0

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ ((𝔼 → κ) →₀ ℂ)}
    (h : ∀ i ∈ s, IsBoundedLocal Λ (A i)) : IsBoundedLocal Λ (∑ i ∈ s, A i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) zero h

end IsBoundedLocal

end ManyBody

end
