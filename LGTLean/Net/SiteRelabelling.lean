/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteAction

/-!
# A permutation of the sites as a unitary operator

A permutation `τ` of the sites moves the state of the site `s` to the site `τ s`. On `ℓ²` this is
the unitary operator `(U ψ)(k) = ψ(k ∘ τ)` (`ManyBody.relabelL2`), on the finitely supported
functions the linear equivalence `ManyBody.relabelEquiv`, and an operator on the site `s` goes to
the same operator on the site `τ s` (`ManyBody.conj_relabelEquiv_siteAction`). For a bounded
operator the two descriptions agree (`ManyBody.relabelL2_extendL2`).

The statements mention no gauge theory and belong in QICLean, next to
`LGTLean.Net.ConfigurationSpace`.
-/

open LGT
open scoped lp

noncomputable section

namespace ManyBody

variable {𝔼 κ M : Type*}

/-- **The unitary operator of a permutation of the sites**, `(U ψ)(k) = ψ(k ∘ τ)`. -/
def relabelL2 (τ : Equiv.Perm 𝔼) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (embedL2 (configRelabel κ τ)).toContinuousLinearMap

@[simp]
theorem relabelL2_apply (τ : Equiv.Perm 𝔼) (ψ : ConfigL2 𝔼 κ) (k : 𝔼 → κ) :
    relabelL2 τ ψ k = ψ (k ∘ τ) := by
  have h : configRelabel κ τ (k ∘ τ) = k := funext fun s ↦ congrArg k (τ.apply_symm_apply s)
  conv_lhs => rw [← h]
  exact embedL2_apply_map _ _ _

@[simp]
theorem norm_relabelL2 (τ : Equiv.Perm 𝔼) (ψ : ConfigL2 𝔼 κ) : ‖relabelL2 τ ψ‖ = ‖ψ‖ :=
  (embedL2 (configRelabel κ τ)).norm_map ψ

/-- A permutation of the sites on a basis vector. -/
theorem relabelL2_ketL2 (τ : Equiv.Perm 𝔼) (y : 𝔼 → κ) :
    relabelL2 τ (ketL2 y : ConfigL2 𝔼 κ) = ketL2 (y ∘ τ.symm) := embedL2_ketL2 _ _

theorem inner_relabelL2 (τ : Equiv.Perm 𝔼) (ψ φ : ConfigL2 𝔼 κ) :
    inner ℂ (relabelL2 τ ψ) (relabelL2 τ φ) = inner ℂ ψ φ :=
  (embedL2 (configRelabel κ τ)).inner_map_map ψ φ

/-- The permutation `k ↦ k ∘ τ` of the configurations. -/
def configPermutation (κ : Type*) (τ : Equiv.Perm 𝔼) : Equiv.Perm (𝔼 → κ) where
  toFun k := k ∘ τ
  invFun k := k ∘ τ.symm
  left_inv k := funext fun s ↦ congrArg k (τ.apply_symm_apply s)
  right_inv k := funext fun s ↦ congrArg k (τ.symm_apply_apply s)

theorem finite_support_relabelL2 (τ : Equiv.Perm 𝔼) {ψ : ConfigL2 𝔼 κ}
    (hψ : (Function.support ψ).Finite) : (Function.support (relabelL2 τ ψ)).Finite := by
  refine (hψ.preimage (f := configPermutation κ τ) (Equiv.injective _).injOn).subset fun k hk ↦ ?_
  rw [Function.mem_support, relabelL2_apply] at hk
  exact hk

/-- A sum of `F(k) |ψ(k)|²` after a permutation of the sites. -/
theorem tsum_mul_norm_sq_relabelL2 (τ : Equiv.Perm 𝔼) (F : (𝔼 → κ) → ℝ) (ψ : ConfigL2 𝔼 κ) :
    ∑' k, F (k ∘ τ) * ‖relabelL2 τ ψ k‖ ^ 2 = ∑' k, F k * ‖ψ k‖ ^ 2 := by
  simp only [relabelL2_apply]
  exact (configPermutation κ τ).tsum_eq fun k ↦ F k * ‖ψ k‖ ^ 2

variable (κ) in
/-- The permutation of the sites on the finitely supported functions. -/
def relabelEquiv (τ : Equiv.Perm 𝔼) : ((𝔼 → κ) →₀ ℂ) ≃ₗ[ℂ] ((𝔼 → κ) →₀ ℂ) :=
  Finsupp.domLCongr (configPermutation κ τ).symm

theorem relabelEquiv_basis (τ : Equiv.Perm 𝔼) (k : 𝔼 → κ) :
    relabelEquiv κ τ (configBasisL2 𝔼 κ k) = configBasisL2 𝔼 κ (k ∘ τ.symm) := by
  rw [configBasisL2_apply, configBasisL2_apply, relabelEquiv, Finsupp.domLCongr_single]
  rfl

theorem relabelL2_toL2 (τ : Equiv.Perm 𝔼) (x : (𝔼 → κ) →₀ ℂ) :
    relabelL2 τ (toL2 (configBasisL2 𝔼 κ) x) = toL2 (configBasisL2 𝔼 κ) (relabelEquiv κ τ x) := by
  have h : (relabelL2 τ).toLinearMap ∘ₗ toL2 (configBasisL2 𝔼 κ) =
      toL2 (configBasisL2 𝔼 κ) ∘ₗ (relabelEquiv κ τ).toLinearMap :=
    (configBasisL2 𝔼 κ).ext fun k ↦ by
      change relabelL2 τ (toL2 _ _) = toL2 _ (relabelEquiv κ τ _)
      rw [relabelEquiv_basis, toL2_configBasisL2, toL2_configBasisL2]
      exact embedL2_ketL2 _ _
  exact LinearMap.congr_fun h x

/-- **A permutation of the sites and a bounded operator.** -/
theorem relabelL2_extendL2 (τ : Equiv.Perm 𝔼) {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C C' : ℝ}
    (hA : IsL2Bounded (configBasisL2 𝔼 κ) A C)
    (hA' : IsL2Bounded (configBasisL2 𝔼 κ) ((relabelEquiv κ τ).conjAlgEquiv ℂ A) C')
    (ψ : ConfigL2 𝔼 κ) :
    relabelL2 τ (extendL2 (configBasisL2 𝔼 κ) A ψ) =
      extendL2 (configBasisL2 𝔼 κ) ((relabelEquiv κ τ).conjAlgEquiv ℂ A) (relabelL2 τ ψ) := by
  refine (denseRange_toL2 (configBasisL2 𝔼 κ)).induction_on
    (p := fun ψ ↦ relabelL2 τ (extendL2 (configBasisL2 𝔼 κ) A ψ) =
      extendL2 (configBasisL2 𝔼 κ) ((relabelEquiv κ τ).conjAlgEquiv ℂ A) (relabelL2 τ ψ)) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [extendL2_toL2 hA, relabelL2_toL2, relabelL2_toL2, extendL2_toL2 hA',
    LinearEquiv.conjAlgEquiv_apply]
  change _ = toL2 _ (relabelEquiv κ τ (A ((relabelEquiv κ τ).symm (relabelEquiv κ τ x))))
  rw [LinearEquiv.symm_apply_apply]

variable [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- **An operator on the site `s` goes to the same operator on the site `τ s`.** -/
theorem conj_relabelEquiv_siteAction (τ : Equiv.Perm 𝔼) (s : 𝔼) (A : Module.End ℂ M) :
    (relabelEquiv κ τ).conjAlgEquiv ℂ (siteAction b s A) = siteAction b (τ s) A := by
  have h1 (y : 𝔼 → κ) (v : M) :
      relabelEquiv κ τ (placeSite b s y v) = placeSite b (τ s) (y ∘ τ.symm) v := by
    have h : (relabelEquiv κ τ).toLinearMap ∘ₗ placeSite b s y =
        placeSite b (τ s) (y ∘ τ.symm) := b.ext fun a ↦ by
      change relabelEquiv κ τ (placeSite b s y (b a)) = _
      rw [placeSite_basis, placeSite_basis, relabelEquiv_basis, Function.update_comp_equiv,
        Equiv.symm_symm]
    exact LinearMap.congr_fun h v
  refine (configBasisL2 𝔼 κ).ext fun y ↦ ?_
  have h2 : (relabelEquiv κ τ).symm (configBasisL2 𝔼 κ y) = configBasisL2 𝔼 κ (y ∘ τ) := by
    rw [LinearEquiv.symm_apply_eq, relabelEquiv_basis]
    exact congrArg _ (funext fun s ↦ congrArg y (τ.apply_symm_apply s).symm)
  rw [LinearEquiv.conjAlgEquiv_apply]
  change relabelEquiv κ τ (siteAction b s A ((relabelEquiv κ τ).symm (configBasisL2 𝔼 κ y))) = _
  rw [h2, siteAction_basis, siteAction_basis, h1]
  congr 1
  exact congrArg (placeSite b (τ s)) (funext fun s ↦ congrArg y (τ.apply_symm_apply s))

end ManyBody

end
