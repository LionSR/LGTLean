/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteAction

/-!
# A permutation of the states of every site as a unitary operator

Let `π_s` be a permutation of the states of the site `s`, one for every site. On `ℓ²` they give the
unitary operator `(U ψ)(k) = ψ(s ↦ π_s⁻¹ (k_s))` (`ManyBody.relabelStatesL2`), and on the finitely
supported functions the linear equivalence `ManyBody.relabelStatesEquiv`. An operator `A` on the
site `s` goes to `P A P⁻¹` on the same site, with `P b_l = b_{π_s l}`
(`ManyBody.conj_relabelStatesEquiv_siteAction`). For a bounded operator the two descriptions agree
(`ManyBody.relabelStatesL2_extendL2`). A permutation of the sites is in
`LGTLean/Net/SiteRelabelling.lean`.

The statements mention no gauge theory and belong in QICLean, next to
`LGTLean.Net.ConfigurationSpace`.
-/

open LGT
open scoped lp

noncomputable section

namespace ManyBody

variable {𝔼 κ M : Type*} (π : 𝔼 → Equiv.Perm κ)

/-- **The unitary operator of permutations of the states of the sites**,
`(U ψ)(k) = ψ(s ↦ π_s⁻¹ (k_s))`. -/
def relabelStatesL2 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (embedL2 (configPerm π)).toContinuousLinearMap

theorem relabelStatesL2_apply (ψ : ConfigL2 𝔼 κ) (k : 𝔼 → κ) :
    relabelStatesL2 π ψ k = ψ ((Equiv.piCongrRight π).symm k) := by
  have h : configPerm π ((Equiv.piCongrRight π).symm k) = k :=
    (Equiv.piCongrRight π).apply_symm_apply k
  conv_lhs => rw [← h]
  exact embedL2_apply_map _ _ _

theorem relabelStatesL2_apply_perm (ψ : ConfigL2 𝔼 κ) (k : 𝔼 → κ) :
    relabelStatesL2 π ψ (Equiv.piCongrRight π k) = ψ k := by
  rw [relabelStatesL2_apply, Equiv.symm_apply_apply]

@[simp]
theorem norm_relabelStatesL2 (ψ : ConfigL2 𝔼 κ) : ‖relabelStatesL2 π ψ‖ = ‖ψ‖ :=
  (embedL2 (configPerm π)).norm_map ψ

theorem inner_relabelStatesL2 (ψ φ : ConfigL2 𝔼 κ) :
    inner ℂ (relabelStatesL2 π ψ) (relabelStatesL2 π φ) = inner ℂ ψ φ :=
  (embedL2 (configPerm π)).inner_map_map ψ φ

/-- The operator of the inverse permutations is the inverse. -/
theorem relabelStatesL2_symm_apply (ψ : ConfigL2 𝔼 κ) :
    relabelStatesL2 π (relabelStatesL2 (fun s ↦ (π s).symm) ψ) = ψ := by
  ext k
  rw [relabelStatesL2_apply, relabelStatesL2_apply]
  exact congrArg ψ (funext fun s ↦ (π s).apply_symm_apply (k s))

theorem finite_support_relabelStatesL2 {ψ : ConfigL2 𝔼 κ} (hψ : (Function.support ψ).Finite) :
    (Function.support (relabelStatesL2 π ψ)).Finite := by
  refine (hψ.preimage (f := (Equiv.piCongrRight π).symm) (Equiv.injective _).injOn).subset
    fun k hk ↦ ?_
  rw [Function.mem_support, relabelStatesL2_apply] at hk
  exact hk

/-- A sum of `F(k) |ψ(k)|²` after a permutation of the states. -/
theorem tsum_mul_norm_sq_relabelStatesL2 (F : (𝔼 → κ) → ℝ) (ψ : ConfigL2 𝔼 κ) :
    ∑' k, F k * ‖relabelStatesL2 π ψ k‖ ^ 2 =
      ∑' k, F (Equiv.piCongrRight π k) * ‖ψ k‖ ^ 2 := by
  rw [← (Equiv.piCongrRight π).tsum_eq fun k ↦ F k * ‖relabelStatesL2 π ψ k‖ ^ 2]
  simp only [relabelStatesL2_apply_perm]

/-- The permutations of the states on the finitely supported functions. -/
def relabelStatesEquiv : ((𝔼 → κ) →₀ ℂ) ≃ₗ[ℂ] ((𝔼 → κ) →₀ ℂ) :=
  Finsupp.domLCongr (Equiv.piCongrRight π)

theorem relabelStatesEquiv_basis (k : 𝔼 → κ) :
    relabelStatesEquiv π (configBasisL2 𝔼 κ k) =
      configBasisL2 𝔼 κ (Equiv.piCongrRight π k) := by
  rw [configBasisL2_apply, configBasisL2_apply, relabelStatesEquiv, Finsupp.domLCongr_single]

theorem relabelStatesL2_toL2 (x : (𝔼 → κ) →₀ ℂ) :
    relabelStatesL2 π (toL2 (configBasisL2 𝔼 κ) x) =
      toL2 (configBasisL2 𝔼 κ) (relabelStatesEquiv π x) := by
  have h : (relabelStatesL2 π).toLinearMap ∘ₗ toL2 (configBasisL2 𝔼 κ) =
      toL2 (configBasisL2 𝔼 κ) ∘ₗ (relabelStatesEquiv π).toLinearMap :=
    (configBasisL2 𝔼 κ).ext fun k ↦ by
      change relabelStatesL2 π (toL2 _ _) = toL2 _ (relabelStatesEquiv π _)
      rw [relabelStatesEquiv_basis, toL2_configBasisL2, toL2_configBasisL2]
      exact embedL2_ketL2 _ _
  exact LinearMap.congr_fun h x

/-- **Permutations of the states and a bounded operator.** -/
theorem relabelStatesL2_extendL2 {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C C' : ℝ}
    (hA : IsL2Bounded (configBasisL2 𝔼 κ) A C)
    (hA' : IsL2Bounded (configBasisL2 𝔼 κ) ((relabelStatesEquiv π).conjAlgEquiv ℂ A) C')
    (ψ : ConfigL2 𝔼 κ) :
    relabelStatesL2 π (extendL2 (configBasisL2 𝔼 κ) A ψ) =
      extendL2 (configBasisL2 𝔼 κ) ((relabelStatesEquiv π).conjAlgEquiv ℂ A)
        (relabelStatesL2 π ψ) := by
  refine (denseRange_toL2 (configBasisL2 𝔼 κ)).induction_on
    (p := fun ψ ↦ relabelStatesL2 π (extendL2 (configBasisL2 𝔼 κ) A ψ) =
      extendL2 (configBasisL2 𝔼 κ) ((relabelStatesEquiv π).conjAlgEquiv ℂ A)
        (relabelStatesL2 π ψ)) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [extendL2_toL2 hA, relabelStatesL2_toL2, relabelStatesL2_toL2, extendL2_toL2 hA',
    LinearEquiv.conjAlgEquiv_apply]
  change _ = toL2 _ (relabelStatesEquiv π (A ((relabelStatesEquiv π).symm
    (relabelStatesEquiv π x))))
  rw [LinearEquiv.symm_apply_apply]

variable [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- **An operator on the site `s` goes to its conjugate on the same site.** -/
theorem conj_relabelStatesEquiv_siteAction (s : 𝔼) (A : Module.End ℂ M) :
    (relabelStatesEquiv π).conjAlgEquiv ℂ (siteAction b s A) =
      siteAction b s ((b.equiv b (π s)).conjAlgEquiv ℂ A) := by
  have h1 (y : 𝔼 → κ) (v : M) : relabelStatesEquiv π (placeSite b s y v) =
      placeSite b s (Equiv.piCongrRight π y) (b.equiv b (π s) v) := by
    have h : (relabelStatesEquiv π).toLinearMap ∘ₗ placeSite b s y =
        placeSite b s (Equiv.piCongrRight π y) ∘ₗ (b.equiv b (π s)).toLinearMap :=
      b.ext fun a ↦ by
        change relabelStatesEquiv π (placeSite b s y (b a)) =
          placeSite b s _ (b.equiv b (π s) (b a))
        rw [Module.Basis.equiv_apply, placeSite_basis, placeSite_basis, relabelStatesEquiv_basis]
        congr 1
        funext u
        by_cases hu : u = s
        · subst hu
          simp
        · simp [Function.update_of_ne hu]
    exact LinearMap.congr_fun h v
  refine (configBasisL2 𝔼 κ).ext fun y ↦ ?_
  obtain ⟨y, rfl⟩ := (Equiv.piCongrRight π).surjective y
  have h2 : (relabelStatesEquiv π).symm (configBasisL2 𝔼 κ (Equiv.piCongrRight π y)) =
      configBasisL2 𝔼 κ y := by
    rw [LinearEquiv.symm_apply_eq, relabelStatesEquiv_basis]
  have h3 : (b.equiv b (π s)).symm (b (Equiv.piCongrRight π y s)) = b (y s) := by
    rw [LinearEquiv.symm_apply_eq, Module.Basis.equiv_apply]
    rfl
  rw [LinearEquiv.conjAlgEquiv_apply, LinearEquiv.conjAlgEquiv_apply]
  change relabelStatesEquiv π (siteAction b s A ((relabelStatesEquiv π).symm _)) = _
  rw [h2, siteAction_basis, siteAction_basis, h1]
  change _ = placeSite b s _ (b.equiv b (π s) (A ((b.equiv b (π s)).symm _)))
  rw [h3]

end ManyBody

end
