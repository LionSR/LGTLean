/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GNSFlow

/-!
# The symmetries of a state in its Hilbert space

Let `ω` be a positive functional on a C*-algebra and `α` an automorphism with `ω(α(X)) = ω(X)`. Then
`X Ω ↦ α(X) Ω` extends to a unitary operator on the Hilbert space of `ω`
(`ManyBody.gnsSymmetry`).

* `ManyBody.gnsSymmetry_trans`: the group law.
* `ManyBody.gnsSymmetry_gnsStarAlgHom`: the unitary operator implements `α`.
* `ManyBody.IsStateFlow.gnsSymmetry_unitaryFlow`: if `α` commutes with the dynamics, then the
  unitary operator commutes with the unitary group of the dynamics.
-/

open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {ω : A →ₚ[ℂ] ℂ}

theorem norm_gnsVector_map {α : A ≃⋆ₐ[ℂ] A} (h : ∀ X, ω (α X) = ω X) (X : A) :
    ‖gnsVector ω (α X)‖ = ‖gnsVector ω X‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_gnsVector,
    inner_gnsVector, ← map_star, ← map_mul, h]

/-- **The unitary operator `X Ω ↦ α(X) Ω` of a symmetry of the state.** -/
def gnsSymmetry (α : A ≃⋆ₐ[ℂ] A) (h : ∀ X, ω (α X) = ω X) : ω.GNS ≃ₗᵢ[ℂ] ω.GNS :=
  α.toAlgEquiv.toLinearEquiv.extendOfIsometry (gnsVector ω) (gnsVector ω) (denseRange_gnsVector ω)
    (denseRange_gnsVector ω) (norm_gnsVector_map h)

variable {α α' α'' : A ≃⋆ₐ[ℂ] A} (h : ∀ X, ω (α X) = ω X) (h' : ∀ X, ω (α' X) = ω X)
  (h'' : ∀ X, ω (α'' X) = ω X)

theorem gnsSymmetry_gnsVector (X : A) :
    gnsSymmetry α h (gnsVector ω X) = gnsVector ω (α X) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ X

/-- The vacuum is invariant. -/
theorem gnsSymmetry_vacuum : gnsSymmetry α h (gnsVector ω 1) = gnsVector ω 1 := by
  rw [gnsSymmetry_gnsVector, map_one]

/-- **The group law.** -/
theorem gnsSymmetry_trans (hα : ∀ X, α'' X = α (α' X)) (x : ω.GNS) :
    gnsSymmetry α'' h'' x = gnsSymmetry α h (gnsSymmetry α' h' x) := by
  refine (denseRange_gnsVector ω).induction_on
    (p := fun x ↦ gnsSymmetry α'' h'' x = gnsSymmetry α h (gnsSymmetry α' h' x)) x
    (isClosed_eq (gnsSymmetry α'' h'').continuous
      ((gnsSymmetry α h).continuous.comp (gnsSymmetry α' h').continuous)) fun X ↦ ?_
  rw [gnsSymmetry_gnsVector, gnsSymmetry_gnsVector, gnsSymmetry_gnsVector, hα]

theorem gnsSymmetry_eq_self (hα : ∀ X, α X = X) (x : ω.GNS) : gnsSymmetry α h x = x := by
  refine (denseRange_gnsVector ω).induction_on (p := fun x ↦ gnsSymmetry α h x = x) x
    (isClosed_eq (gnsSymmetry α h).continuous continuous_id) fun X ↦ ?_
  rw [gnsSymmetry_gnsVector, hα]

/-- **The unitary operator implements the automorphism**: `V π(X) = π(α(X)) V`. -/
theorem gnsSymmetry_gnsStarAlgHom (X : A) (x : ω.GNS) :
    gnsSymmetry α h (ω.gnsStarAlgHom X x) = ω.gnsStarAlgHom (α X) (gnsSymmetry α h x) := by
  refine (denseRange_gnsVector ω).induction_on (p := fun x ↦
    gnsSymmetry α h (ω.gnsStarAlgHom X x) = ω.gnsStarAlgHom (α X) (gnsSymmetry α h x)) x
    (isClosed_eq ((gnsSymmetry α h).continuous.comp (ContinuousLinearMap.continuous _))
      ((ContinuousLinearMap.continuous _).comp (gnsSymmetry α h).continuous)) fun Y ↦ ?_
  rw [gnsStarAlgHom_gnsVector, gnsSymmetry_gnsVector, gnsSymmetry_gnsVector,
    gnsStarAlgHom_gnsVector, map_mul]

/-- **A symmetry of the state and of the dynamics commutes with the unitary group.** -/
theorem IsStateFlow.gnsSymmetry_unitaryFlow {τ : ℝ → A →ₗ[ℂ] A} (hω : IsStateFlow ω τ)
    (hα : ∀ t X, α (τ t X) = τ t (α X)) (t : ℝ) (x : ω.GNS) :
    gnsSymmetry α h (hω.unitaryFlow t x) = hω.unitaryFlow t (gnsSymmetry α h x) := by
  refine (denseRange_gnsVector ω).induction_on (p := fun x ↦
    gnsSymmetry α h (hω.unitaryFlow t x) = hω.unitaryFlow t (gnsSymmetry α h x)) x
    (isClosed_eq ((gnsSymmetry α h).continuous.comp (hω.unitaryFlow t).continuous)
      ((hω.unitaryFlow t).continuous.comp (gnsSymmetry α h).continuous)) fun X ↦ ?_
  rw [hω.unitaryFlow_gnsVector, gnsSymmetry_gnsVector, gnsSymmetry_gnsVector,
    hω.unitaryFlow_gnsVector, hα]

end ManyBody

end
