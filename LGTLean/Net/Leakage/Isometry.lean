/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Adjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Isometries of a space with a basis and their extensions to `ℓ²`

Let `M` be a complex vector space with a basis `b`, orthonormal for `ManyBody.basisInner b`. The
operators on `M` that preserve this inner product form a submonoid
(`ManyBody.isometrySubmonoid`). It contains the operators whose adjoint is an inverse, and its
elements extend to operators of norm at most one on the completion `ℓ²`. The extension of an adjoint
is the adjoint of the extension (`ManyBody.IsAdjoint.star_extendL2`), and the extensions of
commuting bounded operators commute (`ManyBody.commute_extendL2`).

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {A B : Module.End ℂ M}

variable (b) in
/-- The operators that preserve the inner product in which the basis `b` is orthonormal. -/
def isometrySubmonoid : Submonoid (Module.End ℂ M) where
  carrier := {A | ∀ x y, basisInner b (A x) (A y) = basisInner b x y}
  mul_mem' hA hB x y := (hA _ _).trans (hB x y)
  one_mem' _ _ := rfl

/-- An operator whose adjoint is its inverse preserves the inner product. -/
theorem IsAdjoint.mem_isometrySubmonoid (h : IsAdjoint b A B) (hBA : B * A = 1) :
    A ∈ isometrySubmonoid b := fun x y ↦ by
  rw [h, ← mul_apply_eq_comp, hBA]
  rfl

/-- The adjoint of an operator that preserves the inner product is its inverse. -/
theorem isAdjoint_of_mem_isometrySubmonoid (h : A ∈ isometrySubmonoid b) (hAB : A * B = 1) :
    IsAdjoint b A B := fun x y ↦ by
  have h1 : A (B y) = y := by rw [← mul_apply_eq_comp, hAB]; rfl
  rw [← h x (B y), h1]

theorem isL2Bounded_of_mem_isometrySubmonoid (h : A ∈ isometrySubmonoid b) :
    IsL2Bounded b A 1 := fun x ↦ by
  have h1 : ‖toL2 b (A x)‖ ^ 2 = ‖toL2 b x‖ ^ 2 := by
    have h2 : ((‖toL2 b (A x)‖ ^ 2 : ℝ) : ℂ) = ((‖toL2 b x‖ ^ 2 : ℝ) : ℂ) := by
      rw [ofReal_norm_toL2_sq, ofReal_norm_toL2_sq, h x x]
    exact_mod_cast h2
  rw [one_mul]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1).le

/-- The extension of the adjoint is the adjoint of the extension. -/
theorem IsAdjoint.star_extendL2 (h : IsAdjoint b A B) {C C' : ℝ} (hA : IsL2Bounded b A C)
    (hB : IsL2Bounded b B C') : star (extendL2 b A) = extendL2 b B := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  refine (denseRange_toL2 b).induction_on₂ (p := fun x y ↦
    ⟪extendL2 b B x, y⟫_ℂ = ⟪x, extendL2 b A y⟫_ℂ) ?_ (fun u v ↦ ?_) x y
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [extendL2_toL2 hA, extendL2_toL2 hB, inner_toL2, inner_toL2, h.symm]

/-- Bounded operators are equal if they agree on the finite combinations of the basis. -/
theorem ext_toL2 {X Y : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (h : ∀ x, X (toL2 b x) = Y (toL2 b x)) :
    X = Y :=
  ContinuousLinearMap.ext fun x ↦ (denseRange_toL2 b).induction_on x
    (isClosed_eq X.continuous Y.continuous) h

/-- The extensions of commuting bounded operators commute. -/
theorem commute_extendL2 {C C' : ℝ} (hA : IsL2Bounded b A C) (hB : IsL2Bounded b B C')
    (h : Commute A B) : Commute (extendL2 b A) (extendL2 b B) :=
  ext_toL2 (b := b) fun x ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, extendL2_toL2 hB, extendL2_toL2 hA,
      extendL2_toL2 hA, extendL2_toL2 hB, ← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]

end ManyBody

end
