/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Adjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The projection onto the vectors fixed by a set of operators

Let `𝒰` be a set of bounded operators on a Hilbert space that contains the adjoints of its elements,
for example the unitary operators of a group. The vectors `x` with `u x = x` for all `u ∈ 𝒰` form a
closed subspace. The orthogonal projection `P` onto it commutes with every bounded operator `X` that
commutes with `𝒰` (`ManyBody.commute_fixedProjection`): `X` and `X*` map the subspace into itself.

No topology on `𝒰` and no mean over a group is used. If `𝒰` is the image of a compact group under a
strongly continuous unitary representation, `P` is the mean over the group, but the statements here
hold for every group.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions and results

* `ManyBody.fixedSpace`, `ManyBody.fixedProjection`.
* `ManyBody.isStarProjection_fixedProjection`, `ManyBody.fixedProjection_apply_eq_self_iff`.
* `ManyBody.commute_fixedProjection`, `ManyBody.commute_fixedProjection_fixedProjection`.
* `ManyBody.isometrySubmonoid` — the operators on a space with an orthonormal basis that preserve
  the inner product, and `ManyBody.IsAdjoint.star_extendL2`, their extension to `ℓ²`.
-/

open LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The vectors fixed by all operators in `𝒰`. -/
def fixedSpace (𝒰 : Set (E →L[ℂ] E)) : Submodule ℂ E where
  carrier := {x | ∀ u ∈ 𝒰, u x = x}
  add_mem' hx hy u hu := by rw [map_add, hx u hu, hy u hu]
  zero_mem' u _ := map_zero u
  smul_mem' c x hx u hu := by rw [map_smul, hx u hu]

theorem mem_fixedSpace {𝒰 : Set (E →L[ℂ] E)} {x : E} :
    x ∈ fixedSpace 𝒰 ↔ ∀ u ∈ 𝒰, u x = x := Iff.rfl

theorem isClosed_fixedSpace (𝒰 : Set (E →L[ℂ] E)) : IsClosed (fixedSpace 𝒰 : Set E) := by
  have h : (fixedSpace 𝒰 : Set E) = ⋂ u ∈ 𝒰, {x | u x = x} := by
    ext x
    simp [mem_fixedSpace]
  rw [h]
  exact isClosed_biInter fun u _ ↦ isClosed_eq u.continuous continuous_id

variable [CompleteSpace E]

instance (𝒰 : Set (E →L[ℂ] E)) : CompleteSpace (fixedSpace 𝒰) :=
  (isClosed_fixedSpace 𝒰).completeSpace_coe

/-- **The orthogonal projection onto the vectors fixed by all operators in `𝒰`.** -/
def fixedProjection (𝒰 : Set (E →L[ℂ] E)) : E →L[ℂ] E := (fixedSpace 𝒰).starProjection

variable {𝒰 𝒱 : Set (E →L[ℂ] E)}

theorem isStarProjection_fixedProjection (𝒰 : Set (E →L[ℂ] E)) :
    IsStarProjection (fixedProjection 𝒰) := isStarProjection_starProjection

/-- `P x = x` if and only if `x` is fixed by all operators in `𝒰`. -/
theorem fixedProjection_apply_eq_self_iff {x : E} :
    fixedProjection 𝒰 x = x ↔ ∀ u ∈ 𝒰, u x = x :=
  Submodule.starProjection_eq_self_iff

/-- **The projection commutes with the commutant of `𝒰`**, if `𝒰` contains the adjoints of its
elements. -/
theorem commute_fixedProjection (h𝒰 : ∀ u ∈ 𝒰, star u ∈ 𝒰) {X : E →L[ℂ] E}
    (hX : ∀ u ∈ 𝒰, Commute X u) : Commute X (fixedProjection 𝒰) := by
  set P := fixedProjection 𝒰 with hP
  have hs : star P = P := (isStarProjection_fixedProjection 𝒰).isSelfAdjoint
  have key : ∀ Y : E →L[ℂ] E, (∀ u ∈ 𝒰, Commute Y u) → P * (Y * P) = Y * P := fun Y hY ↦
    ContinuousLinearMap.ext fun x ↦ fixedProjection_apply_eq_self_iff.2 fun u hu ↦ by
      have h1 : u (P x) = P x := mem_fixedSpace.1 (Submodule.starProjection_apply_mem _ x) u hu
      change u (Y (P x)) = Y (P x)
      conv_rhs => rw [← h1]
      exact (DFunLike.congr_fun (hY u hu).eq (P x)).symm
  have h1 := key X hX
  have h2 := congrArg star (key (star X) fun u hu ↦ by
    simpa using (hX _ (h𝒰 u hu)).star_star)
  simp only [star_mul, star_star, hs] at h2
  change X * P = P * X
  rw [← h1, ← mul_assoc, h2]

/-- The projections of two commuting sets of operators commute. -/
theorem commute_fixedProjection_fixedProjection (h𝒰 : ∀ u ∈ 𝒰, star u ∈ 𝒰)
    (h𝒱 : ∀ v ∈ 𝒱, star v ∈ 𝒱) (h : ∀ u ∈ 𝒰, ∀ v ∈ 𝒱, Commute u v) :
    Commute (fixedProjection 𝒰) (fixedProjection 𝒱) :=
  commute_fixedProjection h𝒱 fun v hv ↦
    (commute_fixedProjection h𝒰 fun u hu ↦ (h u hu v hv).symm).symm

/-! ### Unitary operators on the space with a basis -/

section Isometry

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

/-- The extensions of commuting bounded operators commute. -/
theorem commute_extendL2 (h : Commute A B) {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hA : IsL2Bounded b A C) (hB : IsL2Bounded b B C') :
    Commute (extendL2 b A) (extendL2 b B) := by
  change _ * _ = _ * _
  rw [← extendL2_mul hC hA hB, ← extendL2_mul hC' hB hA, h.eq]

end Isometry

end ManyBody

end
