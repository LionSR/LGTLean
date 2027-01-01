/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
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
-/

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

end ManyBody

end
