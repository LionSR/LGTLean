/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Iteration
import LGTLean.Net.SchriefferWolff.SplittingSpectral

/-!
# A local splitting on the algebra of one region

The general Schrieffer–Wolff transformation of `LGTLean.Net.SchriefferWolff.Splitting` uses one
normed algebra and a bounded right inverse of a derivation (`ManyBody.BlockSplitting`), and its
condition of smallness is one on the norm of the whole perturbation. The local transformation of
`LGTLean.Net.LocalSchriefferWolff.Theorem` uses a family of such maps, one for each region of a net
(`ManyBody.LocalBlockSplitting`), and a condition on the norm per site. The maps of a region `Λ`
are a splitting of the algebra `𝔄(Λ)` for the derivation `[N_Λ, ·]`, so that the general theorems
apply to one region.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.LocalBlockSplitting.toBlockSplitting`.

## Main results

* `ManyBody.LocalBlockSplitting.hasBounds_toBlockSplitting`.
-/

namespace ManyBody.LocalBlockSplitting

variable {V : Type*} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M : ℝ} (C : LocalBlockSplitting 𝔄 N c M)
  {Λ : Finset V} (hN : N Λ ∈ 𝔄.region Λ)

/-- **The splitting of the algebra of the region `Λ`** by the maps `𝒟_Λ` and `𝒮_Λ`, for the
derivation `[N_Λ, ·]` with `N_Λ ∈ 𝔄(Λ)`. -/
noncomputable def toBlockSplitting :
    BlockSplitting (innerDerivation (⟨N Λ, hN⟩ : 𝔄.region Λ)) :=
  .ofLie (𝒟 := ((C.diag Λ).comp (𝔄.region Λ).toSubmodule.subtype).codRestrict
      (𝔄.region Λ).toSubmodule fun X ↦ C.diag_mem X.property)
    (𝒮 := ((C.prim Λ).comp (𝔄.region Λ).toSubmodule.subtype).codRestrict
      (𝔄.region Λ).toSubmodule fun X ↦ C.prim_mem X.property)
    (fun X ↦ C.norm_diag_le Λ X) (fun X ↦ C.norm_prim_le Λ X)
    fun X ↦ Subtype.ext (C.lie_prim (Finset.Subset.refl Λ) X.property)

@[simp] theorem coe_toBlockSplitting_diag (X : 𝔄.region Λ) :
    ((C.toBlockSplitting hN).diag X : A) = C.diag Λ X := rfl

@[simp] theorem coe_toBlockSplitting_prim (X : 𝔄.region Λ) :
    ((C.toBlockSplitting hN).prim X : A) = C.prim Λ X := rfl

/-- The constants of the splitting of one region: `‖X - 𝒟(X)‖ ≤ (1 + M) ‖X‖`, `‖𝒮(X)‖ ≤ c ‖X‖`. -/
theorem hasBounds_toBlockSplitting : (C.toBlockSplitting hN).HasBounds (1 + M) c where
  one_le := le_add_of_nonneg_right (zero_le_one.trans C.one_le)
  nonneg := C.nonneg
  norm_sub_diag_le X := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add_right (C.norm_diag_le Λ X) _
  norm_prim_le X := C.norm_prim_le Λ X

end ManyBody.LocalBlockSplitting
