/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PlacedStates
import QICLean.ManyBody.Sites.Support

/-!
# Local operators of an infinite system as matrices of a finite one

Let `w` place a finite set of sites into `𝔼`, as in `LGTLean/Net/PlacedStates.lean`. An operator on
sites in the image is a matrix on the configurations of the finite system (`LGT.placedMatrix`).

* `LGT.apply_placed`: the operator acts on the states of the finite system as this matrix.
* `LGT.placedMatrix_mem`: it is a matrix on the sites that correspond to those of the operator.
* `LGT.norm_placedMatrix_le`: its norm is at most that of the operator.
-/

open Finset Matrix ManyBody
open scoped InnerProductSpace lp Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {𝔼 E G : Type*} [Group G] [Fintype G] [Fintype E] [DecidableEq E] [DecidableEq G]
  [DecidableEq 𝔼] (w : E ↪ 𝔼)

/-- **The matrix of an operator** on the configurations of the finite system. -/
def placedMatrix (X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) : Matrix (E → G) (E → G) ℂ :=
  .of fun g g' ↦ X (ketL2 (placeValues w g')) (placeValues w g)

variable {w} {S : Finset 𝔼} {X Y : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G}

omit [DecidableEq G] [DecidableEq 𝔼] in
theorem placedMatrix_mulVec (X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) (f : (E → G) → ℂ) (g : E → G) :
    (placedMatrix w X *ᵥ f) g = X (placed w f) (placeValues w g) := by
  rw [placed, finiteL2, map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine sum_congr rfl fun g' _ ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- **The operator on the states of the finite system.** -/
theorem apply_placed (hS : S ⊆ univ.map w) (hX : X ∈ (configNet 𝔼 G).region S)
    (f : (E → G) → ℂ) : X (placed w f) = placed w (placedMatrix w X *ᵥ f) := by
  obtain ⟨f', hf'⟩ := apply_placed_mem hS hX f
  have h1 : X (placed w f) = placed w f' := hf'.symm
  rw [h1]
  congr 1
  funext g
  rw [placedMatrix_mulVec, h1, placed_apply]

theorem placedMatrix_mem (hX : X ∈ (configNet 𝔼 G).region S) :
    placedMatrix w X ∈ supportedOperators (fun _ : E ↦ G) {e | w e ∈ S} := by
  rw [mem_configNet_region_iff] at hX
  have hpl : ∀ (g g' : E → G) (y : 𝔼), (∀ e, w e = y → g e = g' e) →
      placeValues w g y = placeValues w g' y := fun g g' y h ↦ by
    by_cases hy : ∃ e, w e = y
    · obtain ⟨e, rfl⟩ := hy
      rw [placeValues_apply, placeValues_apply, h e rfl]
    · push Not at hy
      rw [placeValues_of_notMem _ _ hy, placeValues_of_notMem _ _ hy]
  refine ⟨fun g g' ⟨e, he, hne⟩ ↦ ?_, fun g g' h h' h1 h2 h3 h4 ↦ ?_⟩
  · refine hX.1 _ _ ⟨w e, fun h ↦ he (mem_filter.2 ⟨mem_univ _, h⟩), ?_⟩
    rwa [placeValues_apply, placeValues_apply]
  · refine hX.2 _ _ _ _ (fun y hy ↦ hpl _ _ y fun e he ↦ h1 e ?_)
      (fun y hy ↦ hpl _ _ y fun e he ↦ h2 e ?_) (fun y hy ↦ hpl _ _ y fun e he ↦ h3 e ?_)
      fun y hy ↦ hpl _ _ y fun e he ↦ h4 e ?_
    · exact mem_filter.2 ⟨mem_univ _, he ▸ hy⟩
    · exact mem_filter.2 ⟨mem_univ _, he ▸ hy⟩
    · exact fun h ↦ hy (he ▸ (mem_filter.1 h).2)
    · exact fun h ↦ hy (he ▸ (mem_filter.1 h).2)

/-- **The norm of the matrix.** -/
theorem norm_placedMatrix_le (hS : S ⊆ univ.map w) (hX : X ∈ (configNet 𝔼 G).region S) :
    ‖placedMatrix w X‖ ≤ ‖X‖ := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  have h1 := X.le_opNorm (placed w fun g ↦ f g)
  rw [apply_placed hS hX, norm_placed] at h1
  rwa [← norm_placed (w := w)]

/-- **The mean of a product of local operators.** -/
theorem inner_placed_mul (hS : S ⊆ univ.map w) (hX : X ∈ (configNet 𝔼 G).region S)
    (hY : Y ∈ (configNet 𝔼 G).region S) (f : EuclideanSpace ℂ (E → G)) :
    ⟪placed w fun g ↦ f g, (Y * X) (placed w fun g ↦ f g)⟫_ℂ =
      ⟪f, toEuclideanCLM (𝕜 := ℂ) (placedMatrix w Y * placedMatrix w X) f⟫_ℂ := by
  rw [mul_apply_eq_comp, apply_placed hS hX, apply_placed hS hY, mulVec_mulVec]
  exact inner_placed f (toEuclideanCLM (𝕜 := ℂ) (placedMatrix w Y * placedMatrix w X) f)

/-- **The mean of a local operator.** -/
theorem inner_placed_apply (hS : S ⊆ univ.map w) (hX : X ∈ (configNet 𝔼 G).region S)
    (f : EuclideanSpace ℂ (E → G)) : ⟪placed w fun g ↦ f g, X (placed w fun g ↦ f g)⟫_ℂ =
      ⟪f, toEuclideanCLM (𝕜 := ℂ) (placedMatrix w X) f⟫_ℂ := by
  rw [apply_placed hS hX]
  exact inner_placed f (toEuclideanCLM (𝕜 := ℂ) (placedMatrix w X) f)

end LGT

end
