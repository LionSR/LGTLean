/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteProducts
import LGTLean.Reduction.GroundStateBox

/-!
# The matrices of local operators on a finite box

For finite sets `s e` of states of the sites `e`, the matrix of an operator of `ℓ²(E → κ)` on the
configurations with states in `s e` is supported on the sites of the operator
(`ManyBody.compressMatrix_boxConfig_mem`), and the matrix of `H = d + T` is the sum of the diagonal
part and of the matrix of `T` (`LGT.FluxTail.boxMatrix_eq_add_compressMatrix`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Matrix LGT.FluxTail
open scoped lp

noncomputable section

namespace ManyBody

variable {E κ : Type*} [Fintype E] [DecidableEq E] [DecidableEq κ]

/-- **The matrix of an operator on the sites in `S`, on a box**, is supported on `S`. -/
theorem compressMatrix_boxConfig_mem {S : Finset E} {O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hO : O ∈ (configNet E κ).region S) (s : E → Finset κ) :
    compressMatrix (boxConfig s) O ∈ supportedOperators (fun e ↦ s e) S := by
  rw [mem_configNet_region_iff] at hO
  rw [mem_supportedOperators_iff]
  exact ⟨fun x y ⟨e, he, hne⟩ ↦ hO.1 _ _ ⟨e, he, fun h ↦ hne (Subtype.ext h)⟩,
    fun x y x' y' h1 h2 h3 h4 ↦ hO.2 _ _ _ _ (fun e he ↦ congrArg Subtype.val (h1 e he))
      (fun e he ↦ congrArg Subtype.val (h2 e he)) (fun e he ↦ congrArg Subtype.val (h3 e he))
      fun e he ↦ congrArg Subtype.val (h4 e he)⟩

end ManyBody

namespace LGT

namespace FluxTail

/-- The matrix on a box is that of the diagonal part and the compression of the operator. -/
theorem boxMatrix_eq_add_compressMatrix {X I : Type*} [Fintype I] [DecidableEq I] (e : I ↪ X)
    (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    boxMatrix e d T = diagonal (fun i ↦ (d (e i) : ℂ)) + compressMatrix e T := by
  classical
  rw [boxMatrix]
  congr 1
  ext i j
  rw [of_apply, compressMatrix_apply]
  have h : boxIncl e (EuclideanSpace.single j 1) = ketL2 (e j) := lp.ext (funext fun x ↦ by
    rw [ketL2_apply]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hx
      rw [boxIncl_apply_self]
      simp [e.injective.eq_iff]
    · rw [boxIncl_apply_of_notMem _ _ hx, ite_eq_right fun h ↦ hx ⟨j, h.symm⟩])
  rw [h]

end FluxTail

end LGT

end
