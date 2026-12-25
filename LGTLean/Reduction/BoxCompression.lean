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

An operator that commutes with the cutoff to the box acts on the box through its matrix
(`LGT.apply_boxIncl_of_cut`), and its matrix commutes with those of the operators with which it
commutes (`LGT.commute_compressMatrix`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Matrix LGT.FluxTail
open scoped lp InnerProductSpace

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

/-! ### Operators that commute with a cutoff -/

section Compression

variable {X I : Type*} {e : I ↪ X}

theorem boxRestr_apply_boxIncl [Fintype I] (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (v : EuclideanSpace ℂ I) :
    WithLp.ofLp (boxRestr e (O (boxIncl e v))) = compressMatrix e O *ᵥ WithLp.ofLp v := by
  classical
  funext i
  have h1 := toEuclideanLin_boxMatrix (e := e) (d := fun _ ↦ 0) (T := O) v i
  rw [boxMatrix_eq_add_compressMatrix] at h1
  simp only [Complex.ofReal_zero, zero_mul, zero_add, diagonal_zero] at h1
  exact h1.symm

/-- An operator that commutes with the cutoff acts on the box through its matrix. -/
theorem apply_boxIncl_of_cut [Fintype I] {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hO : ∀ ψ, cut (Set.range e) (O ψ) = O (cut (Set.range e) ψ)) (v : EuclideanSpace ℂ I) :
    O (boxIncl e v) = boxIncl e (WithLp.toLp 2 (compressMatrix e O *ᵥ WithLp.ofLp v)) := by
  have h1 : cut (Set.range e) (boxIncl e v) = boxIncl e v := by
    rw [← boxIncl_boxRestr]
    congr 1
    ext i
    simp
  have h2 := hO (boxIncl e v)
  rw [h1, ← boxIncl_boxRestr] at h2
  rw [← h2, ← boxRestr_apply_boxIncl]

theorem conjTranspose_compressMatrix (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    (compressMatrix e O)ᴴ = compressMatrix e (ContinuousLinearMap.adjoint O) := by
  classical
  ext i j
  rw [conjTranspose_apply, compressMatrix_apply, compressMatrix_apply, ← inner_ketL2,
    ← inner_ketL2, ContinuousLinearMap.adjoint_inner_right, Complex.star_def, inner_conj_symm]

/-- The compressions of two commuting operators commute if one of them commutes with the cutoff. -/
theorem commute_compressMatrix [Fintype I] {O O' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hO : ∀ ψ, cut (Set.range e) (O ψ) = O (cut (Set.range e) ψ))
    (h : Commute O O') :
    Commute (compressMatrix e O) (compressMatrix e O') := by
  classical
  refine ext_of_mulVec_single fun i ↦ ?_
  set v : EuclideanSpace ℂ I := WithLp.toLp 2 (Pi.single i 1) with hv
  have h2 := congrArg (fun F : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ cut (Set.range e) (F (boxIncl e v))) h.eq
  simp only [mul_apply_eq_comp] at h2
  rw [hO, ← boxIncl_boxRestr, ← boxIncl_boxRestr, apply_boxIncl_of_cut hO,
    apply_boxIncl_of_cut hO] at h2
  have h3 := congrArg WithLp.ofLp ((boxIncl e).injective h2)
  rw [boxRestr_apply_boxIncl, boxRestr_apply_boxIncl, WithLp.ofLp_toLp, mulVec_mulVec,
    mulVec_mulVec] at h3
  exact h3

/-- **The distance from a state is that from its part on the box and the weight outside.** -/
theorem norm_sub_boxIncl_sq [Fintype I] (Ω : ℓ²(X, ℂ)) (v : EuclideanSpace ℂ I) :
    ‖Ω - boxIncl e v‖ ^ 2 =
      ‖Ω - boxIncl e (boxRestr e Ω)‖ ^ 2 + ‖boxRestr e Ω - v‖ ^ 2 := by
  have h1 : Ω - boxIncl e v = (Ω - boxIncl e (boxRestr e Ω)) + boxIncl e (boxRestr e Ω - v) := by
    rw [map_sub]
    abel
  have h2 : boxRestr e (Ω - boxIncl e (boxRestr e Ω)) = 0 := by
    ext i
    change (Ω - boxIncl e (boxRestr e Ω)) (e i) = 0
    rw [lp.coeFn_sub, Pi.sub_apply, boxIncl_apply_self, boxRestr_apply, sub_self]
  have h3 : ⟪Ω - boxIncl e (boxRestr e Ω), boxIncl e (boxRestr e Ω - v)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_boxIncl, h2, inner_zero_right, map_zero]
  rw [h1, ← (boxIncl e).norm_map (boxRestr e Ω - v), sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h3

end Compression

end LGT

end
