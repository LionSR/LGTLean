/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Decoder

/-!
# Local decoding implies a nonscalar local operator

Let `w i`, for `i` in a finite type `ι`, be orthonormal vectors in `ℂⁿ` spanning `W`. A coherent
decoder with error `ε` (`Decodes w D z ε`) is a family of matrices `D i` with `∑ i, (D i)* D i = 1`
and a unit vector `z` such that, for all coefficients `c`,
`∑ i, ‖D i (∑ j, c j • w j) - c i • z‖ ^ 2 ≤ ε ^ 2 ∑ j, |c j| ^ 2`. `HasDecoder X ι W K ε` says that
there is such a decoder for some orthonormal basis `w` of `W`, with all `D i` supported in the
region `K`.

For a decoder the contraction `(D i)* D j` has a matrix element of modulus at least `1 - 2 ε ^ 2`
between `w i` and `w j`. `ScalarCompression W O ε` means that there is a number `z` with
`|⟨x, O y⟩ - z ⟨x, y⟩| ≤ ε ‖x‖ ‖y‖` for all `x, y ∈ W`. Hence, if `|ι| ≥ 2` and every contraction
supported in `K` satisfies `ScalarCompression W O δ`, then every decoder on `K` has
`1 - 2 ε ^ 2 ≤ δ`.

## Main results

* `ManyBody.SpectralFlow.Decodes.off_diagonal`: the large matrix element.
* `ManyBody.SpectralFlow.HasDecoder.lower_bound`: the lower bound on the error.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  {D : ι → Matrix n n ℂ} {w : ι → EuclideanSpace ℂ n} {z : EuclideanSpace ℂ n} {ε δ : ℝ}

/-- The matrices `D i` of a decoder have norm at most one. -/
theorem Decodes.norm_le (h : Decodes w D z ε) (i : ι) : ‖D i‖ ≤ 1 := by
  let L := toEuclideanCLM (n := n) (𝕜 := ℂ)
  refine (L (D i)).opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul]
  have h1 := (single_le_sum (f := fun j ↦ ‖toEuclideanLin (D j) x‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans_eq (sum_norm_sq_of_isTP h.complete x)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

private theorem Decodes.component (h : Decodes w D z ε) (i : ι) :
    ‖toEuclideanLin (D i) (w i) - z‖ ^ 2 ≤ ε ^ 2 ∧
    2 - ε ^ 2 ≤ 2 * (⟪toEuclideanLin (D i) (w i), z⟫_ℂ).re := by
  classical
  let u (j) := toEuclideanLin (D j) (w i)
  have he : ∑ j, ‖u j - (if j = i then z else 0)‖ ^ 2 ≤ ε ^ 2 := by
    simpa [ite_smul, u, apply_ite norm, ite_pow] using
      h.error (fun j ↦ if j = i then (1 : ℂ) else 0)
  have hn : ∑ j, ‖u j‖ ^ 2 = 1 := by
    rw [sum_norm_sq_of_isTP h.complete, h.orthonormal.1, one_pow]
  rw [← sum_erase_add _ _ (mem_univ i), ite_eq_left rfl] at he
  rw [← sum_erase_add _ _ (mem_univ i)] at hn
  have h1 : ∑ j ∈ univ.erase i, ‖u j - (if j = i then z else 0)‖ ^ 2 =
      ∑ j ∈ univ.erase i, ‖u j‖ ^ 2 :=
    sum_congr rfl fun j hj ↦ by rw [ite_eq_right (mem_erase.1 hj).1, sub_zero]
  rw [h1] at he
  refine ⟨(le_add_of_nonneg_left (by positivity)).trans he, ?_⟩
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, h.unit] at he
  change 2 - ε ^ 2 ≤ 2 * (⟪u i, z⟫_ℂ).re
  linarith

/-- For a decoder of the orthonormal family `w` with error `ε`, the operator `(D i)* D j` satisfies
`1 - 2 ε ^ 2 ≤ |⟨w i, (D i)* D j (w j)⟩|` for all `i`, `j`. -/
theorem Decodes.off_diagonal (h : Decodes w D z ε) (i j : ι) :
    1 - 2 * ε ^ 2 ≤ ‖⟪w i, toEuclideanLin (star (D i) * D j) (w j)⟫_ℂ‖ := by
  let a := toEuclideanLin (D i) (w i)
  let b := toEuclideanLin (D j) (w j)
  have ha : ‖a - z‖ ^ 2 ≤ ε ^ 2 ∧ 2 - ε ^ 2 ≤ 2 * (⟪a, z⟫_ℂ).re := h.component i
  have hb : ‖b - z‖ ^ 2 ≤ ε ^ 2 ∧ 2 - ε ^ 2 ≤ 2 * (⟪b, z⟫_ℂ).re := h.component j
  have h1 : -ε ^ 2 ≤ (⟪a - z, b - z⟫_ℂ).re := by
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (a - z) (b - z)
    have h3 := Complex.abs_re_le_norm (⟪a - z, b - z⟫_ℂ)
    nlinarith [(abs_le.1 (h3.trans h2)).1, ha.1, hb.1, sq_nonneg (‖a - z‖ - ‖b - z‖)]
  have hzz : ⟪z, z⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, h.unit]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hzz, ← inner_conj_symm z b,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.conj_re, Complex.one_re] at h1
  rw [toEuclideanLin_mul_apply, star_eq_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]
  exact le_trans (by linarith [ha.2, hb.2] : 1 - 2 * ε ^ 2 ≤ (⟪a, b⟫_ℂ).re)
    (Complex.re_le_norm _)

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))} {K : Finset V}

/-- **Regions whose operators are nearly scalar on `W` cannot decode.** Let `W` have a decoder on
`K` with error `ε` and a label type `ι` with at least two elements. If every operator `O` supported
in `K` with `‖O‖ ≤ 1` satisfies `ScalarCompression W O δ`, then `1 - 2 ε ^ 2 ≤ δ`. -/
theorem HasDecoder.lower_bound [Nontrivial ι] (h : HasDecoder X ι W K ε)
    (hs : ∀ O ∈ supportedOperators X K, ‖O‖ ≤ 1 → ScalarCompression W O δ) :
    1 - 2 * ε ^ 2 ≤ δ := by
  obtain ⟨w, D, z, rfl, hd, h⟩ := h
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hn : ‖star (D i) * D j‖ ≤ 1 := by
    refine (norm_mul_le ..).trans ?_
    rw [norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h.norm_le j)).trans (h.norm_le i)
  obtain ⟨t, ht⟩ := hs _ (mul_mem (star_mem (hd i)) (hd j)) hn
  have h1 := ht (w i) (Submodule.subset_span ⟨i, rfl⟩) (w j) (Submodule.subset_span ⟨j, rfl⟩)
  rw [h.orthonormal.2 hij, mul_zero, sub_zero, h.orthonormal.1, h.orthonormal.1, mul_one,
    mul_one] at h1
  exact (h.off_diagonal i j).trans h1

end ManyBody.SpectralFlow

end
