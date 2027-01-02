/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms
import LGTLean.Reduction.SpectralMatching

/-!
# Joint absolute and relative comparison of spectra

The relative estimate concerns differences from two reference
energies. It survives small level spacings. Both estimates use the
same ordering of the eigenvalues and hence the same matching,
even at crossings. This finite-dimensional principle belongs in QICLean.
-/

open Matrix Submodule ManyBody

noncomputable section

namespace LGT

open scoped InnerProductSpace

namespace Perturbation

theorem eigenvalues_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {S T : E →ₗ[ℂ] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℂ E = n) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ x, b * (⟪x, T x⟫_ℂ).re ≤ a * (⟪x, S x⟫_ℂ).re + c * ‖x‖ ^ 2) (i : Fin n) :
    b * hT.eigenvalues hn i ≤ a * hS.eigenvalues hn i + c := by
  rw [mul_comm b, ← le_div_iff₀ hb]
  refine hT.eigenvalue_le_of_trial_subspace hn
    (span ℂ (hS.eigenvectorBasis hn '' Set.Ici i)) _ ?_ i
    (Feshbach.finrank_span_eigenvectorBasis_Ici hS hn i).ge
  intro x hx
  have h1 : (⟪x, S x⟫_ℂ).re ≤ hS.eigenvalues hn i * ‖x‖ ^ 2 :=
    Feshbach.re_inner_apply_le_of_mem_span_Ici hS hn i hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith [h x, mul_le_mul_of_nonneg_left h1 ha]

variable {I : Type*} [Fintype I] [DecidableEq I] {S A : Matrix I I ℂ}

theorem matrix_eigenvalues_affine (hS : S.IsHermitian) (hA : A.IsHermitian)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ v, b * formRe A v ≤ a * formRe S v + c * normSqSum v) (i : I) :
    b * hA.eigenvalues i ≤ a * hS.eigenvalues i + c := by
  refine eigenvalues_affine (isSymmetric_toEuclideanLin_iff.mpr hS)
    (isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace ha hb (fun x ↦ ?_) _
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.norm_sq_eq, dotProduct_comm _ (star x.ofLp),
    dotProduct_comm _ (star x.ofLp)]
  exact h x.ofLp

/-- Relative comparison after subtracting the two spectral origins. -/
theorem relative_eigenvalues (hA : A.IsHermitian) (hS : S.IsHermitian)
    {m r η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (h : ∀ v, |(formRe A v - m * normSqSum v) - (formRe S v - r * normSqSum v)| ≤
      η * (formRe S v - r * normSqSum v)) (i : I) :
    |(hA.eigenvalues i - m) - (hS.eigenvalues i - r)| ≤ η * (hS.eigenvalues i - r) := by
  have hu := matrix_eigenvalues_affine hS hA
    (show 0 ≤ 1 + η by positivity) one_pos (c := m - (1 + η) * r)
      (fun v ↦ by linarith [(abs_le.mp (h v)).2]) i
  have hl := matrix_eigenvalues_affine hA hS zero_le_one
    (sub_pos.mpr hη') (c := (1 - η) * r - m)
      (fun v ↦ by linarith [(abs_le.mp (h v)).1]) i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Perturbation

variable {I : Type*} [Fintype I] {A M S : Matrix I I ℂ} {m r δ η : ℝ}

/-- **One comparison for all trial vectors**, combining absolute
entrywise control and relative control above a reference energy. -/
structure IsFormComparison (A S : Matrix I I ℂ) (m r δ η : ℝ) : Prop where
  close : ∃ ε : ℝ, 0 ≤ ε ∧ Fintype.card I * ε ≤ δ ∧ ∀ i j, ‖(A - S) i j‖ ≤ ε
  relative : ∀ v, |(formRe A v - m * normSqSum v) - (formRe S v - r * normSqSum v)| ≤
    η * (formRe S v - r * normSqSum v)

open Finset in
theorem IsFormComparison.absolute (h : IsFormComparison A S m r δ η) (v : I → ℂ) :
    |formRe A v - formRe S v| ≤ δ * normSqSum v := by
  obtain ⟨ε, hε, hδ, h1⟩ := h.close
  rw [← formRe_sub, formRe]
  refine (Complex.abs_re_le_norm _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, ε * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [mulVec, dotProduct, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
      calc
        _ = ‖(A - S) i j‖ * (‖v i‖ * ‖v j‖) := by ring
        _ ≤ ε * (‖v i‖ * ‖v j‖) := mul_le_mul_of_nonneg_right (h1 i j) (by positivity)
        _ ≤ _ := by linarith [mul_nonneg hε (sq_nonneg (‖v i‖ - ‖v j‖))]
    _ = Fintype.card I * ε * normSqSum v := by
      simp only [← sum_div, ← Finset.mul_sum, sum_add_distrib, sum_const, card_univ,
        nsmul_eq_mul, normSqSum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ (normSqSum_nonneg v)

/-- Pair every eigenvalue by two bounds at once. The same statement
holds for any matrix with the characteristic polynomial of `A`. -/
theorem IsFormComparison.spectral [DecidableEq I] (hcomp : IsFormComparison A S m r δ η)
    (hM : A.charpoly = M.charpoly) (hA : A.IsHermitian) (hS : S.IsHermitian)
    (hη : 0 ≤ η) (hη' : η < 1) :
    SpectralMatching M S (fun x y ↦ |x - y| ≤ δ ∧ |(x - m) - (y - r)| ≤ η * (y - r)) := by
  obtain ⟨ε, hε, hδ, h⟩ := hcomp.close
  refine .of_eigenvalues hM hA hS (fun i ↦ ⟨?_, Perturbation.relative_eigenvalues hA hS
    hη hη' hcomp.relative i⟩)
  rw [abs_sub_comm]
  refine le_trans ?_ hδ
  exact Perturbation.abs_eigenvalues_sub_le (isSymmetric_toEuclideanLin_iff.mpr hS)
    (isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace (fun x ↦ by
      rw [← map_sub]
      exact norm_toLp_mulVec_le (M := A - S) (N := Fintype.card I * ε)
        (by positivity)
        (fun i ↦ (Finset.sum_le_sum fun j _ ↦ h i j).trans_eq (by simp))
        (fun j ↦ (Finset.sum_le_sum fun i _ ↦ h i j).trans_eq (by simp)) x) _

end LGT

end
