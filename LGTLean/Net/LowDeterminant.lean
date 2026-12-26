/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Determinants of operators on a finite-dimensional space of states

Let `Ψ_1, …, Ψ_q` be orthonormal vectors with the span `W`, and let `⟨Ψ_i, A Ψ_j⟩` be the matrix of
the compression of a bounded operator `A` to `W` (`ManyBody.lowMatrix`).

* `ManyBody.norm_det_sub_det_le`: `|det A - det B| ≤ q! q ε` for matrices with entries of modulus
  at most one whose entries differ by at most `ε`.
* `ManyBody.det_lowMatrix_eq_of_translate`, `ManyBody.trace_lowMatrix_eq_of_translate`: the
  determinant and the trace do not change under a symmetry that preserves `W`.
* `ManyBody.norm_det_lowMatrix_sub_exp_le`: let the self-adjoint operator `C` map `W` to `W`, and
  let `M x` be nearly `e^{-iφ r} x` for every unit vector `x` of `W` with `C x = r x`. Then
  `det ⟨Ψ_i, M Ψ_j⟩` is nearly `e^{-iφ tr_W C}`.

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem norm_finsetProd_sub_le {J : Type*} (s : Finset J) {a b : J → ℂ} {ε : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (h : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have h1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    have h2 : ‖∏ j ∈ s, a j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ha j
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h3 := mul_le_mul (h i) h2 (norm_nonneg _) ((norm_nonneg _).trans (h i))
    have h4 := mul_le_mul (hb i) ih (norm_nonneg _) zero_le_one
    push_cast
    linarith

/-- **The determinant depends continuously on the entries.** -/
theorem norm_det_sub_det_le {A B : Matrix I I ℂ} {ε : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (h : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ‖A.det - B.det‖ ≤ (Fintype.card I).factorial * (Fintype.card I * ε) := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Fintype.card I * ε)
    fun σ _ ↦ ?_).trans (le_of_eq ?_))
  · rw [← smul_sub, Units.smul_def, zsmul_eq_mul, norm_mul]
    have h1 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2 <;> simp [h2]
    rw [h1, one_mul]
    exact norm_finsetProd_sub_le _ (fun i ↦ hA _ _) (fun i ↦ hB _ _) fun i ↦ h _ _
  · rw [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Ψ : I → E}

/-- The matrix `⟨Ψ_i, A Ψ_j⟩`. -/
def lowMatrix (Ψ : I → E) (A : E →L[ℂ] E) : Matrix I I ℂ := fun i j ↦ ⟪Ψ i, A (Ψ j)⟫_ℂ

variable (hΨ : Orthonormal ℂ Ψ)

include hΨ

omit [DecidableEq I] in
theorem eq_sum_of_mem_span {x : E} (hx : x ∈ Submodule.span ℂ (Set.range Ψ)) :
    x = ∑ k, ⟪Ψ k, x⟫_ℂ • Ψ k := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hΨ.inner_right_fintype]

omit [DecidableEq I] in
theorem norm_lowMatrix_le {A : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (i j : I) : ‖lowMatrix Ψ A i j‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hΨ.1, one_mul]
  exact (A.le_opNorm _).trans (by rwa [hΨ.1, mul_one])

/-- The matrices of an operator and of its image under a symmetry that preserves the space are
unitarily equivalent. -/
theorem exists_lowMatrix_eq {U : E →L[ℂ] E} (hU : ∀ x, ‖U x‖ = ‖x‖)
    (hUΨ : ∀ i, U (Ψ i) ∈ Submodule.span ℂ (Set.range Ψ)) :
    ∃ u : Matrix I I ℂ, uᴴ * u = 1 ∧ ∀ A A' : E →L[ℂ] E, (∀ i, U (A (Ψ i)) = A' (U (Ψ i))) →
      lowMatrix Ψ A = uᴴ * lowMatrix Ψ A' * u := by
  let V : E →ₗᵢ[ℂ] E := ⟨U.toLinearMap, hU⟩
  have hV : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := V.inner_map_map
  have he := fun i ↦ eq_sum_of_mem_span hΨ (hUΨ i)
  refine ⟨lowMatrix Ψ U, ?_, fun A A' h ↦ ?_⟩
  · ext i j
    have h1 := hV (Ψ i) (Ψ j)
    nth_rw 1 [he i] at h1
    simp only [sum_inner, inner_smul_left] at h1
    rw [orthonormal_iff_ite.1 hΨ] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
    rfl
  · ext i j
    have h1 : lowMatrix Ψ A i j = ⟪U (Ψ i), A' (U (Ψ j))⟫_ℂ := by rw [← h, hV]; rfl
    rw [h1, he i, he j, map_sum, sum_inner, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, inner_sum, Matrix.mul_apply]
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [map_smul, inner_smul_right, mul_comm]
    rfl

theorem det_lowMatrix_eq_of_translate {U : E →L[ℂ] E} (hU : ∀ x, ‖U x‖ = ‖x‖)
    (hUΨ : ∀ i, U (Ψ i) ∈ Submodule.span ℂ (Set.range Ψ)) {A A' : E →L[ℂ] E}
    (h : ∀ i, U (A (Ψ i)) = A' (U (Ψ i))) : (lowMatrix Ψ A).det = (lowMatrix Ψ A').det := by
  obtain ⟨u, hu, h1⟩ := exists_lowMatrix_eq hΨ hU hUΨ
  rw [h1 A A' h, det_mul, det_mul, mul_right_comm, ← det_mul, hu, det_one, one_mul]

theorem trace_lowMatrix_eq_of_translate {U : E →L[ℂ] E} (hU : ∀ x, ‖U x‖ = ‖x‖)
    (hUΨ : ∀ i, U (Ψ i) ∈ Submodule.span ℂ (Set.range Ψ)) {A A' : E →L[ℂ] E}
    (h : ∀ i, U (A (Ψ i)) = A' (U (Ψ i))) :
    (lowMatrix Ψ A).trace = (lowMatrix Ψ A').trace := by
  obtain ⟨u, hu, h1⟩ := exists_lowMatrix_eq hΨ hU hUΨ
  rw [h1 A A' h, trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hu, Matrix.one_mul]

/-- **The determinant of the phase of a charge.** Let the self-adjoint operator `C` map the span `W`
of the `Ψ_i` to itself, and let `‖M x - e^{-iφ r} x‖ ≤ ε` for every unit vector `x` of `W` with
`C x = r x`. Then `det ⟨Ψ_i, M Ψ_j⟩` is nearly `e^{-iφ tr_W C}`. -/
theorem norm_det_lowMatrix_sub_exp_le [CompleteSpace E] {C M : E →L[ℂ] E} (hC : IsSelfAdjoint C)
    (hCΨ : ∀ i, C (Ψ i) ∈ Submodule.span ℂ (Set.range Ψ)) (hM : ‖M‖ ≤ 1) {φ ε : ℝ}
    (h : ∀ x ∈ Submodule.span ℂ (Set.range Ψ), ‖x‖ = 1 → ∀ r : ℝ, C x = (r : ℂ) • x →
      ‖M x - Complex.exp (-(φ * r) * Complex.I) • x‖ ≤ ε) :
    ‖(lowMatrix Ψ M).det - Complex.exp (-(φ * (lowMatrix Ψ C).trace) * Complex.I)‖ ≤
      (Fintype.card I).factorial * (Fintype.card I * (Fintype.card I * ε)) := by
  have hsym : ∀ x y, ⟪C x, y⟫_ℂ = ⟪x, C y⟫_ℂ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hC.star_eq]
  have hherm : (lowMatrix Ψ C).IsHermitian := by
    ext i j
    rw [conjTranspose_apply]
    change star ⟪Ψ j, C (Ψ i)⟫_ℂ = ⟪Ψ i, C (Ψ j)⟫_ℂ
    rw [← hsym]
    exact inner_conj_symm _ _
  set U : Matrix I I ℂ := hherm.eigenvectorUnitary.val with hUdef
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hherm.eigenvectorUnitary.property
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hherm.eigenvectorUnitary.property
  set r := hherm.eigenvalues with hr
  -- the eigenvectors in `W`
  set χ : I → E := fun l ↦ ∑ k, U k l • Ψ k with hχ
  have hspan : ∀ k, Ψ k ∈ Submodule.span ℂ (Set.range Ψ) := fun k ↦
    Submodule.subset_span ⟨k, rfl⟩
  have hχW : ∀ l, χ l ∈ Submodule.span ℂ (Set.range Ψ) := fun l ↦
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hspan k)
  have hχin : ∀ k l, ⟪Ψ k, χ l⟫_ℂ = U k l := fun k l ↦ hΨ.inner_right_fintype _ k
  have hχn : ∀ l, ‖χ l‖ = 1 := fun l ↦ by
    have h1 : ⟪χ l, χ l⟫_ℂ = 1 := by
      have h2 := congrFun (congrFun hUU l) l
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
      rw [← h2]
      conv_lhs => rw [hχ]
      dsimp only
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, hχin]
      rfl
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖χ l‖ ^ 2 = 1 := Complex.ofReal_injective (by
      rw [Complex.ofReal_one, ← h1]
      push_cast
      rfl)
    nlinarith [norm_nonneg (χ l)]
  have hχe : ∀ l, C (χ l) = (r l : ℂ) • χ l := fun l ↦ by
    have h1 : C (χ l) ∈ Submodule.span ℂ (Set.range Ψ) := by
      rw [hχ]
      dsimp only
      rw [map_sum]
      exact Submodule.sum_mem _ fun k _ ↦ by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (hCΨ k)
    rw [eq_sum_of_mem_span hΨ h1, hχ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1
    have h2 := congrFun (hherm.mulVec_eigenvectorBasis l) k
    rw [map_sum, inner_sum]
    simp only [map_smul, inner_smul_right]
    have h3 : ∑ i, U i l * ⟪Ψ k, C (Ψ i)⟫_ℂ = (lowMatrix Ψ C *ᵥ fun i ↦ U i l) k := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h3]
    exact h2
  have hΨχ : ∀ j, Ψ j = ∑ l, star (U j l) • χ l := fun j ↦ by
    simp only [hχ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have h1 : ∀ k, ∑ l, star (U j l) * U k l = if k = j then 1 else 0 := fun k ↦ by
      have h2 := congrFun (congrFun hUU' k) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hUn : ∀ i l, ‖U i l‖ ≤ 1 := fun i l ↦ by
    rw [← hχin]
    exact (norm_inner_le_norm _ _).trans (by rw [hΨ.1, hχn, one_mul])
  -- the phases
  set e : I → ℂ := fun l ↦ Complex.exp (-(φ * r l) * Complex.I) with he
  have hen : ∀ l, ‖e l‖ = 1 := fun l ↦ by
    have := Complex.norm_exp_ofReal_mul_I (-(φ * r l))
    rwa [Complex.ofReal_neg, Complex.ofReal_mul] at this
  set D : Matrix I I ℂ := U * diagonal e * star U with hD
  have hDapp : ∀ i j, D i j = ⟪Ψ i, ∑ l, (star (U j l) * e l) • χ l⟫_ℂ := fun i j ↦ by
    rw [hD, Matrix.mul_apply, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_diagonal, inner_smul_right, hχin]
    change U i l * e l * star (U j l) = _
    ring
  have hdiff : ∀ i j, ‖lowMatrix Ψ M i j - D i j‖ ≤ Fintype.card I * ε := fun i j ↦ by
    have h1 : lowMatrix Ψ M i j - D i j =
        ⟪Ψ i, ∑ l, star (U j l) • (M (χ l) - e l • χ l)⟫_ℂ := by
      rw [hDapp]
      change ⟪Ψ i, M (Ψ j)⟫_ℂ - _ = _
      rw [← inner_sub_right]
      congr 1
      conv_lhs => rw [hΨχ j]
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_sub, smul_smul]
    rw [h1]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hΨ.1, one_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ε fun l _ ↦ ?_).trans
      (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul])))
    rw [norm_smul, norm_star]
    have h2 := h _ (hχW l) (hχn l) (r l) (hχe l)
    calc _ ≤ 1 * ε := mul_le_mul (hUn j l) h2 (norm_nonneg _) zero_le_one
      _ = ε := one_mul _
  have hdet : D.det = Complex.exp (-(φ * (lowMatrix Ψ C).trace) * Complex.I) := by
    rw [hD, det_mul, det_mul, mul_right_comm, ← det_mul, hUU', det_one, one_mul, det_diagonal,
      he, ← Complex.exp_sum, hherm.trace_eq_sum_eigenvalues]
    congr 1
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rfl
  have hDn : ∀ i j, ‖D i j‖ ≤ 1 := fun i j ↦ by
    -- `D` is unitary
    have h1 : D ∈ unitaryGroup I ℂ := by
      refine mul_mem (mul_mem hherm.eigenvectorUnitary.property ?_)
        (Unitary.star_mem hherm.eigenvectorUnitary.property)
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext l
      have h2 := Complex.mul_conj' (e l)
      rw [hen l] at h2
      simpa using h2
    exact entry_norm_bound_of_unitary h1 i j
  rw [← hdet]
  exact norm_det_sub_det_le (norm_lowMatrix_le hΨ hM) hDn hdiff

end ManyBody

end
