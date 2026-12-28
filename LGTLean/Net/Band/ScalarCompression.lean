/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.Amplification

/-!
# Scalar compression for arbitrary observables

A uniform bound on the half-difference of the means of Hermitian
contractions controls all matrix elements of the compression of an
arbitrary operator. The cost in polarization is independent of the
dimensions of the algebra and the subspace. This translates a
measurement estimate into the usual form of the local topological
order condition, cf. arXiv:1001.0344, Section 2.2, TQO-1.
-/

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.HasDistinguishabilityLE

variable {n : Type*} [Fintype n] [DecidableEq n]
  {W : Submodule ℂ (EuclideanSpace ℂ n)}
  {S : StarSubalgebra ℂ (Matrix n n ℂ)} {η : ℝ}
  {x y x₀ : EuclideanSpace ℂ n} {A : Matrix n n ℂ}

private theorem re_diff_le (h : HasDistinguishabilityLE W S η) (hA : A ∈ S)
    (hx : x ∈ W) (hnx : ‖x‖ = 1) (hy : y ∈ W) (hny : ‖y‖ = 1) :
    (⟪x, toEuclideanLin A x⟫_ℂ).re - (⟪y, toEuclideanLin A y⟫_ℂ).re ≤ 2 * η * ‖A‖ := by
  by_cases ha : A = 0
  · simp [ha]
  let d := 2 * ‖A‖
  have hd : 0 < d := mul_pos (by norm_num) (norm_pos_iff.mpr ha)
  let B := (↑d⁻¹ : ℂ) • (A + Aᴴ)
  have hB : B ∈ S := S.smul_mem (add_mem hA (star_mem hA)) _
  have hh : B.IsHermitian := by
    have hh' : (A + Aᴴ).IsHermitian := by
      rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    exact hh'.smul (by simp [isSelfAdjoint_iff])
  have hb : ‖B‖ ≤ 1 := by
    unfold B
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
      inv_mul_le_iff₀ hd, mul_one]
    apply (norm_add_le _ _).trans
    rw [← star_eq_conjTranspose, norm_star, ← two_mul]
  have hval (z : EuclideanSpace ℂ n) : (⟪z, toEuclideanLin B z⟫_ℂ).re =
      d⁻¹ * (2 * (⟪z, toEuclideanLin A z⟫_ℂ).re) := by
    unfold B
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, map_add, LinearMap.add_apply,
      inner_add_right, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← inner_conj_symm (toEuclideanLin A z) z]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
      Complex.conj_re, two_mul]
  have h' := h B hB hh hb x hx hnx y hy hny
  rw [hval, hval, ← mul_sub, inv_mul_le_iff₀ hd] at h'
  unfold d at h'
  linarith

/-- Rotate the difference of the two means to the positive real axis
before testing its Hermitian part. -/
theorem norm_diff_le (h : HasDistinguishabilityLE W S η) (hη : 0 ≤ η) (hA : A ∈ S)
    (hx : x ∈ W) (hnx : ‖x‖ = 1) (hy : y ∈ W) (hny : ‖y‖ = 1) :
    ‖⟪x, toEuclideanLin A x⟫_ℂ - ⟪y, toEuclideanLin A y⟫_ℂ‖ ≤ 2 * η * ‖A‖ := by
  let z := ⟪x, toEuclideanLin A x⟫_ℂ - ⟪y, toEuclideanLin A y⟫_ℂ
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    positivity
  have H := h.re_diff_le (S.smul_mem hA (starRingEnd ℂ z)) hx hnx hy hny
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right, ← Complex.sub_re, ← mul_sub,
    norm_smul, Complex.norm_conj] at H
  change (starRingEnd ℂ z * z).re ≤ _ at H
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, sq] at H
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  exact H.trans_eq (by ring)

omit [DecidableEq n] in
private theorem scaled_diagonal
    (T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) {C : ℝ}
    (h : ∀ u ∈ W, ‖u‖ = 1 → ‖⟪u, T u⟫_ℂ‖ ≤ C)
    (u : EuclideanSpace ℂ n) (hu : u ∈ W) :
    ‖⟪T u, u⟫_ℂ‖ ≤ C * ‖u‖ ^ 2 := by
  by_cases h0 : u = 0
  · simp [h0]
  have hp := norm_pos_iff.mpr h0
  let z := (‖u‖ : ℂ)⁻¹ • u
  have hn : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hp.ne']
  have hz := h z (W.smul_mem _ hu) hn
  have he : (‖u‖ : ℂ) • z = u := smul_inv_smul₀ (by exact_mod_cast hp.ne') _
  rw [norm_inner_symm]
  calc
    ‖⟪u, T u⟫_ℂ‖ = ‖⟪(‖u‖ : ℂ) • z, T ((‖u‖ : ℂ) • z)⟫_ℂ‖ := by rw [he]
    _ = ‖⟪z, T z⟫_ℂ‖ * ‖u‖ ^ 2 := by
      rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul]
      simp only [Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (sq_nonneg _)

omit [DecidableEq n] in
private theorem polarization_bound
    (T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) {C : ℝ}
    (h : ∀ u ∈ W, ‖u‖ = 1 → ‖⟪u, T u⟫_ℂ‖ ≤ C)
    (hx : x ∈ W) (hnx : ‖x‖ = 1) (hy : y ∈ W) (hny : ‖y‖ = 1) :
    ‖⟪x, T y⟫_ℂ‖ ≤ 2 * C := by
  have h1 := scaled_diagonal T h _ (W.add_mem hx hy)
  have h2 := scaled_diagonal T h _ (W.sub_mem hx hy)
  have h3 := scaled_diagonal T h _ (W.add_mem hx (W.smul_mem Complex.I hy))
  have h4 := scaled_diagonal T h _ (W.sub_mem hx (W.smul_mem Complex.I hy))
  have ha := parallelogram_law_with_norm ℂ x y
  have hb := parallelogram_law_with_norm ℂ x (Complex.I • y)
  simp only [hnx, hny, norm_smul, Complex.norm_I, mul_one, one_pow] at ha hb
  rw [norm_inner_symm, inner_map_polarization, norm_div]
  have hc : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
  rw [hc, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_)
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    linarith only [h1, h2, h3, h4, congrArg (fun a ↦ C * a) ha, congrArg (fun a ↦ C * a) hb]

/-- Every operator in the tested star algebra is nearly scalar between
*all* unit vectors of the subspace. The scalar is the expectation in
any one fixed unit vector. -/
theorem scalar_matrix_elements (h : HasDistinguishabilityLE W S η) (hη : 0 ≤ η)
    (hx₀ : x₀ ∈ W) (hn₀ : ‖x₀‖ = 1) (hA : A ∈ S) :
    ∃ c : ℂ, ∀ x ∈ W, ‖x‖ = 1 → ∀ y ∈ W, ‖y‖ = 1 →
      ‖⟪x, toEuclideanLin A y⟫_ℂ - c * ⟪x, y⟫_ℂ‖ ≤ 4 * η * ‖A‖ := by
  let c := ⟪x₀, toEuclideanLin A x₀⟫_ℂ
  let T := toEuclideanLin A - c • LinearMap.id
  have hdiag : ∀ u ∈ W, ‖u‖ = 1 → ‖⟪u, T u⟫_ℂ‖ ≤ 2 * η * ‖A‖ := by
    intro u hu hn
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn, RCLike.ofReal_one,
      one_pow, mul_one]
    exact h.norm_diff_le hη hA hu hn hx₀ hn₀
  refine ⟨c, fun x hx hnx y hy hny ↦ ?_⟩
  have hh := polarization_bound T hdiag hx hnx hy hny
  simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
    inner_smul_right] at hh
  exact hh.trans_eq (by ring)

end ManyBody.HasDistinguishabilityLE
