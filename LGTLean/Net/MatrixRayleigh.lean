/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Eigenvalues of a matrix whose elements are known up to an error

Let the elements of the matrix `N` of the size `n` differ by at most `δ` from those of `S`.

* If `Re ⟨v, S v⟩ ≥ c ‖v‖²` for all `v`, then every eigenvalue of `N` has at least the real part
  `c - n δ` (`LGT.sub_le_re_of_mulVec_eq`).
* If `N` is Hermitian and `S w = c w` for one `w ≠ 0`, then `N` has an eigenvalue with a distance of
  at most `n δ` from `c` (`LGT.exists_abs_eigenvalue_sub_le`).
* If `N` is Hermitian and `⟨w, N w⟩ ≤ c ‖w‖²` for one `w ≠ 0`, then `N` has an eigenvalue `≤ c`
  (`LGT.exists_eigenvalue_le`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {Q : Type*} [Fintype Q] {N S : Matrix Q Q ℂ} {c δ : ℝ}

/-- The square norm of `E v` for a matrix `E` with elements of at most `δ`. -/
theorem sum_norm_mulVec_sq_le {E : Matrix Q Q ℂ} (hE : ∀ q q', ‖E q q'‖ ≤ δ)
    (v : Q → ℂ) : ∑ q, ‖(E *ᵥ v) q‖ ^ 2 ≤ (Fintype.card Q * δ) ^ 2 * ∑ q, ‖v q‖ ^ 2 := by
  have h1 : ∀ q, ‖(E *ᵥ v) q‖ ^ 2 ≤ Fintype.card Q * (δ ^ 2 * ∑ q', ‖v q'‖ ^ 2) := fun q ↦ by
    have h2 : ‖(E *ᵥ v) q‖ ≤ ∑ q', δ * ‖v q'‖ := (norm_sum_le _ _).trans
      (sum_le_sum fun q' _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hE q q') (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    refine (sq_sum_le_card_mul_sum_sq (s := (univ : Finset Q)) (f := fun q' ↦ δ * ‖v q'‖)).trans
      (le_of_eq ?_)
    simp_rw [mul_pow]
    rw [← mul_sum, card_univ]
  refine (sum_le_sum fun q _ ↦ h1 q).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **A lower bound for the eigenvalues** from a lower bound of the quadratic form. -/
theorem sub_le_re_of_mulVec_eq (hδ : 0 ≤ δ) (hN : ∀ q q', ‖(N - S) q q'‖ ≤ δ)
    (hS : ∀ v : Q → ℂ, c * ∑ q, ‖v q‖ ^ 2 ≤ (∑ q, starRingEnd ℂ (v q) * (S *ᵥ v) q).re)
    {z : ℂ} {v : Q → ℂ} (hv : v ≠ 0) (hz : N *ᵥ v = z • v) : c - Fintype.card Q * δ ≤ z.re := by
  set V : ℝ := ∑ q, ‖v q‖ ^ 2 with hV
  have hV0 : 0 < V := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hv
    exact sum_pos' (fun q _ ↦ sq_nonneg _) ⟨q, mem_univ q, by
      have := norm_pos_iff.2 hq
      positivity⟩
  have h1 : (∑ q, starRingEnd ℂ (v q) * (N *ᵥ v) q).re = z.re * V := by
    have h2 : ∑ q, starRingEnd ℂ (v q) * (N *ᵥ v) q = z * (V : ℂ) := by
      rw [hz, hV, Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow, ← Complex.conj_mul']
      ring
    rw [h2, Complex.re_mul_ofReal]
  have h2 : ‖∑ q, starRingEnd ℂ (v q) * ((N - S) *ᵥ v) q‖ ≤ Fintype.card Q * δ * V := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul, RCLike.norm_conj]
    have h3 := sum_mul_sq_le_sq_mul_sq univ (fun q ↦ ‖v q‖) fun q ↦ ‖((N - S) *ᵥ v) q‖
    have h4 := h3.trans (mul_le_mul_of_nonneg_left (sum_norm_mulVec_sq_le hN v) hV0.le)
    refine (pow_le_pow_iff_left₀ (sum_nonneg fun q _ ↦ by positivity) (by positivity)
      two_ne_zero).1 (h4.trans (le_of_eq ?_))
    ring
  have h3 : ∑ q, starRingEnd ℂ (v q) * (N *ᵥ v) q = ∑ q, starRingEnd ℂ (v q) * (S *ᵥ v) q +
      ∑ q, starRingEnd ℂ (v q) * ((N - S) *ᵥ v) q := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [sub_mulVec, Pi.sub_apply]
    ring
  have h4 := hS v
  have h5 := (abs_le.1 (Complex.abs_re_le_norm (∑ q, starRingEnd ℂ (v q) *
    ((N - S) *ᵥ v) q))).1
  rw [h3, Complex.add_re] at h1
  refine le_of_mul_le_mul_right ?_ hV0
  linarith

open scoped ComplexOrder in
/-- **A Hermitian matrix has an eigenvalue at most equal to any value of its Rayleigh quotient.** -/
theorem exists_eigenvalue_le [DecidableEq Q] (hH : N.IsHermitian) {w : Q → ℂ} (hw : w ≠ 0)
    (h : (∑ q, starRingEnd ℂ (w q) * (N *ᵥ w) q).re ≤ c * ∑ q, ‖w q‖ ^ 2) :
    ∃ i, hH.eigenvalues i ≤ c := by
  by_contra! hcon
  have h1 : (N - (c : ℂ) • 1).IsHermitian :=
    hH.sub (Matrix.isHermitian_one.smul (Complex.conj_ofReal c))
  have h2 : (N - (c : ℂ) • 1).PosDef := h1.posDef_iff_eigenvalues_pos.2 fun j ↦ by
    have h3 : N *ᵥ (h1.eigenvectorBasis j).ofLp =
        ((h1.eigenvalues j + c : ℝ) : ℂ) • (h1.eigenvectorBasis j).ofLp := by
      have h4 := h1.mulVec_eigenvectorBasis j
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at h4
      rw [h4, Complex.ofReal_add, add_smul]
      rfl
    have h5 : ((h1.eigenvalues j + c : ℝ) : ℂ) ∈ spectrum ℂ N := by
      rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := (h1.eigenvectorBasis j).ofLp)
        ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, h3]), fun h6 ↦ ?_⟩
      exact h1.eigenvectorBasis.orthonormal.ne_zero j (by ext q; exact congrFun h6 q)
    rw [hH.spectrum_eq_image_range] at h5
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h5
    have h7 : hH.eigenvalues i = h1.eigenvalues j + c := Complex.ofReal_injective hi
    linarith [hcon i]
  have h3 := h2.re_dotProduct_pos hw
  have h4 : star w ⬝ᵥ (N - (c : ℂ) • 1) *ᵥ w =
      ∑ q, starRingEnd ℂ (w q) * (N *ᵥ w) q - ((c * ∑ q, ‖w q‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, Complex.ofReal_mul,
      Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, smul_eq_mul, RCLike.star_def, Complex.ofReal_pow,
      Complex.conj_mul']
  rw [h4] at h3
  simp only [RCLike.re_eq_complex_re, Complex.sub_re, Complex.ofReal_re] at h3
  linarith

/-- **An eigenvalue close to `c`** from an approximate eigenvector. -/
theorem exists_abs_eigenvalue_sub_le [DecidableEq Q] (hH : N.IsHermitian) (hδ : 0 ≤ δ)
    (hN : ∀ q q', ‖(N - S) q q'‖ ≤ δ) {w : Q → ℂ} (hw : w ≠ 0) (hS : S *ᵥ w = (c : ℂ) • w) :
    ∃ i, |hH.eigenvalues i - c| ≤ Fintype.card Q * δ := by
  by_contra! hcon
  set b := hH.eigenvectorBasis with hb
  let x : EuclideanSpace ℂ Q := WithLp.toLp 2 w
  let y : EuclideanSpace ℂ Q := WithLp.toLp 2 ((N - S) *ᵥ w)
  have hx0 : x ≠ 0 := fun h ↦ hw (congrArg WithLp.ofLp h)
  have h1 : ∀ i, ⟪b i, y⟫_ℂ = ((hH.eigenvalues i - c : ℝ) : ℂ) * ⟪b i, x⟫_ℂ := fun i ↦ by
    have h2 : (N - S) *ᵥ w = N *ᵥ w - (c : ℂ) • w := by rw [sub_mulVec, hS]
    have h3 : ⟪b i, WithLp.toLp 2 (N *ᵥ w)⟫_ℂ = hH.eigenvalues i * ⟪b i, x⟫_ℂ := by
      have h4 := hH.mulVec_eigenvectorBasis i
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change (N *ᵥ w) ⬝ᵥ star (b i).ofLp = _ * (w ⬝ᵥ star (b i).ofLp)
      have h5 : star (b i).ofLp ᵥ* N = star (N *ᵥ (b i).ofLp) := by
        rw [star_mulVec, hH.eq]
      rw [dotProduct_comm, dotProduct_mulVec, h5, h4]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, star_smul, mul_sum]
      refine sum_congr rfl fun q _ ↦ ?_
      simp only [Complex.real_smul, star_trivial]
      ring
    have h4 : y = WithLp.toLp 2 (N *ᵥ w) - (c : ℂ) • x := by
      change WithLp.toLp 2 ((N - S) *ᵥ w) = _
      rw [h2]
      rfl
    rw [h4, inner_sub_right, inner_smul_right, h3]
    push_cast
    ring
  have h2 : ‖y‖ ^ 2 ≤ (Fintype.card Q * δ) ^ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact sum_norm_mulVec_sq_le hN w
  rw [← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, mul_sum] at h2
  obtain ⟨i, hi⟩ : ∃ i, ⟪b i, x⟫_ℂ ≠ 0 := by
    by_contra! h0
    refine hx0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
    rw [← b.sum_sq_norm_inner_right]
    exact sum_eq_zero fun i _ ↦ by rw [h0, norm_zero, zero_pow two_ne_zero]
  have hnδ : 0 ≤ Fintype.card Q * δ := by positivity
  have h3 : ∀ i, (Fintype.card Q * δ) ^ 2 < (hH.eigenvalues i - c) ^ 2 := fun i ↦ by
    rw [← sq_abs (hH.eigenvalues i - c)]
    exact pow_lt_pow_left₀ (hcon i) hnδ two_ne_zero
  refine absurd h2 (not_le.2 (sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ i, ?_⟩))
  · rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow |_|, sq_abs]
    exact mul_le_mul_of_nonneg_right (h3 j).le (sq_nonneg _)
  · rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow |_|, sq_abs]
    exact mul_lt_mul_of_pos_right (h3 i) (pow_pos (norm_pos_iff.2 hi) 2)

end LGT

end
