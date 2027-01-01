/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GeneratorGap

/-!
# A lower bound for a self-adjoint operator between its levels

Let `Ψ_j` be finitely many orthonormal eigenvectors of a self-adjoint operator `A`, with eigenvalues
of absolute value at least `c`, and let `c ‖x‖² ≤ Re ⟨x, A x⟩` for the vectors `x` of a subspace `F`
that are orthogonal to all `Ψ_j`. Then `c ‖x‖ ≤ ‖A x‖` on `F` (`ManyBody.mul_norm_le_of_levels`),
so the numbers of absolute value less than `c` are not in the spectrum of `A` on `F`.

The spectrum of a self-adjoint operator is real (`ManyBody.im_eq_zero_of_mem_spectrumSet`).

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The square norm of a sum with a combination of orthonormal vectors orthogonal to the rest. -/
private theorem norm_add_sum_sq {J : Type*} [Fintype J] {Ψ : J → E} (hΨ : Orthonormal ℂ Ψ)
    (r : J → ℂ) {y : E} (hy : ∀ j, ⟪Ψ j, y⟫_ℂ = 0) :
    ‖y + ∑ j, r j • Ψ j‖ ^ 2 = ‖y‖ ^ 2 + ∑ j, ‖r j‖ ^ 2 := by
  have h1 : ⟪y, ∑ j, r j • Ψ j⟫_ℂ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm, hy, map_zero, mul_zero]
  have h2 : ‖∑ j, r j • Ψ j‖ ^ 2 = ∑ j, ‖r j‖ ^ 2 := by
    have h3 := hΨ.inner_sum r r Finset.univ
    rw [inner_self_eq_norm_sq_to_K] at h3
    have h4 : (((‖∑ j, r j • Ψ j‖ ^ 2 : ℝ)) : ℂ) = ((∑ j, ‖r j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine h3.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Complex.conj_mul']
    exact_mod_cast h4
  have h3 := norm_add_pow_two (𝕜 := ℂ) y (∑ j, r j • Ψ j)
  rw [h1, map_zero, mul_zero, add_zero, h2] at h3
  exact h3

/-- **A lower bound between the levels** of a self-adjoint operator on a subspace. -/
theorem mul_norm_le_of_levels [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    {F : Submodule ℂ E} {J : Type*} [Fintype J] {Ψ : J → E} (hΨ : Orthonormal ℂ Ψ) {lam : J → ℝ}
    (heig : ∀ j, (Ψ j, (lam j : ℂ) • Ψ j) ∈ A.graph) (hΨF : ∀ j, Ψ j ∈ F) {c : ℝ} (hc : 0 ≤ c)
    (hlam : ∀ j, c ≤ |lam j|) (hgap : ∀ x y, (x, y) ∈ A.graph → x ∈ F →
      (∀ j, ⟪Ψ j, x⟫_ℂ = 0) → c * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re) {x y : E} (hxy : (x, y) ∈ A.graph)
    (hx : x ∈ F) : c * ‖x‖ ≤ ‖y‖ := by
  classical
  set r : J → ℂ := fun j ↦ ⟪Ψ j, x⟫_ℂ with hr
  set x' := x - ∑ j, r j • Ψ j with hx'
  set y' := y - ∑ j, (r j * lam j) • Ψ j with hy'
  have h1 : (x', y') ∈ A.graph := by
    have h2 := A.graph.sum_mem (t := Finset.univ) fun (j : J) _ ↦ A.graph.smul_mem (r j) (heig j)
    have h3 : ∑ j, r j • (Ψ j, (lam j : ℂ) • Ψ j) =
        (∑ j, r j • Ψ j, ∑ j, (r j * lam j) • Ψ j) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; rfl
      · rw [Prod.snd_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    rw [h3] at h2
    exact A.graph.sub_mem hxy h2
  have ho : ∀ j (s : J → ℂ), ⟪Ψ j, ∑ i, s i • Ψ i⟫_ℂ = s j := fun j s ↦
    hΨ.inner_right_fintype s j
  have h2 : ∀ j, ⟪Ψ j, x'⟫_ℂ = 0 := fun j ↦ by
    rw [hx', inner_sub_right, ho, sub_self]
  have h3 : ∀ j, ⟪Ψ j, y'⟫_ℂ = 0 := fun j ↦ by
    rw [← hA.mem_graph_iff_inner.1 h1 _ _ (heig j), inner_smul_left, h2, mul_zero]
  have h4 := hgap x' y' h1 (F.sub_mem hx (F.sum_mem fun j _ ↦ F.smul_mem _ (hΨF j))) h2
  have h5 : c * ‖x'‖ ≤ ‖y'‖ := by
    by_cases h0 : ‖x'‖ = 0
    · rw [h0, mul_zero]
      exact norm_nonneg _
    · have h7 : 0 < ‖x'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h8 := h4.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      refine le_of_mul_le_mul_left ?_ h7
      linarith
  have h6 : ‖x‖ ^ 2 = ‖x'‖ ^ 2 + ∑ j, ‖r j‖ ^ 2 := by
    rw [← norm_add_sum_sq hΨ r h2, hx', sub_add_cancel]
  have h7 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + ∑ j, ‖r j * lam j‖ ^ 2 := by
    rw [← norm_add_sum_sq hΨ _ h3, hy', sub_add_cancel]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, h6, h7, mul_add, ← mul_pow, Finset.mul_sum]
  refine add_le_add (pow_le_pow_left₀ (by positivity) h5 2) (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (hlam j) 2) (sq_nonneg _)

/-- **The spectrum of a self-adjoint operator is real.** -/
theorem im_eq_zero_of_mem_spectrumSet [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z ∈ spectrumSet A) : z.im = 0 := by
  by_contra h
  have key : ∀ z : ℂ, ∀ x y, (x, y) ∈ A.graph → |z.im| * ‖x‖ ≤ ‖y - z • x‖ := fun z x y hxy ↦ by
    have h1 : (⟪x, y⟫_ℂ).im = 0 := by
      have h2 := hA.mem_graph_iff_inner.1 hxy _ _ hxy
      rw [← inner_conj_symm] at h2
      exact Complex.conj_eq_iff_im.1 h2
    have h2 : (⟪x, y - z • x⟫_ℂ).im = -(z.im * ‖x‖ ^ 2) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, h1,
        zero_sub]
      congr 1
      have h3 : ((‖x‖ : ℂ)) ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      change (z * (‖x‖ : ℂ) ^ 2).im = _
      rw [h3, Complex.im_mul_ofReal]
    have h3 := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x (y - z • x))
    rw [h2, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)] at h3
    by_cases h0 : ‖x‖ = 0
    · rw [h0, mul_zero]
      exact norm_nonneg _
    · have h7 : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      refine le_of_mul_le_mul_left ?_ h7
      linarith
  refine notMem_spectrumSet_of_le hA (abs_pos.2 h) (key z) (fun x y hxy ↦ ?_) hz
  have h1 := key (starRingEnd ℂ z) x y hxy
  rwa [Complex.conj_im, abs_neg] at h1

end ManyBody

end
