/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Eigenvalues of a matrix close to a multiple of the identity minus a constant matrix

Let `A` be a Hermitian matrix of the size `n` whose elements differ by at most `δ` from those of
`m - c J`, where all elements of `J` are one, and `c ≥ 0`. The eigenvalues of `m - c J` are
`m - n c`, once, and `m`. The eigenvalues of `A` are the same up to `n (n + 2) δ`
(`LGT.exists_eigenvalues_near`).

*Proof.* `A - (m - c J)` has the norm at most `n δ`, so every eigenvalue of `A` is close to one of
the two values. The trace determines how many of them are close to `m - n c`, unless `c` is of the
order `δ`, when the two values agree up to the error.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT

variable {Q : Type*} [Fintype Q]

/-- The square norm of `a v + c s`, `s` the sum of the components of `v`. -/
private theorem sum_norm_sq_eq (v : Q → ℂ) (a c : ℝ) :
    ∑ q, ‖(a : ℂ) * v q + c * ∑ q', v q'‖ ^ 2 = a ^ 2 * ∑ q, ‖v q‖ ^ 2 +
      (2 * a * c + Fintype.card Q * c ^ 2) * ‖∑ q', v q'‖ ^ 2 := by
  set s := ∑ q', v q' with hs
  have h1 : ∀ q, ‖(a : ℂ) * v q + c * s‖ ^ 2 =
      a ^ 2 * ‖v q‖ ^ 2 + 2 * a * c * (v q * starRingEnd ℂ s).re + c ^ 2 * ‖s‖ ^ 2 := fun q ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have h2 : ∑ q, (v q * starRingEnd ℂ s).re = ‖s‖ ^ 2 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, ← hs, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- An eigenvalue is close to one of the two values. -/
private theorem abs_le_or_abs_le [Nonempty Q] {A : Matrix Q Q ℂ} {m c δ lam : ℝ}
    (hδ : 0 ≤ δ) [DecidableEq Q]
    (h : ∀ q q', ‖A q q' - ((if q = q' then (m : ℂ) else 0) - c)‖ ≤ δ) {v : Q → ℂ}
    (hv : ∑ q, ‖v q‖ ^ 2 = 1) (he : A.mulVec v = (lam : ℂ) • v) :
    |lam - m| ≤ Fintype.card Q * δ ∨ |lam - (m - Fintype.card Q * c)| ≤ Fintype.card Q * δ := by
  set n : ℝ := (Fintype.card Q : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set s := ∑ q', v q' with hs
  have h1 : ∀ q, ((lam - m : ℝ) : ℂ) * v q + c * s =
      ∑ q', (A q q' - ((if q = q' then (m : ℂ) else 0) - c)) * v q' := fun q ↦ by
    have h2 := congrFun he q
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [h2, ← Finset.mul_sum, ← hs]
    push_cast
    ring
  have h2 : ∑ q, ‖((lam - m : ℝ) : ℂ) * v q + c * s‖ ^ 2 ≤ (n * δ) ^ 2 := by
    have h3 : ∀ q, ‖((lam - m : ℝ) : ℂ) * v q + c * s‖ ^ 2 ≤ δ ^ 2 * n := fun q ↦ by
      have h4 : ‖((lam - m : ℝ) : ℂ) * v q + c * s‖ ≤ δ * ∑ q', ‖v q'‖ := by
        rw [h1, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q' _ ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h q q') (norm_nonneg _)
      have h5 : (∑ q', ‖v q'‖) ^ 2 ≤ n := by
        have h6 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Q)) (f := fun q ↦ ‖v q‖)
        rwa [hv, mul_one, Finset.card_univ] at h6
      refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    refine (Finset.sum_le_sum fun q _ ↦ h3 q).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [sum_norm_sq_eq, hv, ← hs, ← hn] at h2
  have h3 : ‖s‖ ^ 2 ≤ n := by
    have h4 : ‖s‖ ≤ ∑ q', ‖v q'‖ := norm_sum_le _ _
    have h6 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Q)) (f := fun q ↦ ‖v q‖)
    rw [hv, mul_one, Finset.card_univ] at h6
    exact (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans h6
  by_contra! hcon
  obtain ⟨h4, h5⟩ := hcon
  have hnδ : 0 ≤ n * δ := by positivity
  have h6 : (n * δ) ^ 2 < (lam - m) ^ 2 := by
    rw [← sq_abs (lam - m)]
    exact pow_lt_pow_left₀ h4 hnδ two_ne_zero
  have h7 : (n * δ) ^ 2 < (lam - (m - n * c)) ^ 2 := by
    rw [← sq_abs (lam - (m - n * c))]
    exact pow_lt_pow_left₀ h5 hnδ two_ne_zero
  -- a convex combination of the two squares
  set x : ℝ := ‖s‖ ^ 2 / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hn0).2 h3
  have hxs : ‖s‖ ^ 2 = n * x := by rw [hx]; field_simp
  rw [hxs] at h2
  have h8 : (lam - m) ^ 2 * 1 + (2 * (lam - m) * c + n * c ^ 2) * (n * x) =
      (1 - x) * (lam - m) ^ 2 + x * (lam - (m - n * c)) ^ 2 := by ring
  rw [h8] at h2
  rcases hx0.eq_or_lt with h9 | h9
  · rw [← h9] at h2
    linarith
  · nlinarith [mul_lt_mul_of_pos_left h7 h9, mul_le_mul_of_nonneg_left h6.le (sub_nonneg.2 hx1)]

/-- **The eigenvalues of a matrix close to `m - c J`**: one of them is close to `m - n c`, and the
others are close to `m`. -/
theorem exists_eigenvalues_near [Nonempty Q] [DecidableEq Q] {A : Matrix Q Q ℂ}
    (hA : A.IsHermitian) {m c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (h : ∀ q q', ‖A q q' - ((if q = q' then (m : ℂ) else 0) - c)‖ ≤ δ) :
    ∃ i₀, |hA.eigenvalues i₀ - (m - Fintype.card Q * c)| ≤
        Fintype.card Q * (Fintype.card Q + 2) * δ ∧
      ∀ i ≠ i₀, |hA.eigenvalues i - m| ≤ Fintype.card Q * (Fintype.card Q + 2) * δ := by
  classical
  set n : ℝ := (Fintype.card Q : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ i, |hA.eigenvalues i - m| ≤ n * δ ∨ |hA.eigenvalues i - (m - n * c)| ≤ n * δ :=
    fun i ↦ by
      refine abs_le_or_abs_le hδ h (v := (hA.eigenvectorBasis i).ofLp) ?_ ?_
      · have h2 := hA.eigenvectorBasis.orthonormal.1 i
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h2
        exact h2
      · have h2 := hA.mulVec_eigenvectorBasis i
        rw [h2]
        rfl
  set S := Finset.univ.filter fun i ↦ ¬|hA.eigenvalues i - m| ≤ n * δ with hS
  have hnδ : 0 ≤ n * δ := by positivity
  have hbig : n * δ ≤ n * (n + 2) * δ := by nlinarith [mul_nonneg hn0.le hnδ]
  have htr : |∑ i, (hA.eigenvalues i - m) + n * c| ≤ n * δ := by
    have h2 := hA.trace_eq_sum_eigenvalues
    have h3 : ((∑ i, (hA.eigenvalues i - m) + n * c : ℝ) : ℂ) =
        ∑ q, (A q q - ((if q = q then (m : ℂ) else 0) - c)) := by
      rw [Finset.sum_sub_distrib]
      simp only [ite_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have h4 : ∑ q, A q q = ((∑ i, hA.eigenvalues i : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact h2
      rw [h4, hn]
      push_cast
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h3]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ h q q).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlow : ∀ i ∈ S, |hA.eigenvalues i - (m - n * c)| ≤ n * δ := fun i hi ↦
    (h1 i).resolve_left (Finset.mem_filter.1 hi).2
  have hup : ∀ i ∉ S, |hA.eigenvalues i - m| ≤ n * δ := fun i hi ↦ by
    by_contra h2
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
  -- the number of the eigenvalues close to the lower value
  have hcount : |n * c * ((1 : ℝ) - S.card)| ≤ n * (n + 1) * δ := by
    have h2 : ∑ i, (hA.eigenvalues i - m) + n * c -
        ∑ i, (hA.eigenvalues i - m + if i ∈ S then n * c else 0) = n * c * (1 - S.card) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      ring
    have h3 : |∑ i, (hA.eigenvalues i - m + if i ∈ S then n * c else 0)| ≤ n * (n * δ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
        (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
      split_ifs with hi
      · refine (le_of_eq (congrArg abs ?_)).trans (hlow i hi)
        ring
      · rw [add_zero]
        exact hup i hi
    rw [← h2]
    refine (abs_sub _ _).trans ((add_le_add htr h3).trans (le_of_eq ?_))
    ring
  by_cases hS1 : S.card = 1
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hS1
    refine ⟨i₀, (hlow i₀ (by rw [hi₀]; exact Finset.mem_singleton_self _)).trans hbig,
      fun i hi ↦ (hup i ?_).trans hbig⟩
    rw [hi₀, Finset.mem_singleton]
    exact hi
  -- otherwise the two values are close to each other
  have hsmall : n * c ≤ n * (n + 1) * δ := by
    have h2 : 1 ≤ |(1 : ℝ) - S.card| := by
      have h3 : (1 : ℤ) ≤ |1 - (S.card : ℤ)| := Int.one_le_abs (by omega)
      exact_mod_cast h3
    rw [abs_mul, abs_of_nonneg (by positivity)] at hcount
    exact (le_mul_of_one_le_right (by positivity) h2).trans hcount
  have hall : ∀ i, |hA.eigenvalues i - m| ≤ n * (n + 2) * δ ∧
      |hA.eigenvalues i - (m - n * c)| ≤ n * (n + 2) * δ := fun i ↦ by
    have h3 : 0 ≤ n * c := by positivity
    rcases h1 i with h2 | h2 <;> rw [abs_le] at h2 <;>
      exact ⟨abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩,
        abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  exact ⟨Classical.arbitrary Q, (hall _).2, fun i _ ↦ (hall i).1⟩

end LGT

end
