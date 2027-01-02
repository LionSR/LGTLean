/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MatrixRayleigh

/-!
# Norms, differences and quadratic forms of finite complex vectors

For a vector `v : I → ℂ` on a finite set and a square matrix `A`, this file defines the squared norm
`‖v‖² = ∑ i, |v i|²`, the sum of the squared differences `∑ i, ∑ j, |v i - v j|²` and the real part
`Re ⟪v, A v⟫` of the quadratic form, all with the counting measure and without normalization. It
contains their algebra; in particular `∑ i, ∑ j, |v i - v j|² = 2 (|I| ‖v‖² - |∑ i, v i|²)`, and the
decomposition of both quantities for a product `I × J` into the contributions of the sums over `J`
and of the differences within `J`.

If `A` is Hermitian with `A 1 = 0` for the constant vector `1`, a lower bound `Re ⟪v, A v⟫ ≥ c ‖v‖²`
for the vectors with `∑ i, v i = 0` gives a bound of the sum of squared differences for all vectors.

## Main definitions

* `ManyBody.normSqSum`, `ManyBody.spreadSq`, `ManyBody.formRe`: the three quantities.

## Main results

* `ManyBody.spreadSq_eq`, `ManyBody.normSqSum_prod`, `ManyBody.spreadSq_prod`: the identities.
* `ManyBody.normSqSum_adjoint_le`: a bound for `B` on the vector `Bᴴ v` gives one for `Bᴴ` on `v`.
* `ManyBody.spreadSq_le_of_zero_mode`: the inequality for the squared differences.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The squared Euclidean norm `∑ i, |v i|²`. -/
def normSqSum (v : I → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- The sum `∑ i, ∑ j, |v i - v j|²` of the squared differences over all ordered pairs. -/
def spreadSq (v : I → ℂ) : ℝ := ∑ i, ∑ j, ‖v i - v j‖ ^ 2

/-- The real part of the quadratic form `⟪v, A v⟫ = ∑ i, ∑ j, conj (v i) * A i j * v j`. -/
def formRe (A : Matrix I I ℂ) (v : I → ℂ) := (star v ⬝ᵥ A *ᵥ v).re

theorem normSqSum_nonneg (v : I → ℂ) : 0 ≤ normSqSum v := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem spreadSq_nonneg (v : I → ℂ) : 0 ≤ spreadSq v :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem normSqSum_pos {v : I → ℂ} (h : v ≠ 0) : 0 < normSqSum v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, mem_univ _, pow_pos (norm_pos_iff.mpr hi) _⟩

/-- The product `vᴴ v` is the real number `∑ i, |v i|²`. -/
theorem normSqSum_eq (v : I → ℂ) : star v ⬝ᵥ v = (normSqSum v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    normSqSum, Complex.ofReal_sum, Complex.ofReal_pow]

private theorem sum_norm_sub_sq (v w : I → ℂ) :
    ∑ i, ∑ j, ‖v i - w j‖ ^ 2 = ‖(∑ i, v i) - ∑ j, w j‖ ^ 2 +
      (Fintype.card I * normSqSum v - ‖∑ i, v i‖ ^ 2) +
      (Fintype.card I * normSqSum w - ‖∑ i, w i‖ ^ 2) := by
  have h : ∑ i, ∑ j, (v i * starRingEnd ℂ (w j)).re =
      ((∑ i, v i) * starRingEnd ℂ (∑ j, w j)).re := by
    simp_rw [← Complex.re_sum, ← mul_sum, ← sum_mul, ← map_sum]
  have h' (x y : ℂ) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 -
      2 * (x * starRingEnd ℂ y).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
  simp only [h', sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, h, normSqSum]
  ring

/-- `∑ i, ∑ j, |v i - v j|² = 2 (|I| ‖v‖² - |∑ i, v i|²)`. -/
theorem spreadSq_eq (v : I → ℂ) :
    spreadSq v = 2 * (Fintype.card I * normSqSum v - ‖∑ i, v i‖ ^ 2) := by
  simpa [spreadSq, two_mul] using sum_norm_sub_sq v v

/-- For `|z| = 1`, `∑ i, ∑ j, |v i - z w j|²` is `|∑ i, v i - z ∑ j, w j|²` plus half the sums of
the squared differences of `v` and of `w`. -/
theorem sum_norm_sub_phase_sq (v w : I → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ i, ∑ j, ‖v i - z * w j‖ ^ 2 = ‖(∑ i, v i) - z * ∑ j, w j‖ ^ 2 +
      spreadSq v / 2 + spreadSq w / 2 := by
  rw [sum_norm_sub_sq v (fun j ↦ z * w j), spreadSq_eq, spreadSq_eq]
  simp only [normSqSum, ← mul_sum, norm_mul, hz, one_mul]
  ring

/-- For `v` on `I × J`, `|J| ‖v‖² = ∑ i, |∑ j, v (i, j)|² + (1/2) ∑ i, ∑ j, ∑ j', |v (i, j) - v (i,
j')|²`. -/
theorem normSqSum_prod (v : I × J → ℂ) :
    Fintype.card J * normSqSum v = normSqSum (fun i ↦ ∑ j, v (i, j)) +
      (∑ i, spreadSq fun j ↦ v (i, j)) / 2 := by
  rw [normSqSum, Fintype.sum_prod_type, mul_sum, normSqSum, Finset.sum_div,
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [spreadSq_eq, normSqSum]; ring

/-- For `v` on `I × J`, the sum of the squared differences of `v` is that of `i ↦ ∑ j, v (i, j)`
plus `|I|` times the sum over `i` of that of `j ↦ v (i, j)`. -/
theorem spreadSq_prod (v : I × J → ℂ) :
    spreadSq v = spreadSq (fun i ↦ ∑ j, v (i, j)) +
      Fintype.card I * ∑ i, spreadSq fun j ↦ v (i, j) := by
  rw [spreadSq_eq, spreadSq_eq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_assoc, normSqSum_prod]
  ring

theorem normSqSum_add_le (v w : I → ℂ) :
    normSqSum (v + w) ≤ 2 * normSqSum v + 2 * normSqSum w := by
  simp only [normSqSum, mul_sum, ← sum_add_distrib, Pi.add_apply]
  refine sum_le_sum fun i _ ↦ ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v i) (w i)) 2
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

/-- The Cauchy–Schwarz inequality `|⟪v, w⟫|² ≤ ‖v‖² ‖w‖²`. -/
theorem norm_dot_sq_le (v w : I → ℂ) :
    ‖star v ⬝ᵥ w‖ ^ 2 ≤ normSqSum v * normSqSum w := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul, Pi.star_apply, norm_star]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i ↦ ‖v i‖) fun i ↦ ‖w i‖

/-- `Re ⟪v, B Bᴴ v⟫ = ‖Bᴴ v‖²`. -/
theorem formRe_gram (B : Matrix I J ℂ) (v : I → ℂ) :
    formRe (B * Bᴴ) v = normSqSum (Bᴴ *ᵥ v) := by
  rw [formRe, ← mulVec_mulVec, dotProduct_mulVec]
  have h := normSqSum_eq (Bᴴ *ᵥ v)
  rw [star_mulVec, conjTranspose_conjTranspose] at h
  rw [h, Complex.ofReal_re]

/-- `Re ⟪v, (A - x) v⟫ = Re ⟪v, A v⟫ - x ‖v‖²` for real `x`. -/
theorem formRe_shift [DecidableEq I] (A : Matrix I I ℂ) (v : I → ℂ) (x : ℝ) :
    formRe (A - (x : ℂ) • 1) v = formRe A v - x * normSqSum v := by
  rw [formRe, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, normSqSum_eq, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem formRe_add (A B : Matrix I I ℂ) (v : I → ℂ) :
    formRe (A + B) v = formRe A v + formRe B v := by
  rw [formRe, add_mulVec, dotProduct_add, Complex.add_re]
  rfl

/-- If `c ≥ 0` and `‖B (Bᴴ v)‖² ≤ c ‖Bᴴ v‖²`, then `‖Bᴴ v‖² ≤ c ‖v‖²`. -/
theorem normSqSum_adjoint_le {B : Matrix I J ℂ} {c : ℝ} {v : I → ℂ}
    (hc : 0 ≤ c) (h : normSqSum (B *ᵥ Bᴴ *ᵥ v) ≤ c * normSqSum (Bᴴ *ᵥ v)) :
    normSqSum (Bᴴ *ᵥ v) ≤ c * normSqSum v := by
  have h1 := (norm_dot_sq_le v (B *ᵥ Bᴴ *ᵥ v)).trans
    (mul_le_mul_of_nonneg_left h (normSqSum_nonneg v))
  have h2 := normSqSum_eq (Bᴴ *ᵥ v)
  rw [star_mulVec, conjTranspose_conjTranspose] at h2
  rw [dotProduct_mulVec, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  rcases (normSqSum_nonneg (Bᴴ *ᵥ v)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hc (normSqSum_nonneg _)
  exact le_of_mul_le_mul_right (by linarith) h0

theorem formRe_sub (A B : Matrix I I ℂ) (v : I → ℂ) :
    formRe (A - B) v = formRe A v - formRe B v := by
  rw [formRe, sub_mulVec, dotProduct_sub, Complex.sub_re]
  rfl

theorem formRe_scalar [DecidableEq I] (c : ℝ) (v : I → ℂ) :
    formRe ((c : ℂ) • 1) v = c * normSqSum v := by
  rw [formRe, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    normSqSum_eq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Let `A` be Hermitian with `A 1 = 0` for the constant vector `1`, and suppose
`c ‖v‖² ≤ Re ⟪v, A v⟫` for all `v` with `∑ i, v i = 0`. Then
`c ∑ i, ∑ j, |v i - v j|² ≤ 2 |I| Re ⟪v, A v⟫` for all `v`. -/
theorem spreadSq_le_of_zero_mode {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (hone : A *ᵥ (fun _ ↦ (1 : ℂ)) = 0) {c : ℝ}
    (h : ∀ v : I → ℂ, ∑ i, v i = 0 → c * normSqSum v ≤ formRe A v) (v : I → ℂ) :
    c * spreadSq v ≤ 2 * Fintype.card I * formRe A v := by
  cases isEmpty_or_nonempty I
  · simp [spreadSq]
  let m : ℂ := (∑ i, v i) / Fintype.card I
  let u : I → ℂ := m • fun _ ↦ (1 : ℂ)
  have hu : A *ᵥ u = 0 := by rw [show u = _ from rfl, mulVec_smul, hone, smul_zero]
  have hsum : ∑ i, (v - u) i = 0 := by
    have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Pi.sub_apply, u, Pi.smul_apply, smul_eq_mul, mul_one, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, m, mul_div_cancel₀ _ hn, sub_self]
  have h1 : formRe A (v - u) = formRe A v := by
    have h2 := (hA.star_dotProduct_mulVec_comm v u).symm
    rw [hu, dotProduct_zero, star_zero] at h2
    rw [formRe, mulVec_sub, hu, sub_zero, star_sub, sub_dotProduct, h2, sub_zero]
    rfl
  have h2 : spreadSq v = spreadSq (v - u) := by
    simp only [spreadSq, Pi.sub_apply, u, Pi.smul_apply, sub_sub_sub_cancel_right]
  have h3 := h _ hsum
  rw [h1] at h3
  rw [h2, spreadSq_eq, hsum, norm_zero, zero_pow two_ne_zero, sub_zero]
  have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * (Fintype.card I : ℝ))
  linarith

end ManyBody

end
