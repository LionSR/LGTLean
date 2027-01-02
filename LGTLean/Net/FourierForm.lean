/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms

/-!
# Fourier forms measured relative to the constant state

The phases need only have modulus one. A real kernel with a
Hermitian zero-momentum matrix and a constant rest eigenvector
gives an exact identity in squared differences. All conclusions
hold for signed kernels. This linear algebra belongs in QICLean.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

section Identity

variable {A Q : Type*} [Fintype A] [Fintype Q]

private theorem norm_sub_mul_sq (x y w : ℂ) (hw : ‖w‖ = 1) :
    ‖x - w * y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (starRingEnd ℂ x * (w * y)).re := by
  have h1 : ‖w * y‖ ^ 2 = ‖y‖ ^ 2 := by rw [norm_mul, hw, one_mul]
  rw [← h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **The quadratic form of a hopping matrix with constant sums.** -/
theorem re_form_eq_sub {τ : A → Q → Q → ℝ} {e : ℝ} (hrow : ∀ q, ∑ z, ∑ q', τ z q q' = e)
    (hcol : ∀ q', ∑ z, ∑ q, τ z q q' = e) {χ : A → ℂ} (hχ : ∀ z, ‖χ z‖ = 1) (v : Q → ℂ) :
    (∑ q, starRingEnd ℂ (v q) * ∑ q', (∑ z, χ z * (τ z q q' : ℂ)) * v q').re =
      e * ∑ q, ‖v q‖ ^ 2 - 1 / 2 * ∑ z, ∑ q, ∑ q', τ z q q' * ‖v q - χ z * v q'‖ ^ 2 := by
  have h1 : ∑ z, ∑ q, ∑ q', τ z q q' * ‖v q - χ z * v q'‖ ^ 2 =
      ∑ z, ∑ q, ∑ q', τ z q q' * ‖v q‖ ^ 2 + ∑ z, ∑ q, ∑ q', τ z q q' * ‖v q'‖ ^ 2 -
        2 * ∑ z, ∑ q, ∑ q', τ z q q' * (starRingEnd ℂ (v q) * (χ z * v q')).re := by
    simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun q' _ ↦ ?_
    rw [norm_sub_mul_sq _ _ _ (hχ z)]
    ring
  have h2 : ∑ z, ∑ q, ∑ q', τ z q q' * ‖v q‖ ^ 2 = e * ∑ q, ‖v q‖ ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← hrow q, sum_mul]
    exact sum_congr rfl fun z _ ↦ (sum_mul _ _ _).symm
  have h3 : ∑ z, ∑ q, ∑ q', τ z q q' * ‖v q'‖ ^ 2 = e * ∑ q, ‖v q‖ ^ 2 := by
    have h4 : ∀ z, ∑ q, ∑ q', τ z q q' * ‖v q'‖ ^ 2 = ∑ q', ∑ q, τ z q q' * ‖v q'‖ ^ 2 :=
      fun z ↦ sum_comm
    simp_rw [h4]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← hcol q, sum_mul]
    exact sum_congr rfl fun z _ ↦ (sum_mul _ _ _).symm
  have h4 : (∑ q, starRingEnd ℂ (v q) * ∑ q', (∑ z, χ z * (τ z q q' : ℂ)) * v q').re =
      ∑ z, ∑ q, ∑ q', τ z q q' * (starRingEnd ℂ (v q) * (χ z * v q')).re := by
    have h5 : ∑ q, starRingEnd ℂ (v q) * ∑ q', (∑ z, χ z * (τ z q q' : ℂ)) * v q' =
        ∑ z, ∑ q, ∑ q', (τ z q q' : ℂ) * (starRingEnd ℂ (v q) * (χ z * v q')) := by
      rw [sum_comm (s := (univ : Finset A))]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [sum_comm (s := (univ : Finset A)), mul_sum]
      refine sum_congr rfl fun q' _ ↦ ?_
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun z _ ↦ by ring
    rw [h5]
    simp_rw [Complex.re_sum, Complex.re_ofReal_mul]
  rw [h4, h1, h2, h3]
  ring

end Identity

variable {Z I : Type*} [Fintype Z] [Fintype I]

/-- The zero-momentum eigenvector supplies both sum conditions in
`re_form_eq_sub`. This version uses matrix data at just two momenta. -/
theorem formRe_fourier {A B : Matrix I I ℂ} {e : ℝ} {χ : Z → ℂ} {τ : Z → I → I → ℝ}
    (hA : A.IsHermitian) (he : A *ᵥ (fun _ ↦ 1) = (e : ℂ) • (fun _ ↦ 1))
    (h0 : ∀ i j, A i j = ∑ z, (τ z i j : ℂ))
    (hχ : ∀ z, ‖χ z‖ = 1) (hB : ∀ i j, B i j = ∑ z, χ z * (τ z i j : ℂ)) (v : I → ℂ) :
    formRe B v = e * normSqSum v -
      1 / 2 * ∑ z, ∑ i, ∑ j, τ z i j * ‖v i - χ z * v j‖ ^ 2 := by
  have hrow (i) : ∑ z, ∑ j, τ z i j = e := by
    rw [sum_comm]
    have h := congrFun he i
    simpa only [mulVec, dotProduct, h0, mul_one, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_sum,
      Complex.ofReal_inj] using h
  have hcol (j) : ∑ z, ∑ i, τ z i j = e := by
    rw [← hrow j, sum_comm, sum_comm (f := fun z i ↦ τ z j i)]
    refine sum_congr rfl fun i _ ↦ ?_
    have h := congrArg Complex.re (hA.apply i j)
    simpa only [Complex.conj_re, h0, Complex.re_sum, Complex.ofReal_re, Complex.star_def]
      using h.symm
  simpa only [formRe, dotProduct, Pi.star_apply, Complex.star_def, mulVec, hB, normSqSum]
    using re_form_eq_sub hrow hcol hχ v

end LGT

end
