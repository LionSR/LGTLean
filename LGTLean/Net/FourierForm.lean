/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms

/-!
# The quadratic form of a hopping matrix in terms of differences

Consider a translation-invariant hopping matrix with the real amplitudes `τ z i j` from the internal
state `j` to `i` along the displacement `z`. At the momentum `k` it acts on the internal states by
`B i j = ∑ z, χ z * τ z i j`, where `χ z = e^{ik·z}`; at `k = 0` it is `A i j = ∑ z, τ z i j`. If
every row and every column of `A` has the sum `e`, then

`Re ⟪v, B v⟫ = e ‖v‖² - (1/2) ∑_{z,i,j} τ z i j |v i - χ z v j|²`.

Only `|χ z| = 1` is used, and the amplitudes may have either sign. For nonnegative `τ` the form is
at most `e ‖v‖²`. If `A` is Hermitian and the constant vector is an eigenvector of `A` with the
eigenvalue `e`, both conditions on the sums hold. The notation `ManyBody.formRe B v` stands for
`Re ⟪v, B v⟫` and `ManyBody.normSqSum v` for `‖v‖²`.

## Main results

* `LGT.re_form_eq_sub`: the identity, for given row and column sums.
* `LGT.formRe_fourier`: the identity, for a Hermitian `A` with a constant eigenvector.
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

/-- **The quadratic form of a hopping matrix with constant sums.** Let `∑ z, ∑ q', τ z q q' = e` for
every `q`, `∑ z, ∑ q, τ z q q' = e` for every `q'`, and `|χ z| = 1`. Then the matrix
`∑ z, χ z * τ z q q'` has the quadratic form
`e ∑ q, |v q|² - (1/2) ∑ z, ∑ q, ∑ q', τ z q q' |v q - χ z v q'|²` (real part). -/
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

/-- Let `A i j = ∑ z, τ z i j` be Hermitian with `A 1 = e 1` for the constant vector `1`, and let
`B i j = ∑ z, χ z * τ z i j` with `|χ z| = 1`. Then
`Re ⟪v, B v⟫ = e ‖v‖² - (1/2) ∑ z, ∑ i, ∑ j, τ z i j |v i - χ z v j|²` for all `v`. -/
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
