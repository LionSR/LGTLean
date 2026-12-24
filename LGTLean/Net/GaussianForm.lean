/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Complex symmetric matrices with positive definite real part

These are the quadratic forms `x·Ax` for which `exp(-x·Ax)` is a Gaussian. The class contains the
real positive definite matrices, and it is closed under the inverse
(`ManyBody.GaussianSum.IsGaussian.inv`), under relabellings, and under the Schur complement of one
variable (`ManyBody.GaussianSum.IsGaussian.schur`). The inverse form and the determinant are split
into the part of the first variable and that of the Schur complement
(`ManyBody.GaussianSum.dotProduct_inv_option`, `ManyBody.GaussianSum.det_option`).

The file mentions no gauge theory and belongs in QICLean; it serves
`LGTLean.Net.PoissonSummation`.
-/

open Complex Matrix

noncomputable section

namespace ManyBody

namespace GaussianSum

variable {ι : Type*} [Fintype ι]

/-! ### Complex symmetric matrices with positive definite real part -/

/-- A complex symmetric matrix whose real part is positive definite. -/
structure IsGaussian (A : Matrix ι ι ℂ) : Prop where
  symm : A.IsSymm
  pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ((fun i ↦ (x i : ℂ)) ⬝ᵥ A *ᵥ fun i ↦ (x i : ℂ)).re

theorem IsGaussian.of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    IsGaussian (A.map ((↑) : ℝ → ℂ)) where
  symm := by
    ext i j
    simpa using congrArg ((↑) : ℝ → ℂ) (hA.1.apply i j)
  pos x hx := by
    have h := hA.dotProduct_mulVec_pos hx
    have h1 : ((fun i ↦ (x i : ℂ)) ⬝ᵥ A.map ((↑) : ℝ → ℂ) *ᵥ fun i ↦ (x i : ℂ)) =
        ((star x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) := by
      simp [dotProduct, mulVec]
    rwa [h1, ofReal_re]

theorem dotProduct_mulVec_comm {A : Matrix ι ι ℂ} (hA : A.IsSymm) (x y : ι → ℂ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

theorem dotProduct_submatrix_mulVec {κ : Type*} [Fintype κ] (e : κ ≃ ι) (B : Matrix ι ι ℂ)
    (x y : ι → ℂ) : (x ∘ e) ⬝ᵥ B.submatrix e e *ᵥ (y ∘ e) = x ⬝ᵥ B *ᵥ y := by
  rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id,
    comp_equiv_dotProduct_comp_equiv]

namespace IsGaussian

variable {A : Matrix ι ι ℂ} (hA : IsGaussian A)

include hA

theorem re_star_pos {y : ι → ℂ} (hy : y ≠ 0) : 0 < (star y ⬝ᵥ A *ᵥ y).re := by
  have h0 : ∀ x : ι → ℝ, 0 ≤ ((fun i ↦ (x i : ℂ)) ⬝ᵥ A *ᵥ fun i ↦ (x i : ℂ)).re := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [dotProduct]
    · exact (hA.pos x hx).le
  set u : ι → ℂ := fun i ↦ ((y i).re : ℂ) with hu
  set v : ι → ℂ := fun i ↦ ((y i).im : ℂ) with hv
  have h1 : y = u + I • v := by ext i; simp [hu, hv, mul_comm I]
  have h2 : star y = u - I • v := by
    ext i
    apply Complex.ext <;> simp [hu, hv]
  have h3 : star y ⬝ᵥ A *ᵥ y = u ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v := by
    rw [h2]
    conv_lhs => rw [h1]
    rw [mulVec_add, mulVec_smul, sub_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_mulVec_comm hA.symm v u]
    simp only [smul_eq_mul]
    linear_combination (-(v ⬝ᵥ A *ᵥ v)) * I_mul_I
  rw [h3, add_re]
  by_cases hr : (fun i ↦ (y i).re) = 0
  · have hi : (fun i ↦ (y i).im) ≠ 0 := fun hi ↦ hy (funext fun i ↦
      Complex.ext (congrFun hr i) (congrFun hi i))
    exact add_pos_of_nonneg_of_pos (h0 _) (hA.pos _ hi)
  · exact add_pos_of_pos_of_nonneg (hA.pos _ hr) (h0 _)

omit hA in
/-- A relabelling of the variables. -/
theorem submatrix (hA : IsGaussian A) {κ : Type*} [Fintype κ] (e : κ ≃ ι) :
    IsGaussian (A.submatrix e e) where
  symm := hA.symm.submatrix e
  pos x hx := by
    have h := hA.pos (x ∘ e.symm) fun h ↦ hx (funext fun i ↦ by simpa using congrFun h (e i))
    rw [← dotProduct_submatrix_mulVec e] at h
    simpa [Function.comp_def] using h

theorem isUnit_det [DecidableEq ι] : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨y, hy, hy1⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  simpa [hy1] using hA.re_star_pos hy

theorem inv [DecidableEq ι] : IsGaussian A⁻¹ where
  symm := by rw [IsSymm, transpose_nonsing_inv, hA.symm.eq]
  pos x hx := by
    set z : ι → ℂ := fun i ↦ (x i : ℂ) with hz
    have h1 : A *ᵥ (A⁻¹ *ᵥ z) = z := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit_det, one_mulVec]
    have h2 : A⁻¹ *ᵥ z ≠ 0 := fun h ↦ hx <| by
      rw [h, mulVec_zero] at h1
      ext i
      simpa [hz] using (congrFun h1 i).symm
    have h3 := hA.re_star_pos h2
    have h4 : star z = z := by ext i; simp [hz]
    have h5 : star (A⁻¹ *ᵥ z) ⬝ᵥ z = star (z ⬝ᵥ A⁻¹ *ᵥ z) := by
      rw [star_dotProduct, h4, dotProduct_comm]
    rwa [h1, h5, Complex.star_def, conj_re] at h3

end IsGaussian

/-! ### Splitting off one variable -/

section Split

variable {A : Matrix (Option ι) (Option ι) ℂ}

/-- The column of the first variable. -/
def column (A : Matrix (Option ι) (Option ι) ℂ) : ι → ℂ := fun i ↦ A (some i) none

/-- The Schur complement of the first variable. -/
def schur (A : Matrix (Option ι) (Option ι) ℂ) : Matrix ι ι ℂ :=
  A.submatrix some some - (A none none)⁻¹ • vecMulVec (column A) (column A)

theorem dotProduct_schur (x y : ι → ℂ) : x ⬝ᵥ schur A *ᵥ y =
    x ⬝ᵥ A.submatrix some some *ᵥ y -
      (A none none)⁻¹ * ((column A ⬝ᵥ x) * (column A ⬝ᵥ y)) := by
  rw [schur, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, dotProduct_comm x (column A)]
  simp

theorem dotProduct_mulVec_option (hA : A.IsSymm) (x : Option ι → ℂ) :
    x ⬝ᵥ A *ᵥ x = A none none * x none ^ 2 + 2 * x none * (column A ⬝ᵥ (x ∘ some)) +
      (x ∘ some) ⬝ᵥ A.submatrix some some *ᵥ (x ∘ some) := by
  have h : ∀ i, A none (some i) = A (some i) none := fun i ↦ hA.apply _ _
  simp only [dotProduct, mulVec, Fintype.sum_option, column, h, submatrix_apply,
    Function.comp_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∀ i, x none * (A (some i) none * x (some i)) =
    x (some i) * (A (some i) none * x none) := fun i ↦ by ring
  have h2 : ∀ i, 2 * x none * (A (some i) none * x (some i)) =
    2 * (x (some i) * (A (some i) none * x none)) := fun i ↦ by ring
  simp only [h1, h2, ← Finset.mul_sum]
  ring

/-- The inverse quadratic form after splitting off the first variable. -/
theorem dotProduct_inv_option [DecidableEq ι] (hA : A.IsSymm) (hu : IsUnit A.det)
    (h0 : A none none ≠ 0) (hS : IsUnit (schur A).det) (x : Option ι → ℂ) :
    x ⬝ᵥ A⁻¹ *ᵥ x = (A none none)⁻¹ * x none ^ 2 +
      (x ∘ some - ((A none none)⁻¹ * x none) • column A) ⬝ᵥ (schur A)⁻¹ *ᵥ
        (x ∘ some - ((A none none)⁻¹ * x none) • column A) := by
  set w := x ∘ some - ((A none none)⁻¹ * x none) • column A with hw
  set y' := (schur A)⁻¹ *ᵥ w with hy'
  let y : Option ι → ℂ := fun o ↦ o.elim ((A none none)⁻¹ * (x none - column A ⬝ᵥ y')) y'
  have h1 : schur A *ᵥ y' = w := by rw [hy', mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec]
  have h : ∀ i, A none (some i) = A (some i) none := fun i ↦ hA.apply _ _
  have h2 : A *ᵥ y = x := by
    ext o
    cases o with
    | none =>
      have h3 : ∑ i, A none (some i) * y (some i) = column A ⬝ᵥ y' := by
        simp only [h]; rfl
      rw [mulVec, dotProduct, Fintype.sum_option, h3]
      simp only [y, Option.elim_none]
      field_simp
      ring
    | some i =>
      have h4 := congrFun h1 i
      rw [schur, sub_mulVec, smul_mulVec, vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply] at h4
      simp only [hw, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h4
      have h5 : (A *ᵥ y) (some i) = A (some i) none * y none +
          (A.submatrix some some *ᵥ y') i := by
        rw [mulVec, dotProduct, Fintype.sum_option]; rfl
      rw [h5]
      simp only [y, Option.elim_none]
      have h6 : column A i = A (some i) none := rfl
      rw [h6] at h4
      linear_combination h4
  have h3 : A⁻¹ *ᵥ x = y := by rw [← h2, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  rw [h3, dotProduct, Fintype.sum_option]
  have h4 : ∑ i, x (some i) * y (some i) = (x ∘ some) ⬝ᵥ y' := rfl
  rw [h4, hw, sub_dotProduct, smul_dotProduct]
  simp only [y, Option.elim_none, smul_eq_mul]
  ring

theorem det_option [DecidableEq ι] (hA : A.IsSymm) (h0 : A none none ≠ 0) :
    A.det = A none none * (schur A).det := by
  have h : ∀ i, A none (some i) = A (some i) none := fun i ↦ hA.apply _ _
  let e := (Equiv.optionEquivSumPUnit.{0} ι).symm
  have h1 : A.submatrix e e = fromBlocks (A.submatrix some some)
      (of fun i (_ : PUnit) ↦ column A i) (of fun (_ : PUnit) i ↦ column A i)
      (diagonal fun _ ↦ A none none) := by
    ext (i | i) (j | j) <;> simp [e, column, h]
  let : Invertible (diagonal fun _ : PUnit ↦ A none none) :=
    ⟨diagonal fun _ ↦ (A none none)⁻¹, by simp [h0], by simp [h0]⟩
  rw [← det_submatrix_equiv_self e, h1, det_fromBlocks₂₂, det_diagonal]
  have h2 : ⅟(diagonal fun _ : PUnit ↦ A none none) = diagonal fun _ ↦ (A none none)⁻¹ := rfl
  rw [h2, Fintype.prod_unique]
  congr 2
  ext i j
  have h3 : ((of fun i (_ : PUnit) ↦ column A i) * diagonal (fun _ ↦ (A none none)⁻¹) *
        of fun (_ : PUnit) i ↦ column A i : Matrix ι ι ℂ) i j =
           (A none none)⁻¹ * (column A i * column A j) := by
    rw [Matrix.mul_apply, Fintype.sum_unique, mul_diagonal, of_apply, of_apply]
    ring
  simp only [schur, Matrix.sub_apply]
  exact congrArg _ h3

theorem IsGaussian.re_none_pos (hA : IsGaussian A) : 0 < (A none none).re := by
  have h := hA.pos (fun o ↦ o.elim 1 0) fun h ↦ one_ne_zero (congrFun h none)
  rw [dotProduct_mulVec_option hA.symm] at h
  have h1 : (fun i ↦ ((Option.elim i 1 0 : ℝ) : ℂ)) ∘ some = (0 : ι → ℂ) := by ext i; simp
  simpa [h1] using h

/-- After the sum over the first variable has been replaced by the dual sum, the exponent still has
a positive definite real part. -/
theorem IsGaussian.re_mixed_pos (hA : IsGaussian A) (l : ℝ) (y : ι → ℝ) (h : l ≠ 0 ∨ y ≠ 0) :
    0 < ((A none none)⁻¹ * (l + I * (column A ⬝ᵥ fun i ↦ (y i : ℂ))) ^ 2 +
      (fun i ↦ (y i : ℂ)) ⬝ᵥ A.submatrix some some *ᵥ fun i ↦ (y i : ℂ)).re := by
  have ha := hA.re_none_pos
  set a := A none none
  have hn : 0 < a.re ^ 2 + a.im ^ 2 := by positivity
  rcases eq_or_ne y 0 with rfl | hy
  · have h1 : (fun i ↦ (((0 : ι → ℝ) i : ℝ) : ℂ)) = 0 := by ext i; simp
    rw [h1, dotProduct_zero, mulVec_zero, dotProduct_zero, mul_zero, add_zero, add_zero,
      ← ofReal_pow, re_mul_ofReal, inv_re, normSq_apply]
    have hl : l ≠ 0 := h.resolve_right (by simp)
    have h2 : 0 < a.re * a.re + a.im * a.im := by nlinarith
    exact mul_pos (div_pos ha h2) (by positivity)
  · set β := column A ⬝ᵥ fun i ↦ (y i : ℂ)
    set d := (fun i ↦ (y i : ℂ)) ⬝ᵥ A.submatrix some some *ᵥ fun i ↦ (y i : ℂ)
    have h1 := hA.pos (fun o ↦ o.elim (-(β.re / a.re)) y) fun h ↦
      hy (funext fun i ↦ congrFun h (some i))
    rw [dotProduct_mulVec_option hA.symm] at h1
    change 0 < (a * ((-(β.re / a.re) : ℝ) : ℂ) ^ 2 +
      2 * ((-(β.re / a.re) : ℝ) : ℂ) * β + d).re at h1
    have h2 : (a * ((-(β.re / a.re) : ℝ) : ℂ) ^ 2 + 2 * ((-(β.re / a.re) : ℝ) : ℂ) * β + d).re =
        d.re - β.re ^ 2 / a.re := by
      rw [add_re, add_re, ← ofReal_pow, re_mul_ofReal, mul_assoc, ← ofReal_ofNat, re_ofReal_mul,
        re_ofReal_mul]
      field_simp
      ring
    have h3 : (a⁻¹ * (l + I * β) ^ 2).re + β.re ^ 2 / a.re =
        ((l - β.im) * a.re + β.re * a.im) ^ 2 / (a.re * (a.re ^ 2 + a.im ^ 2)) := by
      have h4 : (l + I * β) = ⟨l - β.im, β.re⟩ := by apply Complex.ext <;> simp [sub_eq_add_neg]
      rw [h4, mul_re, inv_re, inv_im, normSq_apply, pow_two (⟨_, _⟩ : ℂ), mul_re, mul_im,
        ← pow_two, ← pow_two]
      field_simp
      ring
    have h5 : 0 ≤ ((l - β.im) * a.re + β.re * a.im) ^ 2 / (a.re * (a.re ^ 2 + a.im ^ 2)) := by
      positivity
    rw [h2] at h1
    rw [add_re]
    linarith

theorem IsGaussian.schur (hA : IsGaussian A) : IsGaussian (schur A) where
  symm := by
    ext i j
    simp [GaussianSum.schur, vecMulVec, hA.symm.apply, mul_comm]
  pos y hy := by
    have h := hA.re_mixed_pos 0 y (Or.inr hy)
    rw [dotProduct_schur]
    convert h using 2
    push_cast
    linear_combination (-(A none none)⁻¹ * (column A ⬝ᵥ fun i ↦ (y i : ℂ)) ^ 2) * I_sq

end Split

end GaussianSum

end ManyBody

end
