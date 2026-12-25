/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LinkPotential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential

/-!
# Matrices close to the unitary and to the special unitary group

A matrix `Z` with `‖Z Zᴴ - 1‖ < 1` is `(1 + S) U` with `U` unitary and `S` Hermitian, the
decomposition `eq:Z-W-U` of arXiv:2506.00755v4 with `W = 1 + S`. This file bounds the displacement
`Z - U` to second order in `Z Zᴴ - 1`, and the displacement of `Z` from the special unitary group to
second order in `Z Zᴴ - 1` and `det Z - 1`.
-/

open Matrix
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_unitary {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : ‖U‖ = ‖(1 : Matrix n n ℂ)‖ := by
  simpa using norm_unitary_mul hU 1

/-- The decomposition `Z = (1 + S) U` near the unitary group, `eq:Z-W-U` of arXiv:2506.00755v4. -/
theorem exists_unitary_near {Z : Matrix n n ℂ} (hZ : ‖defect Z‖ < 1) :
    ∃ U S : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Z = (1 + S) * U ∧
      defect Z = S + S + S * S ∧ ‖S‖ ≤ ‖defect Z‖ ∧ Z.det = (‖Z.det‖ : ℂ) * U.det := by
  set H := Z * Zᴴ with hH
  have hHpos : H.PosSemidef := posSemidef_self_mul_conjTranspose Z
  have hHu : IsUnit H := by
    have h : H = 1 - (-defect Z) := by simp [defect, hH]
    rw [h]
    exact (Units.oneSub (-defect Z) (by rwa [norm_neg])).isUnit
  set W := CFC.sqrt H with hW
  have hWpos : W.PosSemidef := (CFC.sqrt_nonneg H).posSemidef
  have hWW : W * W = H := CFC.sqrt_mul_sqrt_self H hHpos.nonneg
  have hWu : IsUnit W.det := by
    have : IsUnit (W.det * W.det) := by
      rw [← det_mul, hWW]; exact (isUnit_iff_isUnit_det _).1 hHu
    exact isUnit_of_mul_isUnit_left this
  have hWh : Wᴴ = W := hWpos.isHermitian
  set S := W - 1 with hS
  have hSh : Sᴴ = S := by simp [hS, hWh]
  set U := W⁻¹ * Z with hUdef
  have hUU : U * Uᴴ = 1 := by
    rw [hUdef, conjTranspose_mul, conjTranspose_nonsing_inv, hWh, Matrix.mul_assoc,
      ← Matrix.mul_assoc Z, ← hH, ← hWW, Matrix.mul_assoc W, Matrix.mul_nonsing_inv _ hWu,
      Matrix.mul_one, Matrix.nonsing_inv_mul _ hWu]
  have hUU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hUU
  have hZU : Z = W * U := by
    rw [hUdef, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
  have hP : defect Z = S + S + S * S := by
    rw [defect, ← hH, ← hWW, hS]; noncomm_ring
  have hP' : defect Z = S * W + S := by
    rw [defect, ← hH, ← hWW, hS]; noncomm_ring
  refine ⟨U, S, hUU', hUU, by rw [hZU, hS]; simp, hP, ?_, ?_⟩
  · have h1 : 0 ≤ inn (S * W) S := by
      have h2 : (S * W * Sᴴ).PosSemidef := hWpos.mul_mul_conjTranspose_same S
      have h3 := (Complex.le_def.1 h2.trace_nonneg).1
      have h4 : inn (S * W) S = (trace (S * W * Sᴴ)).re := by
        rw [inn, conjTranspose_mul, hWh, hSh, trace_mul_comm, Matrix.mul_assoc]
      rw [h4]; exact h3
    have h5 : ‖defect Z‖ ^ 2 = ‖S * W‖ ^ 2 + 2 * inn (S * W) S + ‖S‖ ^ 2 := by
      rw [← inn_self, ← inn_self, ← inn_self, hP', inn_add_right, inn_comm _ (S * W),
        inn_comm _ S, inn_add_right, inn_add_right, inn_comm S (S * W)]
      ring
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    nlinarith [sq_nonneg ‖S * W‖]
  · have hdU : ‖U.det‖ = 1 := by
      have : U.det * star U.det = 1 := by rw [← det_conjTranspose, ← det_mul, hUU, det_one]
      have h2 := congrArg norm this
      rw [norm_mul, norm_star, norm_one] at h2
      nlinarith [norm_nonneg U.det]
    have hdW : W.det = (‖W.det‖ : ℂ) := (Complex.norm_of_nonneg' hWpos.det_nonneg).symm
    have : Z.det = W.det * U.det := by rw [hZU, det_mul]
    rw [this, norm_mul, hdU, mul_one, ← hdW]

/-- The displacement from the unitary group to second order. -/
theorem exists_unitary_second_order {Z : Matrix n n ℂ} (hZ : ‖defect Z‖ < 1) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ‖Z - U‖ ≤ ‖defect Z‖ ∧
      ‖Z - U - (1 / 2 : ℝ) • (defect Z * Z)‖ ≤ 2 * ‖defect Z‖ ^ 2 ∧
      Z.det = (‖Z.det‖ : ℂ) * U.det := by
  obtain ⟨U, S, h1, h2, h3, h4, h5, h6⟩ := exists_unitary_near hZ
  refine ⟨U, h1, h2, ?_, ?_, h6⟩
  · have : Z - U = S * U := by rw [h3]; noncomm_ring
    rw [this, norm_mul_unitary h2]; exact h5
  · have : Z - U - (1 / 2 : ℝ) • (defect Z * Z) =
        ((-(3 / 2) : ℝ) • (S * S) - (1 / 2 : ℝ) • (S * S * S)) * U := by
      rw [h4]
      nth_rw 1 2 [h3]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
        ← Matrix.mul_assoc]
      module
    rw [this, norm_mul_unitary h2]
    have hS0 := norm_nonneg S
    have hS1 : ‖S‖ ≤ 1 := h5.trans hZ.le
    have e1 : ‖S * S‖ ≤ ‖S‖ ^ 2 := by rw [pow_two]; exact norm_mul_le _ _
    have e2 : ‖S * S * S‖ ≤ ‖S‖ ^ 2 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (S * S)])
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : ‖S‖ ^ 2 ≤ ‖defect Z‖ ^ 2 := by gcongr
    linarith

/-- The approximate displacement of `Z` from the special unitary group. -/
def displacement (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℝ) • (defect Z * Z) + (Z.det.im / Fintype.card n) • (Complex.I • Z)

/-- Removal of a phase close to one: if `d = |d| v` with `|v| = 1` is close to `1`, then
`v` is the inverse of an `N`-th power of a phase `z = exp (-i θ)` with `θ` close to `Im d / N`. -/
theorem exists_phase {d v : ℂ} {N : ℕ} (hN : 0 < N) (hv1 : ‖v‖ = 1) (h5 : d = (‖d‖ : ℂ) * v)
    (hd : ‖d - 1‖ ≤ 1 / 4) :
    ∃ (z : ℂ) (θ : ℝ), ‖z‖ = 1 ∧ z ^ N * v = 1 ∧ ‖z - 1‖ ≤ 4 * ‖d - 1‖ ∧
      |θ - d.im / N| ≤ 18 * ‖d - 1‖ ^ 2 ∧ ‖z - 1 + θ * Complex.I‖ ≤ 16 * ‖d - 1‖ ^ 2 := by
  set u := ‖d - 1‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : |‖d‖ - 1| ≤ u := by simpa using abs_norm_sub_norm_le d 1
  have hr' := abs_le.1 hr
  have hdre : 3 / 4 ≤ d.re := by
    have := abs_le.1 (Complex.abs_re_le_norm (d - 1))
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  have hre : d.re = ‖d‖ * v.re := by
    have := congrArg Complex.re h5
    rwa [Complex.re_ofReal_mul] at this
  have him : d.im = ‖d‖ * v.im := by
    have := congrArg Complex.im h5
    rwa [Complex.im_ofReal_mul] at this
  have hdim : |d.im| ≤ u := by
    have := Complex.abs_im_le_norm (d - 1)
    simpa using this
  have hvre : 0 ≤ v.re := by
    by_contra hneg
    have : ‖d‖ * v.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (not_le.1 hneg).le
    linarith
  set a := Complex.arg v with ha
  have ha2 : |a| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hvre
  have hsin : Real.sin a = v.im := by rw [ha, Complex.sin_arg, hv1, div_one]
  have hvim : |v.im| ≤ 2 * u := by
    have h : |d.im| = ‖d‖ * |v.im| := by rw [him, abs_mul, abs_of_nonneg (norm_nonneg _)]
    nlinarith [abs_nonneg v.im]
  have haa : |a| ≤ 4 * u := by
    have h := Real.mul_abs_le_abs_sin ha2
    rw [hsin, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h
    nlinarith [Real.pi_le_four, abs_nonneg v.im]
  have ha1 : |a| ≤ 1 := haa.trans (by linarith)
  have hexpv : Complex.exp (a * Complex.I) = v := by
    have := Complex.norm_mul_exp_arg_mul_I v
    rwa [hv1, Complex.ofReal_one, one_mul] at this
  have hasin : |a - v.im| ≤ a ^ 2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x := a * Complex.I) (by simpa using ha1)
    rw [hexpv] at h
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [abs_sub_comm]
    simpa using h'
  have haq : |a - d.im| ≤ 18 * u ^ 2 := by
    have e1 : a - d.im = (a - v.im) + v.im * (1 - ‖d‖) := by rw [him]; ring
    have e2 : |v.im * (1 - ‖d‖)| ≤ 2 * u * u := by
      rw [abs_mul]
      exact mul_le_mul hvim (by rwa [abs_sub_comm]) (abs_nonneg _) (by linarith)
    have e3 : a ^ 2 ≤ 16 * u ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg a]
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith
  set θ : ℝ := a / N with hθ
  have hθa : |θ| ≤ |a| := by
    rw [hθ, abs_div, abs_of_pos (by linarith : (0 : ℝ) < N)]
    exact div_le_self (abs_nonneg _) hN1
  refine ⟨Complex.exp (((-θ : ℝ) : ℂ) * Complex.I), θ, Complex.norm_exp_ofReal_mul_I _,
    ?_, ?_, ?_, ?_⟩
  · rw [← hexpv, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    have : (N : ℂ) * (((-θ : ℝ) : ℂ) * Complex.I) + a * Complex.I = 0 := by
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [hθ]
      push_cast
      field_simp
      ring
    rw [this, Complex.exp_zero]
  · have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -θ)
    rw [mul_comm, Real.norm_eq_abs, abs_neg] at this
    exact this.trans (hθa.trans haa)
  · rw [hθ, ← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < N)]
    exact (div_le_self (abs_nonneg _) hN1).trans haq
  · have h := Complex.norm_exp_sub_one_sub_id_le (x := ((-θ : ℝ) : ℂ) * Complex.I) (by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      exact hθa.trans ha1)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    have e : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - 1 + θ * Complex.I =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - 1 - ((-θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e]
    refine h.trans ?_
    rw [neg_sq, ← sq_abs]
    nlinarith [abs_nonneg θ, hθa.trans haa]

theorem norm_I_smul (A : Matrix n n ℂ) : ‖Complex.I • A‖ = ‖A‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

theorem displacement_decomposition {E : Type*} [AddCommGroup E] [Module ℂ E] (Z U P : E)
    (z θ q : ℂ) :
    Z - z • U - (P + q • (Complex.I • Z)) =
      (Z - U - P) - (z - 1 + θ * Complex.I) • U + (θ - q) • (Complex.I • U)
        - q • (Complex.I • (Z - U)) := by
  module

/-- The displacement from the special unitary group to second order. -/
theorem exists_specialUnitary_second_order [Nonempty n] {Z : Matrix n n ℂ}
    (hZ : ‖defect Z‖ < 1) (hd : ‖Z.det - 1‖ ≤ 1 / 4) :
    ∃ k ∈ specialUnitaryGroup n ℂ,
      ‖Z - k‖ ≤ ‖defect Z‖ + 4 * ‖Z.det - 1‖ * ‖(1 : Matrix n n ℂ)‖ ∧
      ‖Z - k - displacement Z‖ ≤ 2 * ‖defect Z‖ ^ 2 +
        34 * ‖Z.det - 1‖ ^ 2 * ‖(1 : Matrix n n ℂ)‖ + ‖Z.det - 1‖ * ‖defect Z‖ := by
  obtain ⟨U, h1, h2, h3, h4, h5⟩ := exists_unitary_second_order hZ
  have hv1 : ‖U.det‖ = 1 := by
    have : U.det * star U.det = 1 := by rw [← det_conjTranspose, ← det_mul, h2, det_one]
    have h := congrArg norm this
    rw [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg U.det]
  obtain ⟨z, θ, z1, z2, z3, z4, z5⟩ := exists_phase (Fintype.card_pos (α := n)) hv1 h5 hd
  have hUn : ‖U‖ = ‖(1 : Matrix n n ℂ)‖ := norm_unitary h1
  have he0 : 0 ≤ ‖(1 : Matrix n n ℂ)‖ := norm_nonneg _
  refine ⟨z • U, ?_, ?_, ?_⟩
  · rw [mem_specialUnitaryGroup_iff]
    refine ⟨?_, by rw [det_smul]; exact z2⟩
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, h2, smul_smul]
    have : z * star z = 1 := by
      have h : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h, z1]; simp
    rw [this, one_smul]
  · have : Z - z • U = (Z - U) - (z - 1) • U := by rw [sub_smul, one_smul]; abel
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add h3 ?_)
    rw [norm_smul, hUn]
    gcongr
  · have hq : (Z.det.im / Fintype.card n) • (Complex.I • Z) =
        ((Z.det.im / Fintype.card n : ℝ) : ℂ) • (Complex.I • Z) := rfl
    rw [displacement, hq, displacement_decomposition Z U _ z θ, ← Complex.ofReal_sub]
    have b1 : ‖(z - 1 + θ * Complex.I) • U‖ ≤ 16 * ‖Z.det - 1‖ ^ 2 * ‖(1 : Matrix n n ℂ)‖ := by
      rw [norm_smul, hUn]; gcongr
    have b2 : ‖((θ - Z.det.im / Fintype.card n : ℝ) : ℂ) • (Complex.I • U)‖ ≤
        18 * ‖Z.det - 1‖ ^ 2 * ‖(1 : Matrix n n ℂ)‖ := by
      rw [norm_smul, norm_I_smul, hUn, Complex.norm_real, Real.norm_eq_abs]; gcongr
    have b3 : ‖((Z.det.im / Fintype.card n : ℝ) : ℂ) • (Complex.I • (Z - U))‖ ≤
        ‖Z.det - 1‖ * ‖defect Z‖ := by
      rw [norm_smul, norm_I_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      gcongr
      have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
      refine (div_le_self (abs_nonneg _) hN1).trans ?_
      simpa using Complex.abs_im_le_norm (Z.det - 1)
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
      le_rfl).trans ?_
    linarith

end LGT.Orbifold
