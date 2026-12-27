/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TraceLevels

/-!
# Matrix elements in the levels, from the correlation of two times

Let `y_i > 0` and `Z = Σ_i y_i²`. For a complex matrix `B` let `m = Z⁻¹ Σ_i y_i² B_ii`. Then

  `Σ_ij y_i y_j |B_ij - m δ_ij|² = Σ_ij y_i y_j |B_ij|² - Z |m|²`

(`LGT.TraceSpectrum.sum_weight_mul_norm_sub`). For `y_i = e^{t x_i}`, `x_i` the eigenvalues of a
real symmetric matrix `M`, and `B` the matrix elements of an operator `A` in the eigenvectors, the
right-hand side is `Z` times

  `Tr(A e^{tM} A* e^{tM}) / Tr e^{2tM} - Tr(A e^{2tM}) Tr(A* e^{2tM}) / (Tr e^{2tM})²`.

So **if `A` at the time `0` and `A*` at the time `t` are nearly uncorrelated, then `A` is nearly a
multiple of the identity in the levels at the top** (`LGT.TraceSpectrum.weight_mul_norm_sub_le`).
No sector or symmetry is used.

These lemmas mention no gauge theory and belong in QICLean.
-/

open Finset Matrix
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.TraceSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The variance of a matrix** with weights. -/
theorem sum_weight_mul_norm_sub {y : n → ℝ} (B : Matrix n n ℂ) {m : ℂ}
    (hm : ((∑ i, y i ^ 2 : ℝ) : ℂ) * m = ∑ i, ((y i ^ 2 : ℝ) : ℂ) * B i i) :
    ∑ i, ∑ j, y i * y j * ‖B i j - if i = j then m else 0‖ ^ 2 =
      ∑ i, ∑ j, y i * y j * ‖B i j‖ ^ 2 - (∑ i, y i ^ 2) * ‖m‖ ^ 2 := by
  have h1 : ∀ i j, y i * y j * ‖B i j - if i = j then m else 0‖ ^ 2 = y i * y j * ‖B i j‖ ^ 2 +
      if i = j then y i ^ 2 * ‖m‖ ^ 2 - 2 * ((y i ^ 2 : ℝ) * B i i * star m : ℂ).re else 0 :=
    fun i j ↦ by
      split_ifs with h
      · subst h
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_sub, mul_assoc ((y i ^ 2 : ℝ) : ℂ), Complex.re_ofReal_mul]
        simp only [Complex.star_def]
        ring
      · rw [sub_zero, add_zero]
  simp only [h1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_sub_distrib]
  rw [← sum_mul, ← mul_sum, ← Complex.re_sum, ← sum_mul, ← hm, mul_assoc, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

variable {M : Matrix n n ℝ} (hM : M.IsHermitian)

/-- The eigenvectors as a complex matrix. -/
def levelMatrix : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℝ).map ((↑) : ℝ → ℂ)

/-- The matrix elements of an operator in the eigenvectors. -/
def levelElement (A : Matrix n n ℂ) : Matrix n n ℂ := (levelMatrix hM)ᴴ * A * levelMatrix hM

theorem levelElement_apply (A : Matrix n n ℂ) (i j : n) : levelElement hM A i j =
    star (fun x ↦ (levelMatrix hM) x i) ⬝ᵥ (A *ᵥ fun x ↦ levelMatrix hM x j) := by
  rw [levelElement, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

theorem levelMatrix_conj_mul : (levelMatrix hM)ᴴ * levelMatrix hM = 1 := by
  have h1 : star (hM.eigenvectorUnitary : Matrix n n ℝ) * hM.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self _
  have h2 := congrArg (fun B : Matrix n n ℝ ↦ B.map ((↑) : ℝ → ℂ)) h1
  ext i j
  have h3 := congrFun (congrFun h2 i) j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.one_apply, star_apply, star_trivial,
    Complex.ofReal_sum, Complex.ofReal_mul] at h3
  simp only [levelMatrix, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.one_apply, h3]
  split_ifs <;> simp

theorem levelMatrix_mul_conj : levelMatrix hM * (levelMatrix hM)ᴴ = 1 :=
  mul_eq_one_comm.1 (levelMatrix_conj_mul hM)

theorem levelElement_one : levelElement hM 1 = 1 := by
  rw [levelElement, Matrix.mul_one, levelMatrix_conj_mul]

theorem levelElement_conjTranspose (A : Matrix n n ℂ) :
    levelElement hM Aᴴ = (levelElement hM A)ᴴ := by
  simp only [levelElement, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The exponential in the eigenvectors. -/
theorem map_exp_eq (t : ℝ) : (NormedSpace.exp (t • M)).map ((↑) : ℝ → ℂ) =
    levelMatrix hM * diagonal (fun i ↦ (Real.exp (t * hM.eigenvalues i) : ℂ)) *
      (levelMatrix hM)ᴴ := by
  set U : (Matrix n n ℝ)ˣ := Unitary.toUnits hM.eigenvectorUnitary with hU
  have h1 : t • M = U * diagonal (fun i ↦ t * hM.eigenvalues i) * (U⁻¹ : (Matrix n n ℝ)ˣ) := by
    have h2 : M = U * diagonal hM.eigenvalues * (U⁻¹ : (Matrix n n ℝ)ˣ) := hM.spectral_theorem
    have h3 : diagonal (fun i ↦ t * hM.eigenvalues i) = t • diagonal hM.eigenvalues := by
      rw [← diagonal_smul]
      rfl
    conv_lhs => rw [h2]
    rw [h3, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : NormedSpace.exp (fun i ↦ t * hM.eigenvalues i) =
      fun i ↦ Real.exp (t * hM.eigenvalues i) := by
    funext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  have h3 : NormedSpace.exp (t • M) = (hM.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal (fun i ↦ Real.exp (t * hM.eigenvalues i)) *
        star (hM.eigenvectorUnitary : Matrix n n ℝ) := by
    rw [h1, Matrix.exp_units_conj, Matrix.exp_diagonal, h2]
    rfl
  rw [h3]
  ext i j
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, mul_diagonal]
  simp only [star_apply, star_trivial, conjTranspose_apply, levelMatrix, Matrix.map_apply,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]

/-- The trace of two operators at two times. -/
theorem trace_two_levels (t : ℝ) (A A' : Matrix n n ℂ) :
    (A * (NormedSpace.exp (t • M)).map ((↑) : ℝ → ℂ) *
      (A' * (NormedSpace.exp (t • M)).map ((↑) : ℝ → ℂ))).trace =
    ∑ i, ∑ j, ((Real.exp (t * hM.eigenvalues i) * Real.exp (t * hM.eigenvalues j) : ℝ) : ℂ) *
      (levelElement hM A i j * levelElement hM A' j i) := by
  rw [map_exp_eq hM t]
  set V := levelMatrix hM with hV
  set D : Matrix n n ℂ := diagonal fun i ↦ (Real.exp (t * hM.eigenvalues i) : ℂ) with hD
  have h1 : (A * (V * D * Vᴴ) * (A' * (V * D * Vᴴ))).trace =
      (levelElement hM A * D * (levelElement hM A' * D)).trace := by
    rw [levelElement, levelElement, ← hV]
    calc _ = ((A * V * D * Vᴴ * A' * V * D) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (A * V * D * Vᴴ * A' * V * D)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hD, mul_diagonal, mul_diagonal]
  push_cast
  ring

/-- **Nearly uncorrelated operators act as multiples of the identity** in the levels at the top. -/
theorem weight_mul_norm_sub_le [Nonempty n] {t ε : ℝ} {A : Matrix n n ℂ} {T : Matrix n n ℂ}
    (hT : T = (NormedSpace.exp (t • M)).map ((↑) : ℝ → ℂ))
    (h : ‖(A * T * (Aᴴ * T)).trace / (T * T).trace -
      (A * T * T).trace / (T * T).trace * ((T * (Aᴴ * T)).trace / (T * T).trace)‖ ≤ ε) (i j : n) :
    Real.exp (t * hM.eigenvalues i) * Real.exp (t * hM.eigenvalues j) *
      ‖levelElement hM A i j - if i = j then (A * T * T).trace / (T * T).trace else 0‖ ^ 2 ≤
        (∑ i, Real.exp (t * hM.eigenvalues i) ^ 2) * ε := by
  set y : n → ℝ := fun i ↦ Real.exp (t * hM.eigenvalues i) with hy
  have hy0 : ∀ i, 0 < y i := fun i ↦ Real.exp_pos _
  set Z := ∑ i, y i ^ 2 with hZ
  have hZ0 : 0 < Z := sum_pos (fun i _ ↦ pow_pos (hy0 i) 2) univ_nonempty
  have hZ' : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ0.ne'
  set B := levelElement hM A with hB
  have key : ∀ A₁ A₂ : Matrix n n ℂ, (A₁ * T * (A₂ * T)).trace = ∑ i, ∑ j, ((y i * y j : ℝ) : ℂ) *
      (levelElement hM A₁ i j * levelElement hM A₂ j i) := fun A₁ A₂ ↦ by
    rw [hT, trace_two_levels hM]
  have e1 : (T * T).trace = Z := by
    have h1 := key 1 1
    rw [Matrix.one_mul] at h1
    rw [h1, levelElement_one, hZ, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single i (fun j _ hj ↦ by rw [one_apply_ne hj, mul_zero, mul_zero])
      fun h ↦ (h (mem_univ i)).elim]
    simp [sq]
  have e2 : (A * T * T).trace = ∑ i, ((y i ^ 2 : ℝ) : ℂ) * B i i := by
    have h1 := key A 1
    rw [Matrix.one_mul] at h1
    rw [h1, levelElement_one]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single i (fun j _ hj ↦ by rw [one_apply_ne hj, mul_zero, mul_zero])
      fun h ↦ (h (mem_univ i)).elim]
    simp [sq, hB]
  have e3 : (T * (Aᴴ * T)).trace = star (A * T * T).trace := by
    have h1 := key 1 Aᴴ
    rw [Matrix.one_mul] at h1
    rw [h1, levelElement_one, e2, star_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single i (fun j _ hj ↦ by rw [one_apply_ne hj.symm, zero_mul, mul_zero])
      fun h ↦ (h (mem_univ i)).elim]
    simp [sq, hB, levelElement_conjTranspose]
  have e4 : (A * T * (Aᴴ * T)).trace = ((∑ i, ∑ j, y i * y j * ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [key A Aᴴ]
    push_cast
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [levelElement_conjTranspose, conjTranspose_apply, Complex.star_def, ← hB, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    ring
  set m := (A * T * T).trace / (T * T).trace with hm
  have hm1 : (Z : ℂ) * m = ∑ i, ((y i ^ 2 : ℝ) : ℂ) * B i i := by
    rw [hm, e1, mul_div_cancel₀ _ hZ', e2]
  have h1 := sum_weight_mul_norm_sub (y := y) B hm1
  rw [e3, e4] at h
  have h2 : star (A * T * T).trace / (T * T).trace = star m := by
    rw [hm, star_div₀, e1, Complex.star_def, Complex.conj_ofReal]
  rw [h2, e1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Complex.norm_real] at h
  have h3 := (le_abs_self _).trans h
  rw [sub_le_iff_le_add, div_le_iff₀ hZ0] at h3
  calc _ ≤ ∑ j, y i * y j * ‖B i j - if i = j then m else 0‖ ^ 2 :=
        single_le_sum (f := fun j ↦ y i * y j * ‖B i j - if i = j then m else 0‖ ^ 2)
          (fun j _ ↦ mul_nonneg (mul_nonneg (hy0 i).le (hy0 j).le) (sq_nonneg _)) (mem_univ j)
    _ ≤ ∑ i, ∑ j, y i * y j * ‖B i j - if i = j then m else 0‖ ^ 2 :=
        single_le_sum (f := fun i ↦ ∑ j, y i * y j * ‖B i j - if i = j then m else 0‖ ^ 2)
          (fun i _ ↦ sum_nonneg fun j _ ↦
            mul_nonneg (mul_nonneg (hy0 i).le (hy0 j).le) (sq_nonneg _)) (mem_univ i)
    _ ≤ Z * ε := by rw [h1]; linarith

end LGT.TraceSpectrum

end
