/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SimpleTopEigenvalue
import LGTLean.Net.TraceLevels

/-!
# Matrix elements between levels from traces at two times

`M` is a real symmetric matrix with the eigenvalues `x_i` and the eigenfunctions `f_i`, and `O` is a
real matrix with the elements `O_{ij} = ⟨f_i, O f_j⟩`.

* `Matrix.IsHermitian.sum_sq_element`: `Σ_{ij} e^{u (x_i + x_j)} (O_{ij} - c δ_{ij})²` is
  `Tr(O e^{uM} Oᵀ e^{uM}) - 2 c Tr(O e^{2uM}) + c² Tr(e^{2uM})`.
* `Matrix.IsHermitian.sq_element_le`: so if the correlation of `O` and `Oᵀ` at two times nearly
  factorizes, **`O` is nearly a multiple of the identity on the levels at the top**.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix
open scoped Matrix.Norms.Operator

noncomputable section

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (hM : M.IsHermitian)

/-- The matrix element of `O` between two eigenfunctions of `M`. -/
def element (O : Matrix n n ℝ) (i j : n) : ℝ :=
  ∑ U, hM.eigenfunction i U * (O *ᵥ hM.eigenfunction j) U

theorem element_eq (O : Matrix n n ℝ) (i j : n) : hM.element O i j =
    (star (hM.eigenvectorUnitary : Matrix n n ℝ) * O * (hM.eigenvectorUnitary : Matrix n n ℝ))
      i j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [star_apply, star_trivial]
  rfl

theorem exp_smul_eq_conj (u : ℝ) : NormedSpace.exp (u • M) =
    (hM.eigenvectorUnitary : Matrix n n ℝ) * diagonal (fun i ↦ Real.exp (u * hM.eigenvalues i)) *
      star (hM.eigenvectorUnitary : Matrix n n ℝ) := by
  set U : (Matrix n n ℝ)ˣ := Unitary.toUnits hM.eigenvectorUnitary with hU
  have h1 : M = U * diagonal hM.eigenvalues * (U⁻¹ : (Matrix n n ℝ)ˣ) := hM.spectral_theorem
  have h3 : u • M = U * diagonal (u • hM.eigenvalues) * (U⁻¹ : (Matrix n n ℝ)ˣ) := by
    conv_lhs => rw [h1]
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h3, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have h2 : NormedSpace.exp (u • hM.eigenvalues) = fun i ↦ Real.exp (u * hM.eigenvalues i) := by
    funext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rfl
  rw [h2]
  rfl

/-- **The matrix elements between all levels from traces.** -/
theorem sum_sq_element (O : Matrix n n ℝ) (c u : ℝ) :
    ∑ i, ∑ j, Real.exp (u * hM.eigenvalues i) * Real.exp (u * hM.eigenvalues j) *
      (hM.element O i j - if i = j then c else 0) ^ 2 =
    (O * NormedSpace.exp (u • M) * Oᵀ * NormedSpace.exp (u • M)).trace -
      2 * c * (O * (NormedSpace.exp (u • M) * NormedSpace.exp (u • M))).trace +
        c ^ 2 * (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace := by
  set V := (hM.eigenvectorUnitary : Matrix n n ℝ) with hV
  set D := diagonal fun i ↦ Real.exp (u * hM.eigenvalues i) with hD
  set B := star V * O * V with hB
  have hV' : star V * V = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.property
  have hsV : star V = Vᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hBt : Bᵀ = star V * Oᵀ * V := by
    rw [hB, hsV, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have he : NormedSpace.exp (u • M) = V * D * star V := hM.exp_smul_eq_conj u
  have hcyc : ∀ X : Matrix n n ℝ, (V * X * star V).trace = X.trace := fun X ↦ by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hV', Matrix.mul_one]
  have hee : NormedSpace.exp (u • M) * NormedSpace.exp (u • M) = V * (D * D) * star V := by
    rw [he, show V * D * star V * (V * D * star V) = V * D * (star V * V) * D * star V by
      simp only [Matrix.mul_assoc], hV', Matrix.mul_one, Matrix.mul_assoc V D D]
  have h1 : (O * NormedSpace.exp (u • M) * Oᵀ * NormedSpace.exp (u • M)).trace =
      (B * D * Bᵀ * D).trace := by
    rw [he, hBt, hB, show O * (V * D * star V) * Oᵀ * (V * D * star V) =
      O * V * D * (star V * Oᵀ * V) * D * star V by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : (O * (NormedSpace.exp (u • M) * NormedSpace.exp (u • M))).trace =
      (B * (D * D)).trace := by
    rw [hee, hB, show O * (V * (D * D) * star V) = O * V * (D * D) * star V by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace = (D * D).trace := by
    rw [hee, hcyc]
  rw [h1, h2, h3, trace, trace, trace, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hel : ∀ j, hM.element O i j = B i j := hM.element_eq O i
  simp only [hel, diag_apply]
  rw [hD, mul_diagonal, diagonal_mul_diagonal, mul_diagonal, diagonal_apply_eq, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  set w := fun i ↦ Real.exp (u * hM.eigenvalues i) with hw
  have h4 : ∀ j, w i * w j * (B i j - if i = j then c else 0) ^ 2 =
      B i j * w j * B i j * w i + if i = j then w i * w j * (c ^ 2 - 2 * c * B i j) else 0 :=
    fun j ↦ by split_ifs <;> ring
  rw [sum_congr rfl fun j _ ↦ h4 j, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i),
    ← sum_mul]
  ring

/-- **An operator with a small variance at two times is nearly a multiple of the identity on the
levels at the top.** `y` is the mean of `O`, `v` a bound for the variance, `Λ` the logarithm of the
largest weight, up to constants. -/
theorem sq_element_le [Nonempty n] (O : Matrix n n ℝ) {u Λ a K v : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (hK : ∑ i, Real.exp (u * hM.eigenvalues i - Λ) ^ 2 ≤ K)
    (h : (O * NormedSpace.exp (u • M) * Oᵀ * NormedSpace.exp (u • M)).trace /
        (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace -
      ((O * (NormedSpace.exp (u • M) * NormedSpace.exp (u • M))).trace /
        (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace) ^ 2 ≤ v)
    {i j : n} (hi : a ≤ Real.exp (u * hM.eigenvalues i - Λ))
    (hj : a ≤ Real.exp (u * hM.eigenvalues j - Λ)) :
    (hM.element O i j - if i = j then
      (O * (NormedSpace.exp (u • M) * NormedSpace.exp (u • M))).trace /
        (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace else 0) ^ 2 ≤ K * v / a ^ 2 := by
  set Z := (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace with hZ
  set y := (O * (NormedSpace.exp (u • M) * NormedSpace.exp (u • M))).trace / Z with hy
  have hZe : Z = ∑ i, Real.exp (u * hM.eigenvalues i) ^ 2 := by
    have h1 := hM.sum_sq_element 0 1 u
    have h0 : ∀ i j, hM.element 0 i j = 0 := fun i j ↦ by simp [element]
    simp only [h0, Matrix.zero_mul, trace_zero, mul_zero, sub_zero, zero_sub, neg_sq, one_pow,
      one_mul, zero_add] at h1
    rw [hZ, ← h1]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [ite_pow, sq]
  have hZ0 : 0 < Z := hZe ▸ sum_pos (fun i _ ↦ by positivity) univ_nonempty
  have hl : ∀ i, Real.exp (u * hM.eigenvalues i) =
      Real.exp Λ * Real.exp (u * hM.eigenvalues i - Λ) := fun i ↦ by
    rw [← Real.exp_add, add_sub_cancel]
  have hZK : Z ≤ Real.exp Λ ^ 2 * K := by
    rw [hZe]
    simp only [hl, mul_pow]
    rw [← mul_sum]
    gcongr
  have h1 := hM.sum_sq_element O y u
  have h2 : (O * (NormedSpace.exp (u • M) * NormedSpace.exp (u • M))).trace = y * Z :=
    (div_mul_cancel₀ _ hZ0.ne').symm
  rw [h2, ← hZ] at h1
  have h3 := mul_le_mul_of_nonneg_right h hZ0.le
  rw [sub_mul, div_mul_cancel₀ _ hZ0.ne'] at h3
  have h4 : Real.exp (u * hM.eigenvalues i) * Real.exp (u * hM.eigenvalues j) *
      (hM.element O i j - if i = j then y else 0) ^ 2 ≤ v * Z := by
    refine le_trans ?_ (h1.trans_le (by linarith))
    refine (single_le_sum (f := fun j ↦ Real.exp (u * hM.eigenvalues i) *
      Real.exp (u * hM.eigenvalues j) * (hM.element O i j - if i = j then y else 0) ^ 2)
      (fun j _ ↦ by positivity) (mem_univ j)).trans ?_
    exact single_le_sum (f := fun i ↦ ∑ j, Real.exp (u * hM.eigenvalues i) *
      Real.exp (u * hM.eigenvalues j) * (hM.element O i j - if i = j then y else 0) ^ 2)
      (fun i _ ↦ sum_nonneg fun j _ ↦ by positivity) (mem_univ i)
  rw [hl i, hl j] at h4
  set t := (hM.element O i j - if i = j then y else 0) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hE : 0 < Real.exp Λ ^ 2 := by positivity
  have h5 : Real.exp Λ ^ 2 * (a ^ 2 * t) ≤ Real.exp Λ ^ 2 * (K * v) := by
    calc Real.exp Λ ^ 2 * (a ^ 2 * t) = Real.exp Λ ^ 2 * (a * a * t) := by ring
      _ ≤ Real.exp Λ ^ 2 * (Real.exp (u * hM.eigenvalues i - Λ) *
          Real.exp (u * hM.eigenvalues j - Λ) * t) := by gcongr
      _ = _ := by ring
      _ ≤ v * Z := h4
      _ ≤ v * (Real.exp Λ ^ 2 * K) := by gcongr
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact le_of_mul_le_mul_left h5 hE

end Matrix.IsHermitian

end
