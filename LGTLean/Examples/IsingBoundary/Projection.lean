/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FreeLimit

/-!
# The evolution in imaginary time projects to the top eigenvector

Let `M` be a real symmetric matrix on functions on a finite set, with an orthonormal eigenbasis
`ψ_j` and eigenvalues `E_j`; `hM.realCoefficient f j = ⟨ψ_j, f⟩`. Let `Λ = E_i` be the largest
eigenvalue.

If `⟨ψ_i, f⟩² ≥ 1` and every other `ψ_j` with `⟨ψ_j, f⟩ ≠ 0` has `E_j ≤ Λ − d`, then for `T ≥ 0` the
vector `v = e^{T M} f` satisfies `‖v‖² ≤ (1 + ‖f‖² e^{−2Td}) ⟨ψ_i, v⟩²`, with a nonzero scalar
product. So the part of `v` orthogonal to `ψ_i` is relatively small for large `T`. The gap is needed
only for the eigenvectors that occur in `f`, for instance those of one symmetry sector.

For matrices with nonnegative entries off the diagonal and a simple largest eigenvalue, the constant
function `f = 1` satisfies the hypothesis: the eigenvector has entries of one sign, so the sum of
their absolute values is at least its norm.

## Main results

* `LGT.Ising.Boundary.uniform_overlap`: the overlap of the constant function with the top
  eigenvector.
* `LGT.Ising.Boundary.exp_norm_bound`: the bound on the norm of `e^{T M} f`.
-/

open Matrix Finset
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.Ising.Boundary

section Spectral

variable {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}

/-- Let `M` be a real symmetric matrix with nonnegative entries off the diagonal and with a simple
largest eigenvalue. The scalar product of the constant function `1` with the normalized top
eigenvector has absolute value at least one. -/
theorem uniform_overlap (hM : M.IsHermitian) (hpos : ∀ i j, i ≠ j → 0 ≤ M i j)
    {i : X} (hi : ∀ j, j ≠ i → hM.eigenvalues j < hM.eigenvalues i) :
    1 ≤ hM.realCoefficient (fun _ ↦ 1) i ^ 2 := by
  let v := hM.eigenfunction i
  have hn : ∑ x, v x ^ 2 = 1 := by
    simpa only [v, sq, ite_true] using hM.sum_eigenfunction_mul i i
  have ha := hM.eq_of_le_energy hi (f := fun x ↦ |v x|) (by
    simp only [sq_abs, v, ← hM.energy_eigenfunction]
    exact Matrix.IsHermitian.energy_le_abs hpos _)
  let c := hM.realCoefficient (fun x ↦ |v x|) i
  have hx x : |v x| = c * v x := ha x
  have hc : c ^ 2 = 1 := by
    have hh := sum_congr (s₁ := univ) rfl fun x _ ↦ congrArg (· ^ 2) (hx x)
    simpa only [sq_abs, mul_pow, ← mul_sum, hn, mul_one] using hh.symm
  have h := sum_sq_le_sq_sum_of_nonneg (s := univ) fun x _ ↦ abs_nonneg (v x)
  simp only [hn, hx, ← mul_sum, mul_pow, hc, one_mul] at h
  simpa only [Matrix.IsHermitian.realCoefficient, mul_one] using h

/-- The coefficient of `e^{T M} f` at the eigenvector `ψ_i` is `e^{T E_i} ⟨ψ_i, f⟩`. -/
theorem exp_coefficient (hM : M.IsHermitian) (T : ℝ) (f : X → ℝ) (i : X) :
    hM.realCoefficient (NormedSpace.exp (T • M) *ᵥ f) i =
      Real.exp (T * hM.eigenvalues i) * hM.realCoefficient f i := by
  have he : (NormedSpace.exp (T • M))ᵀ = NormedSpace.exp (T • M) := by
    ext x y
    rw [transpose_apply, hM.exp_smul_apply, hM.exp_smul_apply]
    exact sum_congr rfl fun _ _ ↦ by rw [mul_comm (hM.eigenfunction _ _)]
  change hM.eigenfunction i ⬝ᵥ (_ *ᵥ f) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, he, exp_action hM, smul_dotProduct]
  rfl

/-- Let `⟨ψ_i, f⟩² ≥ 1`, `T ≥ 0`, and for each `j ≠ i` let `⟨ψ_j, f⟩ = 0` or `E_j ≤ E_i − d`. Then
`v = e^{T M} f` has a nonzero scalar product with `ψ_i`, and `‖v‖² ≤ (1 + ‖f‖² e^{−2Td}) ⟨ψ_i, v⟩²`.
-/
theorem exp_norm_bound (hM : M.IsHermitian) (f : X → ℝ) {i : X} {d T : ℝ}
    (hi : 1 ≤ hM.realCoefficient f i ^ 2) (ht : 0 ≤ T)
    (hg : ∀ j, j ≠ i → hM.realCoefficient f j = 0 ∨
      hM.eigenvalues j ≤ hM.eigenvalues i - d) :
    let v := NormedSpace.exp (T • M) *ᵥ f
    0 < hM.realCoefficient v i ^ 2 ∧
      ∑ x, v x ^ 2 ≤ (1 + (∑ x, f x ^ 2) * Real.exp (-(2 * T * d))) *
        hM.realCoefficient v i ^ 2 := by
  intro v
  have hv (j) : hM.realCoefficient v j ^ 2 =
      Real.exp (2 * T * hM.eigenvalues j) * hM.realCoefficient f j ^ 2 := by
    unfold v
    rw [exp_coefficient, mul_pow, ← Real.exp_natCast_mul]
    push_cast
    rw [mul_assoc]
  have h₀ : 0 < hM.realCoefficient v i ^ 2 := by
    rw [hv]
    exact mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hi)
  refine ⟨h₀, ?_⟩
  let C := Real.exp (-(2 * T * d)) * hM.realCoefficient v i ^ 2
  have hu (j : X) (hj : j ≠ i) : hM.realCoefficient v j ^ 2 ≤ hM.realCoefficient f j ^ 2 * C := by
    rw [hv]
    rcases hg j hj with h | h
    · simp [h]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold C
    rw [hv, ← mul_assoc, ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_right (Real.exp_pos _).le hi)
    linarith only [mul_le_mul_of_nonneg_left h ht]
  rw [hM.sum_sq v, hM.sum_sq f, ← add_sum_erase _ _ (mem_univ i), add_mul, one_mul,
    mul_assoc, sum_mul]
  refine add_le_add le_rfl ?_
  exact (sum_le_sum fun j hj ↦ hu j (ne_of_mem_erase hj)).trans
    (sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
      (mul_nonneg (Real.exp_pos _).le h₀.le))

end Spectral

end LGT.Ising.Boundary
