/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.FrobeniusHilbert
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# The Hilbert–Schmidt norm next to the operator norm

For a square complex matrix `A` let `hs A = (∑ i j, |A i j|²)^(1/2)` be its Hilbert–Schmidt
(Frobenius) norm, while `‖A‖` denotes the operator norm on Euclidean space. Mathlib provides both
as norm instances on the same type, so the first is given a name of its own here.

The mixed inequality is `hs (A B) ≤ ‖A‖ hs B`. Multiplication by a unitary on either side
preserves `hs`, and an orthogonal projection `P` splits it:

    hs (P A)² + hs ((1 - P) A)² = hs A².

If the columns of `A` are an orthonormal basis of a subspace `W`, then `hs (P A)²` is the sum over
the basis of the probabilities that the measurement `P` succeeds. This is how the norm is used in
the other files of this directory, to treat all vectors of a subspace at once.

## Main definitions

* `ManyBody.Crossing.hs`: the Hilbert–Schmidt norm.

## Main results

* `ManyBody.Crossing.hs_mul_le`, `ManyBody.Crossing.hs_unitary_mul`,
  `ManyBody.Crossing.hs_mul_unitary`, `ManyBody.Crossing.hs_pythagoras`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {n : Type*} [Fintype n]

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The Hilbert–Schmidt (Frobenius) norm `(∑ i j, |A i j|²)^(1/2)` of a square matrix. -/
def hs (A : Matrix n n ℂ) : ℝ := ‖A‖

theorem hs_nonneg (A : Matrix n n ℂ) : 0 ≤ hs A := norm_nonneg _

theorem hs_zero : hs (0 : Matrix n n ℂ) = 0 := norm_zero

theorem hs_add (A B : Matrix n n ℂ) : hs (A + B) ≤ hs A + hs B := norm_add_le _ _

theorem hs_triangle (A B C : Matrix n n ℂ) : hs (A - C) ≤ hs (A - B) + hs (B - C) :=
  (congrArg hs (sub_add_sub_cancel A B C)).symm.trans_le (hs_add _ _)

theorem hs_sub_rev (A B : Matrix n n ℂ) : hs (A - B) = hs (B - A) := norm_sub_rev _ _

theorem hs_smul (c : ℂ) (A : Matrix n n ℂ) : hs (c • A) = ‖c‖ * hs A := norm_smul c A

theorem hs_sq (A : Matrix n n ℂ) : hs A ^ 2 = frobeniusNormSq A := rfl

/-- `hs A² = Re Tr (A A*)`. -/
theorem hs_sq_trace (A : Matrix n n ℂ) : hs A ^ 2 = (A * star A).trace.re :=
  frobeniusNormSq_eq_re_trace_mul_conjTranspose _

end Frobenius

variable [DecidableEq n] {P U A : Matrix n n ℂ} {a : ℝ}

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
theorem op_le_hs (A : Matrix n n ℂ) : ‖A‖ ≤ hs A := l2_opNorm_le_frobenius_norm _

/-- `hs (A B) ≤ ‖A‖ hs B`, with the operator norm of the left factor. -/
theorem hs_mul_le (A B : Matrix n n ℂ) : hs (A * B) ≤ ‖A‖ * hs B := by
  refine (sq_le_sq₀ (hs_nonneg _) (mul_nonneg (norm_nonneg _) (hs_nonneg _))).1 ?_
  rw [mul_pow, hs_sq, hs_sq, frobeniusNormSq_eq_sum_norm_sq, frobeniusNormSq_eq_sum_norm_sq,
    sum_comm, sum_comm (f := fun i j ↦ ‖B i j‖ ^ 2), mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (A.l2_opNorm_mulVec (WithLp.toLp 2 (B.col j))) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  exact h

theorem hs_mul_of_le (h : ‖A‖ ≤ a) (B : Matrix n n ℂ) : hs (A * B) ≤ a * hs B :=
  (hs_mul_le A B).trans (mul_le_mul_of_nonneg_right h (hs_nonneg _))

/-- Left multiplication by a matrix of operator norm at most one does not increase `hs`. -/
theorem hs_contract (h : ‖A‖ ≤ 1) (B : Matrix n n ℂ) : hs (A * B) ≤ hs B := by
  simpa only [one_mul] using hs_mul_of_le h B

/-- Left multiplication by a unitary matrix preserves `hs`. -/
theorem hs_unitary_mul (hU : U ∈ unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    hs (U * A) = hs A :=
  (sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _)).1 (frobeniusNormSq_unitary_mul _ _ hU)

/-- Right multiplication by a unitary matrix preserves `hs`. -/
theorem hs_mul_unitary (hU : U ∈ unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    hs (A * U) = hs A :=
  (sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _)).1 (frobeniusNormSq_mul_unitary _ _ hU)

omit [DecidableEq n] in
/-- `hs (P A)² = Re Tr (P A A*)` for an orthogonal projection `P`. -/
theorem hs_project_sq (hP : IsStarProjection P) (A : Matrix n n ℂ) :
    hs (P * A) ^ 2 = (P * (A * star A)).trace.re := by
  rw [hs_sq_trace, star_mul, hP.isSelfAdjoint.star_eq, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.isIdempotentElem.eq, Matrix.mul_assoc]

/-- `hs (P A)² + hs ((1 - P) A)² = hs A²` for an orthogonal projection `P`. -/
theorem hs_pythagoras (hP : IsStarProjection P) (A : Matrix n n ℂ) :
    hs (P * A) ^ 2 + hs ((1 - P) * A) ^ 2 = hs A ^ 2 := by
  rw [hs_project_sq hP, hs_project_sq hP.one_sub, hs_sq_trace, ← Complex.add_re,
    ← trace_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

end ManyBody.Crossing

end
