/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Outcome probabilities in an orthonormal basis of columns

Let `U` be a square complex matrix indexed by a finite type `n` and let `ρ` be a matrix of the
same size, thought of as a density matrix. The columns `u_i` of `U` are the vectors `ket U i`.
When `U` is unitary they form an orthonormal basis, and the number

    prob U ρ i = Re (Uᴴ ρ U) i i = Re ⟨u_i, ρ u_i⟩

is the probability of finding the state `ρ` in `u_i`.

For `ρ` positive semidefinite these numbers are nonnegative, and for `U Uᴴ = 1` and `tr ρ = 1`
they add up to one. If every column is an eigenvector of `A`, with real eigenvalue `c i`, then
`Re tr (A ρ) = ∑ i, c i * prob U ρ i`. The basis is indexed by the original type `n`, so no
enumeration of eigenvalues is needed.

## Main definitions

* `ManyBody.Syndrome.ket`: the `i`-th column of `U` as a vector of `EuclideanSpace ℂ n`.
* `ManyBody.Syndrome.prob`: the real part of the `i`-th diagonal entry of `Uᴴ ρ U`.

## Main results

* `ManyBody.Syndrome.prob_nonneg`, `ManyBody.Syndrome.prob_total`: the numbers `prob U ρ i` form a
  probability distribution.
* `ManyBody.Syndrome.trace_eq`: the expectation of an operator that is diagonal in the basis.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

open scoped ComplexOrder

/-- The `i`-th column of `U`, as a vector of the Euclidean space `ℂⁿ`. -/
def ket (U : Matrix n n ℂ) (i : n) : ℋ := WithLp.toLp 2 (fun j ↦ U j i)

/-- The real part of the diagonal entry `(Uᴴ ρ U) i i`. For `U` unitary and `ρ` a density matrix
this is the probability of the `i`-th column of `U` in the state `ρ`. -/
def prob (U ρ : Matrix n n ℂ) (i : n) := (Uᴴ * ρ * U) i i |>.re

omit [DecidableEq n] in
/-- For `ρ` positive semidefinite the numbers `prob U ρ i` are nonnegative, for every matrix `U`. -/
theorem prob_nonneg (h : ρ.PosSemidef) (U : Matrix n n ℂ) (i : n) : 0 ≤ prob U ρ i :=
  (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same U).diag_nonneg).1

/-- If `U Uᴴ = 1` and `tr ρ = 1`, then `∑ i, prob U ρ i = 1`. -/
theorem prob_total (hu : U * Uᴴ = 1) (h : ρ.trace = 1) :
    ∑ i, prob U ρ i = 1 := by
  change ∑ i, ((Uᴴ * ρ * U) i i).re = 1
  rw [← Complex.re_sum]
  change (Uᴴ * ρ * U).trace.re = 1
  rw [trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, h, Complex.one_re]

/-- Applying `A` to the `i`-th column of `U` gives the `i`-th column of `A U`. -/
theorem ket_apply (A U : Matrix n n ℂ) (i : n) :
    toEuclideanLin A (ket U i) = ket (A * U) i := rfl

/-- If `Uᴴ U = 1`, the `i`-th column of `U` is an eigenvector of `U diag(c) Uᴴ` with eigenvalue
`c i`. -/
theorem of_diagonal (hu : Uᴴ * U = 1) (c : n → ℂ) (i : n) :
    toEuclideanLin (U * diagonal c * Uᴴ) (ket U i) = c i • ket U i := by
  rw [ket_apply, Matrix.mul_assoc, hu, Matrix.mul_one]
  ext j
  change (U * diagonal c) j i = c i * U j i
  rw [mul_diagonal, mul_comm]

/-- Let `U Uᴴ = 1`, and let every column of `U` be an eigenvector of `A`, with real eigenvalue
`c i`. Then `Re tr (A ρ) = ∑ i, c i * prob U ρ i` for every matrix `ρ`. -/
theorem trace_eq (hu : U * Uᴴ = 1) (ρ : Matrix n n ℂ) {c : n → ℝ}
    (he : ∀ i, toEuclideanLin A (ket U i) = (c i : ℂ) • ket U i) :
    (A * ρ).trace.re = ∑ i, c i * prob U ρ i := by
  have he' : A * U = U * diagonal (fun i ↦ (c i : ℂ)) := by
    ext j i
    have h := he i
    rw [ket_apply] at h
    rw [mul_diagonal, mul_comm]
    exact congrArg (fun v : ℋ ↦ v j) h
  have ha : A = U * diagonal (fun i ↦ (c i : ℂ)) * Uᴴ := by
    rw [← he', Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [ha, Matrix.mul_assoc, Matrix.mul_assoc U,
    trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc Uᴴ, Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [diag_apply, diagonal_mul, prob, Matrix.mul_assoc]

end ManyBody.Syndrome

end
