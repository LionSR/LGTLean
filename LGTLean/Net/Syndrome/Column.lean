/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Common eigenvectors and their probabilities

Use columns directly so all probabilities are on the original
finite index type. No enumeration of the possible syndromes is needed.

These finite-system lemmas belong with measurement in QICLean once
the subspace and weight interfaces settle.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

open scoped ComplexOrder

/-- The `i`-th column as a vector. -/
def ket (U : Matrix n n ℂ) (i : n) : ℋ := WithLp.toLp 2 (fun j ↦ U j i)

/-- Diagonal of a state in the chosen basis. -/
def prob (U ρ : Matrix n n ℂ) (i : n) := (Uᴴ * ρ * U) i i |>.re

omit [DecidableEq n] in
theorem prob_nonneg (h : ρ.PosSemidef) (U : Matrix n n ℂ) (i : n) : 0 ≤ prob U ρ i :=
  (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same U).diag_nonneg).1

theorem prob_total (hu : U * Uᴴ = 1) (h : ρ.trace = 1) :
    ∑ i, prob U ρ i = 1 := by
  change ∑ i, ((Uᴴ * ρ * U) i i).re = 1
  rw [← Complex.re_sum]
  change (Uᴴ * ρ * U).trace.re = 1
  rw [trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, h, Complex.one_re]

theorem ket_apply (A U : Matrix n n ℂ) (i : n) :
    toEuclideanLin A (ket U i) = ket (A * U) i := rfl

theorem of_diagonal (hu : Uᴴ * U = 1) (c : n → ℂ) (i : n) :
    toEuclideanLin (U * diagonal c * Uᴴ) (ket U i) = c i • ket U i := by
  rw [ket_apply, Matrix.mul_assoc, hu, Matrix.mul_one]
  ext j
  change (U * diagonal c) j i = c i * U j i
  rw [mul_diagonal, mul_comm]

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
