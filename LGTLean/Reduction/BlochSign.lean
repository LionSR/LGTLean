/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Bloch matrices and changes of sign of the internal indices

For a real function `s` on `Q` and a matrix `A` on `Q`, `signedMatrix s A` has the entries
`s i s j A i j`. If `s i = ±1`, this is the conjugation by the diagonal matrix of `s`: it preserves
the characteristic polynomial and Hermiticity and commutes with the subtraction of a scalar. Applied
to a hopping matrix on `(ℤ/L)^D × Q`, with the same sign on all translates, it commutes with the
formation of the Bloch matrices.

## Main definitions

* `LGT.signedMatrix`.

## Main results

* `LGT.blochMatrix_signedMatrix`, `LGT.charpoly_signedMatrix`.
-/

open Matrix

noncomputable section

namespace LGT

variable {Q : Type*}

/-- The matrix with the entries `s i s j A i j`. -/
def signedMatrix (s : Q → ℝ) (A : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  .of fun i j ↦ ((s i * s j : ℝ) : ℂ) * A i j

theorem signedMatrix_apply (s : Q → ℝ) (A : Matrix Q Q ℂ) (i j : Q) :
    signedMatrix s A i j = ((s i * s j : ℝ) : ℂ) * A i j := rfl

theorem signedMatrix_const_one (A : Matrix Q Q ℂ) : signedMatrix (fun _ ↦ 1) A = A := by
  ext i j
  simp [signedMatrix_apply]

theorem isHermitian_signedMatrix (s : Q → ℝ) {A : Matrix Q Q ℂ} (h : A.IsHermitian) :
    (signedMatrix s A).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, signedMatrix_apply, signedMatrix_apply, star_mul', h.apply,
    Complex.star_def, Complex.conj_ofReal, mul_comm (s j)]

/-- For signs `s i = ±1`, the change of signs commutes with the subtraction of a multiple of the
identity. -/
theorem signedMatrix_sub_smul [DecidableEq Q] {s : Q → ℝ} (hs : ∀ i, s i * s i = 1)
    (A : Matrix Q Q ℂ) (z : ℂ) :
    signedMatrix s (A - z • 1) = signedMatrix s A - z • 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [signedMatrix_apply, hs]
  simp [signedMatrix_apply, h]

/-- The Bloch matrix of the hopping matrix with the signs `s` is the Bloch matrix with the signs
`s`. -/
theorem blochMatrix_signedMatrix {D L : ℕ} [NeZero L] (s : Q → ℝ)
    (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (k : Fin D → ℂ) :
    blochMatrix (signedMatrix (fun i ↦ s i.2) t) k = signedMatrix s (blochMatrix t k) := by
  ext i j
  simp only [blochMatrix, signedMatrix_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

variable [Fintype Q] [DecidableEq Q]

/-- The matrix `signedMatrix s A` is the product `diag(s) A diag(s)`. -/
theorem signedMatrix_eq (s : Q → ℝ) (A : Matrix Q Q ℂ) :
    signedMatrix s A =
      diagonal (fun i ↦ (s i : ℂ)) * A * diagonal (fun i ↦ (s i : ℂ)) := by
  ext i j
  rw [signedMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.ofReal_mul]
  ring

/-- For signs `s i = ±1`, the change of signs preserves the characteristic polynomial. -/
theorem charpoly_signedMatrix {s : Q → ℝ} (hs : ∀ i, s i * s i = 1) (A : Matrix Q Q ℂ) :
    (signedMatrix s A).charpoly = A.charpoly := by
  rw [signedMatrix_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    diagonal_mul_diagonal]
  simp only [← Complex.ofReal_mul, hs, Complex.ofReal_one, diagonal_one, Matrix.one_mul]

omit [Fintype Q] [DecidableEq Q] in
theorem continuous_signedMatrix (s : Q → ℝ) :
    Continuous (signedMatrix s : Matrix Q Q ℂ → Matrix Q Q ℂ) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [signedMatrix_apply]
  fun_prop

end LGT
