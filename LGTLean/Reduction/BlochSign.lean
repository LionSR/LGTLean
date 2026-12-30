/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Changes of sign in a Bloch matrix

One can take the same sign on every translate of an internal state.
The change of basis then commutes with the Bloch sum and with
subtraction of the vacuum energy. These facts allow estimates on a
constant trial vector to be applied to a polarization of mixed signs.
-/

open Matrix

noncomputable section

namespace LGT

variable {Q : Type*}

/-- Multiply row and column `i` by the same real factor `s i`. -/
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

theorem signedMatrix_sub_smul [DecidableEq Q] {s : Q → ℝ} (hs : ∀ i, s i * s i = 1)
    (A : Matrix Q Q ℂ) (z : ℂ) :
    signedMatrix s (A - z • 1) = signedMatrix s A - z • 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [signedMatrix_apply, hs]
  simp [signedMatrix_apply, h]

theorem blochMatrix_signedMatrix {D L : ℕ} [NeZero L] (s : Q → ℝ)
    (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (k : Fin D → ℂ) :
    blochMatrix (signedMatrix (fun i ↦ s i.2) t) k = signedMatrix s (blochMatrix t k) := by
  ext i j
  simp only [blochMatrix, signedMatrix_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

variable [Fintype Q] [DecidableEq Q]

theorem signedMatrix_eq (s : Q → ℝ) (A : Matrix Q Q ℂ) :
    signedMatrix s A =
      diagonal (fun i ↦ (s i : ℂ)) * A * diagonal (fun i ↦ (s i : ℂ)) := by
  ext i j
  rw [signedMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.ofReal_mul]
  ring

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
