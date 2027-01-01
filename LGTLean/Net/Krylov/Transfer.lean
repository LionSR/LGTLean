/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Pencil
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Polynomial reduction over the coefficient ring

In the overlap representation write the full recurrence as `N + D * A`.
Here `N` is the shift, `D` selects the end of each chain and `A` stores only
the terminal rows. Block elimination gives the determinant identity without
inverting a matrix or dividing by the spectral parameter.
-/

open Matrix Polynomial Finset
noncomputable section

namespace ManyBody.Krylov

variable {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq κ]

/-- One power in each row. -/
def powers (R : Type*) [CommRing R] (a : ι → κ) (j : ι → ℕ) : Matrix ι κ R[X] :=
  Matrix.of fun i s ↦ if a i = s then X ^ j i else 0

/-- Monic polynomial matrix from the terminal rows, over any coefficient ring. -/
def transfer (a : ι → κ) (j : ι → ℕ) (m : κ → ℕ) (A : Matrix κ ι R) :
    Matrix κ κ R[X] :=
  Matrix.diagonal (fun r ↦ X ^ m r) - A.map C * powers R a j

theorem transfer_apply (a : ι → κ) (j : ι → ℕ) (m : κ → ℕ) (A : Matrix κ ι R) (r s : κ) :
    transfer a j m A r s = (if r = s then X ^ m s else 0) -
      ∑ i, if a i = s then C (A r i) * X ^ j i else 0 := by
  simp only [transfer, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mul_apply,
    Matrix.map_apply, powers, Matrix.of_apply, mul_ite, mul_zero]
  split <;> simp_all

theorem reduced_eq_transfer (a : ι → κ) (j : ι → ℕ) (m : κ → ℕ) (c : κ → ι → ℂ) :
    reduced a j m c = transfer a j m (Matrix.of fun r i ↦ star (c r i)) := by
  ext r s : 1
  rw [transfer_apply]
  rfl

theorem map_transfer {S : Type*} [CommRing S] (f : R →+* S) (a : ι → κ)
    (j : ι → ℕ) (m : κ → ℕ) (A : Matrix κ ι R) :
    (transfer a j m A).map (Polynomial.map f) = transfer a j m (A.map f) := by
  ext r s : 1
  simp only [Matrix.map_apply, transfer_apply, Polynomial.map_sub,
    apply_ite (Polynomial.map f), Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_zero, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]

variable [Fintype κ] [DecidableEq ι]

/-- Schur elimination with an exact rectangular polynomial solution. -/
theorem det_elimination [IsDomain R] (B : Matrix ι ι R) (D F : Matrix ι κ R)
    (A : Matrix κ ι R) (Z : Matrix κ κ R) (hF : B * F = D * Z)
    (hd : B.det = Z.det) (hz : Z.det ≠ 0) :
    (B - D * A).det = (Z - A * F).det := by
  have hm := Matrix.det_mul (Matrix.fromBlocks B (-D) (-A) 1)
    (Matrix.fromBlocks 1 F 0 Z)
  rw [Matrix.det_fromBlocks_one₂₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_zero,
    Matrix.one_mul, add_zero, add_zero, hF, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, add_neg_cancel, add_comm (-_), ← sub_eq_add_neg,
    Matrix.det_fromBlocks_zero₁₂, hd, mul_comm] at hm
  exact mul_right_cancel₀ hz hm.symm

end ManyBody.Krylov

end
