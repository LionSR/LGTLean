/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic

/-!
# The matrix with two given parity sectors

Let `A` and `B` be complex square matrices on a finite set `I`. The matrix `ManyBody.parityLift A B`
on `I × Bool` has the entry

`(A i j + B i j) / 2` at `((i, s), (j, t))` for `s = t`, and `(A i j - B i j) / 2` for `s ≠ t`.

It commutes with the exchange of `(i, false)` and `(i, true)`, and it acts as `A` on the functions
that are even and as `B` on those that are odd under this exchange.

## Main results

* `ManyBody.parityLift_hermitian`: it is Hermitian if `A` and `B` are.
* `ManyBody.charpoly_parityLift`: its characteristic polynomial is the product of those of `A` and
  `B`. So its eigenvalues are those of `A` and `B`, with multiplicities added.
-/

open Finset Matrix

noncomputable section

namespace ManyBody

variable {I : Type*}

/-- The number `(u + v) / 2` for `s = t` and `(u - v) / 2` for `s ≠ t`. -/
def parityMix (s t : Bool) (u v : ℂ) : ℂ := (u + if s = t then v else -v) / 2

/-- The matrix on `I × Bool` that acts as `A` on the functions with `v (i, false) = v (i, true)` and
as `B` on those with `v (i, false) = -v (i, true)`. -/
def parityLift (A B : Matrix I I ℂ) : Matrix (I × Bool) (I × Bool) ℂ :=
  .of fun i j ↦ parityMix i.2 j.2 (A i.1 j.1) (B i.1 j.1)

/-- If `A` and `B` are Hermitian, so is `parityLift A B`. -/
theorem parityLift_hermitian {A B : Matrix I I ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (parityLift A B).IsHermitian := by
  ext ⟨p, s⟩ ⟨q, t⟩
  rw [conjTranspose_apply]
  simp only [parityLift, Matrix.of_apply, parityMix, star_div₀, star_add,
    apply_ite star, star_neg, ha.apply, hb.apply, star_ofNat]
  simp only [eq_comm (a := t)]

/-- The characteristic polynomial of `parityLift A B` is the product of those of `A` and `B`. -/
theorem charpoly_parityLift [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) :
    (parityLift A B).charpoly = A.charpoly * B.charpoly := by
  let U : Matrix (I × Bool) (I × Bool) ℂ := .of fun i j ↦
    if i.1 = j.1 then (if i.2 && j.2 then -1 else 1) else 0
  let V : Matrix (I × Bool) (I × Bool) ℂ := .of fun i j ↦
    if i.2 then (if j.2 then -B i.1 j.1 else B i.1 j.1) / 2 else A i.1 j.1 / 2
  have h₁ : U * V = parityLift A B := by
    ext ⟨p, s⟩ ⟨q, t⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single p]
    · cases s <;> cases t <;> simp [U, V, parityLift, parityMix] <;> ring
    · intro r _ hr
      simp [U, Ne.symm hr]
    · simp
  have h₂ : V * U = Matrix.blockDiagonal (fun r : Bool ↦ if r then B else A) := by
    ext ⟨p, s⟩ ⟨q, t⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single q, Matrix.blockDiagonal_apply]
    · cases s <;> cases t <;> simp [U, V] <;> ring
    · intro r _ hr
      simp [U, hr]
    · simp
  rw [← h₁, Matrix.charpoly_mul_comm, h₂]
  refine Polynomial.funext fun z ↦ ?_
  have h₃ : Matrix.scalar (I × Bool) z -
      Matrix.blockDiagonal (fun r : Bool ↦ if r then B else A) =
      Matrix.blockDiagonal (fun r : Bool ↦ Matrix.scalar I z - if r then B else A) := by
    ext ⟨p, s⟩ ⟨q, t⟩
    cases s <;> cases t <;>
      simp [Matrix.blockDiagonal_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [Matrix.eval_charpoly, h₃, Matrix.det_blockDiagonal, Fintype.prod_bool,
    Polynomial.eval_mul, Matrix.eval_charpoly, Matrix.eval_charpoly]
  exact mul_comm _ _

end ManyBody

end
