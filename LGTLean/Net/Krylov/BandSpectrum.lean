/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.EvenBand
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The characteristic polynomial of a band matrix of even bandwidth

Let `A` be an `n × n` matrix over a field `K` with `A i j = 0` for `|i - j| > w` and no zero on the
outermost upper diagonal `j = i + w` (`HasOuterBand w A`). Let `f : K →+* R` be a ring homomorphism
to a commutative ring and `μ : R`. The matrix `μ - f A` (`shifted`) has outer entries `-f (A i j)`,
which are units of `R` independent of `μ`. Hence the determinant recurrence for band matrices
applies for every `μ`, and for even `w > 0` and `n = m + w`

  `det (μ - f A) = (∏ i < m, -f (A i (i + w))) * det (residual matrix of order w)`.

The right-hand side is `spectralDet h f μ A`. With `R = K[X]` and `μ = X` this is the
characteristic polynomial of `A`; with `R = K` it is its value at a number, computed with scalars
only.

## Main results

* `ManyBody.Band.HasOuterBand.det_shifted`: the formula above.
* `ManyBody.Band.HasOuterBand.charpoly`, `ManyBody.Band.HasOuterBand.eval_charpoly`: the two cases.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {m n w b : ℕ}

variable {K : Type*} [Field K]

/-- The matrix `μ - f A` over `R`, for a matrix `A` over `K`, a ring homomorphism `f : K →+* R` and
`μ : R`. -/
def shifted (f : K →+* R) (μ : R) (A : Matrix (Fin n) (Fin n) K) :=
  Matrix.scalar (Fin n) μ - A.map f

/-- The image under `f` of `-(A i j)⁻¹`: the inverse of the off-diagonal entry `-f (A i j)` of
`μ - f A` whenever `A i j ≠ 0`. -/
def pivotInv (f : K →+* R) (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :=
  f (-((A i j)⁻¹))

theorem shifted_apply_ne (f : K →+* R) (μ : R) (A : Matrix (Fin n) (Fin n) K)
    {i j : Fin n} (h : i ≠ j) : shifted f μ A i j = -f (A i j) := by
  rw [shifted, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h,
    Matrix.map_apply, zero_sub]

/-- `A` vanishes at distance greater than `w` from the diagonal and has no zero on its outermost
upper diagonal `j = i + w`. -/
structure HasOuterBand (w : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop where
  /-- Entries more than `w` places to the right of the diagonal vanish. -/
  right : ∀ i j : Fin n, i.val + w < j.val → A i j = 0
  /-- Entries more than `w` places to the left of the diagonal vanish. -/
  left : ∀ i j : Fin n, j.val + w < i.val → A i j = 0
  /-- Entries on the outermost upper diagonal are nonzero. -/
  pivot : ∀ i j : Fin n, i.val + w = j.val → A i j ≠ 0

/-- The product of the outer entries `-f (A i (i + w))`, `i < m`, times the determinant of the
`w × w` residual matrix of `μ - f A`. -/
def spectralDet (h : n = m + w) (f : K →+* R) (μ : R) (A : Matrix (Fin n) (Fin n) K) : R :=
  (∏ i : Fin m, -f (A (rows h (.inl i)) (columns h (.inl i)))) *
    (shoot h (shifted f μ A) (pivotInv f A)).det

namespace HasOuterBand

variable {A : Matrix (Fin n) (Fin n) K} (hA : HasOuterBand w A)
include hA

/-- The matrix `μ - f A` has bandwidth `w` and invertible outer entries, for every `μ`. -/
theorem shift (hw : 0 < w) (f : K →+* R) (μ : R) :
    IsBand w (shifted f μ A) (pivotInv f A) := by
  constructor
  · intro i j hij
    rw [shifted_apply_ne _ _ _ (by omega), hA.right _ _ hij, map_zero, neg_zero]
  · intro i j hij
    rw [shifted_apply_ne _ _ _ (by omega), hA.left _ _ hij, map_zero, neg_zero]
  · intro i j hij
    rw [shifted_apply_ne _ _ _ (by omega), pivotInv, map_neg, neg_mul_neg,
      ← map_mul, mul_inv_cancel₀ (hA.pivot _ _ hij), map_one]

/-- For even `w > 0`, `det (μ - f A)` equals `spectralDet h f μ A` for every `μ` in the commutative
ring `R`. -/
theorem det_shifted (h : n = m + w) (hw : 0 < w) (he : Even w) (f : K →+* R) (μ : R) :
    (shifted f μ A).det = spectralDet h f μ A := by
  rw [(hA.shift hw f μ).det_shoot_even h hw he, spectralDet]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ shifted_apply_ne f μ A ?_
  intro heq
  have := congrArg Fin.val heq
  rw [rows_inl, columns_inl] at this
  omega

/-- The characteristic polynomial of `A`, as the recurrence over the polynomial ring `K[X]`. -/
theorem charpoly (h : n = m + w) (hw : 0 < w) (he : Even w) :
    A.charpoly = spectralDet h Polynomial.C Polynomial.X A := by
  exact hA.det_shifted h hw he Polynomial.C Polynomial.X

/-- The value at `μ` of the characteristic polynomial of `f A`, as the recurrence over `R`
itself. -/
theorem eval_charpoly (h : n = m + w) (hw : 0 < w) (he : Even w) (f : K →+* R) (μ : R) :
    Polynomial.eval μ (A.map f).charpoly = spectralDet h f μ A := by
  rw [Matrix.eval_charpoly]
  exact hA.det_shifted h hw he f μ

end HasOuterBand

end ManyBody.Band

end
