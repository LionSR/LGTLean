/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.EvenBand
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectral evaluation for sharp bands

The entries may be taken in a field and the spectral parameter in any
commutative algebra over it. The same formula covers exact symbolic and
pointwise calculations. This interface can move to QICLean together with
the band solver once the Casimir application has settled.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {m n w b : ℕ}

variable {K : Type*} [Field K]

/-- Shift after a change of coefficient ring. -/
def shifted (f : K →+* R) (μ : R) (A : Matrix (Fin n) (Fin n) K) :=
  Matrix.scalar (Fin n) μ - A.map f

/-- Reciprocals of the outer entries are taken in the original field. -/
def pivotInv (f : K →+* R) (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :=
  f (-((A i j)⁻¹))

theorem shifted_apply_ne (f : K →+* R) (μ : R) (A : Matrix (Fin n) (Fin n) K)
    {i j : Fin n} (h : i ≠ j) : shifted f μ A i j = -f (A i j) := by
  rw [shifted, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h,
    Matrix.map_apply, zero_sub]

/-- A matrix supported in the band with no zero on the outer upper diagonal. -/
structure HasOuterBand (w : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop where
  right : ∀ i j : Fin n, i.val + w < j.val → A i j = 0
  left : ∀ i j : Fin n, j.val + w < i.val → A i j = 0
  pivot : ∀ i j : Fin n, i.val + w = j.val → A i j ≠ 0

/-- Product of the pivots times the determinant of the residual. -/
def spectralDet (h : n = m + w) (f : K →+* R) (μ : R) (A : Matrix (Fin n) (Fin n) K) : R :=
  (∏ i : Fin m, -f (A (rows h (.inl i)) (columns h (.inl i)))) *
    (shoot h (shifted f μ A) (pivotInv f A)).det

namespace HasOuterBand

variable {A : Matrix (Fin n) (Fin n) K} (hA : HasOuterBand w A)
include hA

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

theorem det_shifted (h : n = m + w) (hw : 0 < w) (he : Even w) (f : K →+* R) (μ : R) :
    (shifted f μ A).det = spectralDet h f μ A := by
  rw [(hA.shift hw f μ).det_shoot_even h hw he, spectralDet]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ shifted_apply_ne f μ A ?_
  intro heq
  have := congrArg Fin.val heq
  rw [rows_inl, columns_inl] at this
  omega

/-- The symbolic version is an identity over the polynomial ring. -/
theorem charpoly (h : n = m + w) (hw : 0 < w) (he : Even w) :
    A.charpoly = spectralDet h Polynomial.C Polynomial.X A := by
  exact hA.det_shifted h hw he Polynomial.C Polynomial.X

/-- At a given parameter the whole recurrence uses scalar arithmetic. -/
theorem eval_charpoly (h : n = m + w) (hw : 0 < w) (he : Even w) (f : K →+* R) (μ : R) :
    Polynomial.eval μ (A.map f).charpoly = spectralDet h f μ A := by
  rw [Matrix.eval_charpoly]
  exact hA.det_shifted h hw he f μ

end HasOuterBand

end ManyBody.Band

end
