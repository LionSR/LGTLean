/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairModes

/-!
# Spectra given by a factorization of the characteristic polynomial

A square complex matrix `A` has the spectral factors `(E j, d j)`, `j ∈ J`, if its characteristic
polynomial is `∏ j, (X - E j) ^ d j` with real `E j` (`ManyBody.HasSpectralFactors`). The numbers
`E j` need not be distinct, and `d j = 0` is allowed. Hence `z` is an eigenvalue if and only if
`z = E j` for some `j` with `d j > 0`, and its algebraic multiplicity is the sum of the `d j` with
`E j = z`.

The example in this library is the Hermitian matrix on the ordered pairs of distinct elements of a
set of `d` elements that is invariant under all permutations and under the reversal of all pairs
(`ManyBody.pairOperator`). Its polynomial `ManyBody.PairMode.polynomial` is a product over five
labels `ManyBody.PairMode`, each with an energy and a multiplicity; here it is written in the form
above.

## Main definitions

* `ManyBody.HasSpectralFactors`: the factorization of the characteristic polynomial.

## Main results

* `ManyBody.HasSpectralFactors.mem_iff`: the spectrum.
* `ManyBody.HasSpectralFactors.rootMultiplicity`: the multiplicity of an eigenvalue.
-/

open Finset Matrix Polynomial

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The characteristic polynomial of `A` is `∏ j, (X - E j) ^ d j`. -/
def HasSpectralFactors (A : Matrix I I ℂ) (d : J → ℕ) (E : J → ℝ) : Prop :=
  A.charpoly = ∏ j, (X - C (E j : ℂ)) ^ d j

variable {A : Matrix I I ℂ} {d : J → ℕ} {E : J → ℝ}

/-- If `A` has the spectral factors `(E j, d j)`, then `z` belongs to the spectrum of `A` if and
only if `z = E j` for some `j` with `d j > 0`. -/
theorem HasSpectralFactors.mem_iff (h : HasSpectralFactors A d E) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ j, 0 < d j ∧ z = E j := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, h, Polynomial.isRoot_prod]
  simp only [mem_univ, true_and, Polynomial.IsRoot, eval_pow, eval_sub, eval_X, eval_C,
    pow_eq_zero_iff', sub_eq_zero, ← Nat.pos_iff_ne_zero, and_comm]

/-- If `A` has the spectral factors `(E j, d j)`, the algebraic multiplicity of `z` is the sum of
the `d j` with `E j = z`. -/
theorem HasSpectralFactors.rootMultiplicity (h : HasSpectralFactors A d E) (z : ℂ) :
    A.charpoly.rootMultiplicity z = ∑ i, if z = (E i : ℂ) then d i else 0 := by
  classical
  rw [h]
  induction univ (α := J) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, Polynomial.rootMultiplicity_mul (mul_ne_zero
      (pow_ne_zero _ (X_sub_C_ne_zero _))
      (prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _))), ih]
    by_cases he : z = (E i : ℂ)
    · rw [ite_eq_left he, he, rootMultiplicity_X_sub_C_pow]
    · rw [ite_eq_right he, Polynomial.rootMultiplicity_eq_zero (p := (X - C (E i : ℂ)) ^ d i)
        (by simp [Polynomial.IsRoot, pow_eq_zero_iff', sub_eq_zero, he])]

/-- The list of the five labels. -/
theorem PairMode.univ_eq : (univ : Finset PairMode) =
    {.evenUniform, .evenStandard, .evenResidual, .oddStandard, .oddResidual} := by
  ext j
  cases j <;> simp

/-- The polynomial of the five labels is the product over the labels `j` of
`(X - energy j) ^ multiplicity j`, for sets with `d` elements and the coefficients `c`. -/
theorem PairMode.polynomial_eq (d : ℕ) (c : PairCoefficients) :
    PairMode.polynomial d c = ∏ j, (X - C (PairMode.energy d c j : ℂ)) ^
      PairMode.multiplicity d j := by
  rw [PairMode.univ_eq]
  simp only [prod_insert, mem_insert, mem_singleton, PairMode.polynomial, PairMode.factor,
    prod_singleton, reduceCtorEq, or_self, not_false_eq_true]
  ring

end ManyBody

end
