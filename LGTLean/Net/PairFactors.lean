/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairModes

/-!
# Multiplicity accounting for labelled spectral factors

A label of dimension zero contributes no spectral point. At crossings,
the dimensions of all labels with the same energy add. This file belongs
in QICLean.
-/

open Finset Matrix Polynomial

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The full finite spectrum described by a list of energies with weights. -/
def HasSpectralFactors (A : Matrix I I ℂ) (d : J → ℕ) (E : J → ℝ) : Prop :=
  A.charpoly = ∏ j, (X - C (E j : ℂ)) ^ d j

variable {A : Matrix I I ℂ} {d : J → ℕ} {E : J → ℝ}

theorem HasSpectralFactors.mem_iff (h : HasSpectralFactors A d E) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ j, 0 < d j ∧ z = E j := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, h, Polynomial.isRoot_prod]
  simp only [mem_univ, true_and, Polynomial.IsRoot, eval_pow, eval_sub, eval_X, eval_C,
    pow_eq_zero_iff', sub_eq_zero, ← Nat.pos_iff_ne_zero, and_comm]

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

theorem PairMode.univ_eq : (univ : Finset PairMode) =
    {.evenUniform, .evenStandard, .evenResidual, .oddStandard, .oddResidual} := by
  ext j
  cases j <;> simp

theorem PairMode.polynomial_eq (d : ℕ) (c : PairCoefficients) :
    PairMode.polynomial d c = ∏ j, (X - C (PairMode.energy d c j : ℂ)) ^
      PairMode.multiplicity d j := by
  rw [PairMode.univ_eq]
  simp only [prod_insert, mem_insert, mem_singleton, PairMode.polynomial, PairMode.factor,
    prod_singleton, reduceCtorEq, or_self, not_false_eq_true]
  ring

end ManyBody

end
