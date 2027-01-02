/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Radix
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Collision-free numbering of monomials

Every exponent is a base-`q` digit. Substituting powers of the
coefficient radix evaluates the polynomial and concatenates its
coefficients in one operation.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {k q : ℕ} {m m' : Fin k →₀ ℕ} {P : MvPolynomial (Fin k) ℕ}

def exponent (m : Fin k →₀ ℕ) (j : ℕ) := if h : j < k then m ⟨j, h⟩ else 0

/-- Slot of a monomial in Kronecker substitution. -/
def position (q : ℕ) (m : Fin k →₀ ℕ) := pack q k (exponent m)

theorem position_sum (q : ℕ) (m : Fin k →₀ ℕ) :
    position q m = ∑ i, m i * q ^ i.val := by
  simp [position, pack, sum_range, exponent]

theorem exponent_bound (h : P.totalDegree < q) (hm : m ∈ P.support)
    (j : ℕ) (hj : j < k) : exponent m j < q := by
  rw [exponent, dite_eq_left hj]
  exact ((le_degreeOf_of_mem_support _ hm).trans (degreeOf_le_totalDegree _ _)).trans_lt h

theorem position_inj (h : ∀ i < k, exponent m i < q) (h' : ∀ i < k, exponent m' i < q)
    (he : position q m = position q m') : m = m' := by
  ext i
  simpa [exponent] using pack_inj h h' he i.isLt

/-- Natural coefficient collected at one slot. -/
def slot (q : ℕ) (P : MvPolynomial (Fin k) ℕ) (i : ℕ) :=
  ∑ m ∈ P.support, if i = position q m then P.coeff m else 0

theorem slot_position (h : P.totalDegree < q) (hm : ∀ i < k, exponent m i < q) :
    slot q P (position q m) = P.coeff m := by
  rw [slot, sum_eq_single m, ite_eq_left rfl]
  · intro m' hm' hne
    exact ite_eq_right fun he ↦ hne (position_inj hm (exponent_bound h hm') he).symm
  · intro hn
    simp [notMem_support_iff.mp hn]

theorem slot_le (q i : ℕ) (P : MvPolynomial (Fin k) ℕ) :
    slot q P i ≤ eval (fun _ ↦ 1) P := by
  rw [slot, eval_eq']
  apply sum_le_sum
  intro m _
  simp only [one_pow, prod_const_one, mul_one]
  split <;> simp

/-- Kronecker substitution at coefficient radix `b` and exponent radix `q`. -/
def grid (k b q : ℕ) (i : Fin k) : ℕ := b ^ q ^ i.val

theorem eval_grid (h : P.totalDegree < q) (b : ℕ) :
    eval (grid k b q) P = pack b (q ^ k) (slot q P) := by
  rw [eval_eq', pack]
  simp only [slot, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_eq_single_of_mem (position q m) (mem_range.mpr (pack_lt (exponent_bound h hm)))]
  · rw [ite_eq_left rfl, position_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [grid, ← pow_mul, mul_comm (_ ^ _) (m _)]
  · intro i _ hi
    rw [ite_eq_right hi, zero_mul]

end ManyBody.PolynomialCertificate

end
