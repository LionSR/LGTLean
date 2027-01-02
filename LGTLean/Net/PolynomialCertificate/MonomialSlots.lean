/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Radix
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Kronecker substitution

Let `P` be a polynomial with natural coefficients in `k` variables, of total degree smaller than
`q`. Number the monomial with exponents `m` by `position q m = ∑ i, m i * q^i`. Monomials of degree
smaller than `q` have different numbers, all below `q^k`. Substituting `b^(q^i)` for the `i`th
variable gives

  `P (b^(q^0), …, b^(q^(k-1))) = ∑ s < q^k, c_s * b^s`,

where `c_s` is the coefficient of the monomial number `s` (`slot q P s`), or zero. Thus one
evaluation contains all coefficients as base-`b` digits, if they are smaller than `b`. Each of them
is at most the value of `P` at `(1, …, 1)`.

## Main definitions

* `ManyBody.PolynomialCertificate.position`, `ManyBody.PolynomialCertificate.slot`.
* `ManyBody.PolynomialCertificate.grid`: the point `(b^(q^i))_i`.

## Main results

* `ManyBody.PolynomialCertificate.slot_position`: `slot` at the number of a monomial is its
  coefficient.
* `ManyBody.PolynomialCertificate.eval_grid`: the formula above.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {k q : ℕ} {m m' : Fin k →₀ ℕ} {P : MvPolynomial (Fin k) ℕ}

/-- The exponent of the variable `j` in the monomial `m`, and zero for `j ≥ k`. -/
def exponent (m : Fin k →₀ ℕ) (j : ℕ) := if h : j < k then m ⟨j, h⟩ else 0

/-- The number `∑ i, m i * q^i` of the monomial `m`. -/
def position (q : ℕ) (m : Fin k →₀ ℕ) := pack q k (exponent m)

/-- The number of a monomial, as a sum over the variables. -/
theorem position_sum (q : ℕ) (m : Fin k →₀ ℕ) :
    position q m = ∑ i, m i * q ^ i.val := by
  simp [position, pack, sum_range, exponent]

/-- The exponents of the monomials of `P` are smaller than any strict bound on its total degree. -/
theorem exponent_bound (h : P.totalDegree < q) (hm : m ∈ P.support)
    (j : ℕ) (hj : j < k) : exponent m j < q := by
  rw [exponent, dite_eq_left hj]
  exact ((le_degreeOf_of_mem_support _ hm).trans (degreeOf_le_totalDegree _ _)).trans_lt h

/-- Monomials with all exponents smaller than `q` are determined by their numbers. -/
theorem position_inj (h : ∀ i < k, exponent m i < q) (h' : ∀ i < k, exponent m' i < q)
    (he : position q m = position q m') : m = m' := by
  ext i
  simpa [exponent] using pack_inj h h' he i.isLt

/-- The sum of the coefficients of `P` at the monomials with number `i`. -/
def slot (q : ℕ) (P : MvPolynomial (Fin k) ℕ) (i : ℕ) :=
  ∑ m ∈ P.support, if i = position q m then P.coeff m else 0

/-- If `P` has total degree smaller than `q`, the value of `slot q P` at the number of a monomial
with exponents smaller than `q` is the coefficient of `P` at it. -/
theorem slot_position (h : P.totalDegree < q) (hm : ∀ i < k, exponent m i < q) :
    slot q P (position q m) = P.coeff m := by
  rw [slot, sum_eq_single m, ite_eq_left rfl]
  · intro m' hm' hne
    exact ite_eq_right fun he ↦ hne (position_inj hm (exponent_bound h hm') he).symm
  · intro hn
    simp [notMem_support_iff.mp hn]

/-- Each value of `slot` is at most `P (1, …, 1)`. -/
theorem slot_le (q i : ℕ) (P : MvPolynomial (Fin k) ℕ) :
    slot q P i ≤ eval (fun _ ↦ 1) P := by
  rw [slot, eval_eq']
  apply sum_le_sum
  intro m _
  simp only [one_pow, prod_const_one, mul_one]
  split <;> simp

/-- The point with coordinates `b^(q^i)`, `i < k`. -/
def grid (k b q : ℕ) (i : Fin k) : ℕ := b ^ q ^ i.val

/-- If `P` has total degree smaller than `q`, its value at the point `(b^(q^i))_i` is the number
with base-`b` digits `slot q P s`, `s < q^k`. -/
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
