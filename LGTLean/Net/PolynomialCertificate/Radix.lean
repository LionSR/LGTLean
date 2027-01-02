/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin

/-!
# Natural numbers from base-q digits

For digits `f 0, …, f (n-1)` and a base `q` let `pack q n f = ∑ i < n, f i * q^i`. If all digits
are smaller than `q`, the number is smaller than `q^n` and its digits are recovered by division, so
that `pack` is injective on such sequences. It is additive in the digits, and subtractive when no
digit becomes negative. These facts are used both for numbering monomials by their exponents and
for storing many coefficients of a polynomial in one natural number.

## Main definitions

* `ManyBody.PolynomialCertificate.pack`.

## Main results

* `ManyBody.PolynomialCertificate.pack_digit`, `ManyBody.PolynomialCertificate.pack_inj`.
-/

open Finset

noncomputable section

namespace ManyBody.PolynomialCertificate

/-- The natural number `∑ i < n, f i * q^i` with base-`q` digits `f i`, the lowest first. -/
def pack (q n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * q ^ i

variable {q n i : ℕ} {f g : ℕ → ℕ}

/-- The lowest digit split off. -/
theorem pack_succ (q n : ℕ) (f : ℕ → ℕ) :
    pack q (n + 1) f = f 0 + q * pack q n (fun i ↦ f (i + 1)) := by
  rw [pack, sum_range_succ', pack, mul_sum, add_comm]
  simp only [pow_zero, mul_one, pow_succ]
  apply congrArg (f 0 + ·)
  exact sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, mul_comm _ q]

/-- A number with `n` digits smaller than `q` is smaller than `q^n`. -/
theorem pack_lt (hf : ∀ i < n, f i < q) : pack q n f < q ^ n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have he := ih (f := fun i ↦ f (i + 1)) fun i hi ↦ hf _ (Nat.succ_lt_succ hi)
    rw [pack_succ, pow_succ']
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left q he)
    rw [Nat.mul_succ]
    have h₀ := hf 0 (Nat.succ_pos _)
    omega

/-- If all digits are smaller than `q`, the `i`th digit is `pack q n f / q^i % q`. -/
theorem pack_digit (hf : ∀ i < n, f i < q) (hi : i < n) :
    pack q n f / q ^ i % q = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have h₀ := hf 0 (Nat.succ_pos n)
    rw [pack_succ]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt h₀, zero_add]
      exact ih (fun j hj ↦ hf _ (Nat.succ_lt_succ hj)) (Nat.lt_of_succ_lt_succ hi)

/-- Two digit sequences with digits smaller than `q` and the same value agree. -/
theorem pack_inj (hf : ∀ i < n, f i < q) (hg : ∀ i < n, g i < q)
    (he : pack q n f = pack q n g) (hi : i < n) : f i = g i := by
  rw [← pack_digit hf hi, ← pack_digit hg hi, he]

/-- Packing is additive. -/
theorem pack_add (q n : ℕ) (f g : ℕ → ℕ) :
    pack q n (f + g) = pack q n f + pack q n g := by
  simp only [pack, Pi.add_apply, add_mul, sum_add_distrib]

/-- Packing commutes with subtraction if each digit of `g` is at most that of `f`. -/
theorem pack_sub (q n : ℕ) (h : ∀ i < n, g i ≤ f i) :
    pack q n (f - g) = pack q n f - pack q n g := by
  suffices pack q n (f - g) + pack q n g = pack q n f from
    Nat.eq_sub_of_add_eq this
  rw [← pack_add]
  exact sum_congr rfl fun i hi ↦ by
    rw [Pi.add_apply, Pi.sub_apply, Nat.sub_add_cancel (h i (mem_range.mp hi))]

end ManyBody.PolynomialCertificate

end
