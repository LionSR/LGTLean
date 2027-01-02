/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Folding

/-!
# Repeating a block of digits and selecting digits by a mask

Consider natural numbers with base-`2^q` digits `F 0, …, F (l-1)`. The function `spread` repeats
the block of `l` digits `2^k` times, by `k` successive doublings with a shift and an addition; the
result has the digits `F (i % l)` for `i < 2^k l` (`spread_pack`). The bitwise conjunction with a
number `m` whose groups of `q` bits are all ones or all zeros keeps some digits and sets the others
to zero (`pack_mask`).

## Main definitions

* `ManyBody.PolynomialCertificate.spread`.

## Main results

* `ManyBody.PolynomialCertificate.spread_pack`, `ManyBody.PolynomialCertificate.pack_mask`.
-/

open Finset

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {q l i b k : ℕ} {F G : ℕ → ℕ}

/-- The number `p`, regarded as a block of `width` bits, repeated `2^k` times, where `k` is the
last argument. -/
def spread (p width : ℕ) : ℕ → ℕ
  | 0 => p
  | d + 1 =>
    let a := spread p width d
    a + (a <<< (width * 2 ^ d))

/-- A number with `a + b` digits as the sum of its lowest `a` digits and the shifted remaining
ones. -/
theorem pack_append (a b q : ℕ) (F : ℕ → ℕ) :
    pack q (a + b) F = pack q a F + pack q b (fun i ↦ F (a + i)) * q ^ a := by
  simp only [pack, sum_range_add, sum_mul, pow_add, mul_assoc]
  apply congrArg (_ + ·)
  exact sum_congr rfl fun i _ ↦ by rw [mul_comm (q ^ a)]

/-- Repeating the block of the digits `F 0, …, F (l-1)` gives the number with the periodic digits
`F (i % l)`, `i < 2^k l`. -/
theorem spread_pack (q l k : ℕ) (F : ℕ → ℕ) :
    spread (pack (2 ^ q) l F) (q * l) k =
      pack (2 ^ q) (2 ^ k * l) (fun i ↦ F (i % l)) := by
  induction k with
  | zero =>
    rw [spread, pow_zero, one_mul]
    exact sum_congr rfl fun i hi ↦ by simp [Nat.mod_eq_of_lt (mem_range.mp hi)]
  | succ k ih =>
    rw [spread, ih, pow_succ, mul_two, add_mul, pack_append]
    dsimp only
    rw [Nat.shiftLeft_eq,
      show q * l * 2 ^ k = q * (2 ^ k * l) by ring, pow_mul]
    simp only [Nat.mul_add_mod_self_right]

/-- The bit `b` of the `i`th group of `q` bits is the bit `b` of the `i`th digit. -/
theorem pack_bit (hf : ∀ i < l, F i < 2 ^ q) (hi : i < l) (hb : b < q) :
    (pack (2 ^ q) l F).testBit (q * i + b) = (F i).testBit b := by
  rw [add_comm, Nat.testBit_add, pow_mul, ← pack_digit hf hi, Nat.testBit_mod_two_pow,
    decide_eq_true hb, Bool.true_and]

/-- If for each digit the conjunction of its bits with the corresponding bits of `m` gives the bits
of `G i`, then the conjunction of the packed number with `m` is the number with digits `G i`. -/
theorem pack_mask {m : ℕ} (hq : 0 < q) (hf : ∀ i < l, F i < 2 ^ q)
    (hg : ∀ i < l, G i < 2 ^ q)
    (h : ∀ i < l, ∀ b < q, ((F i).testBit b && m.testBit (q * i + b)) = (G i).testBit b) :
    pack (2 ^ q) l F &&& m = pack (2 ^ q) l G := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : j < q * l
  · have hi := (Nat.div_lt_iff_lt_mul hq).mpr (show j < l * q by rw [Nat.mul_comm]; exact hj)
    have hb := Nat.mod_lt j hq
    rw [← Nat.div_add_mod j q, pack_bit hf hi hb, pack_bit hg hi hb]
    exact h _ hi _ hb
  · have he : (2 ^ q : ℕ) ^ l ≤ 2 ^ j := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow ((pack_lt hf).trans_le he),
      Nat.testBit_lt_two_pow ((pack_lt hg).trans_le he), Bool.false_and]

end ManyBody.PolynomialCertificate

end
