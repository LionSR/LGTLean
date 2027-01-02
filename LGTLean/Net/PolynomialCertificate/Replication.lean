/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Folding

/-!
# Replicating coefficient words and masking out unused slots

The reconstruction uses repeated doubling. Its cost in bit
operations is linear in the size of the output, without a loop
over individual coefficients.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {q l i b k : ℕ} {F G : ℕ → ℕ}

/-- Repeat a block of bits `2^k` times. -/
def spread (p width : ℕ) : ℕ → ℕ
  | 0 => p
  | d + 1 =>
    let a := spread p width d
    a + (a <<< (width * 2 ^ d))

theorem pack_append (a b q : ℕ) (F : ℕ → ℕ) :
    pack q (a + b) F = pack q a F + pack q b (fun i ↦ F (a + i)) * q ^ a := by
  simp only [pack, sum_range_add, sum_mul, pow_add, mul_assoc]
  apply congrArg (_ + ·)
  exact sum_congr rfl fun i _ ↦ by rw [mul_comm (q ^ a)]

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

theorem pack_bit (hf : ∀ i < l, F i < 2 ^ q) (hi : i < l) (hb : b < q) :
    (pack (2 ^ q) l F).testBit (q * i + b) = (F i).testBit b := by
  rw [add_comm, Nat.testBit_add, pow_mul, ← pack_digit hf hi, Nat.testBit_mod_two_pow,
    decide_eq_true hb, Bool.true_and]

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
