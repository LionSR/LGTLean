/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Radix

/-!
# Parallel comparison of natural coefficients with a guard bit

Pack each coefficient in a slot with one extra bit. Add the mask
of all high bits to the larger candidate and subtract the other
packed integer. Each guard prevents borrowing from the next slot.
A single bitwise intersection tests every comparison at once.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset

noncomputable section

namespace ManyBody.PolynomialCertificate

/-- One guard in each group of `h+1` bits. -/
def mask (h n : ℕ) :=
  let q := 2 ^ (h + 1)
  2 ^ h * ((q ^ n - 1) / (q - 1))

/-- Test all slots from the two unsigned integers. -/
def guards (h n p m : ℕ) : Bool :=
  let b := mask h n
  ((p + b - m) &&& b) == b

variable {h n i : ℕ} {f g : ℕ → ℕ}

theorem mask_eq_pack (h n : ℕ) :
    mask h n = pack (2 ^ (h + 1)) n (fun _ ↦ 2 ^ h) := by
  have hq : 1 < (2 : ℕ) ^ (h + 1) := Nat.one_lt_two_pow (by omega)
  simp only [mask, pack, ← mul_sum]
  rw [Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hq) (geom_sum_mul_of_one_le hq.le n).symm]

theorem pack_testBit (hf : ∀ i < n, f i < 2 ^ (h + 1)) (hi : i < n) :
    (pack (2 ^ (h + 1)) n f).testBit (h + (h + 1) * i) = (f i).testBit h := by
  rw [Nat.testBit_add, pow_mul, ← pack_digit hf hi, Nat.testBit_mod_two_pow]
  simp

theorem guards_le (hf : ∀ i < n, f i < 2 ^ h) (hg : ∀ i < n, g i < 2 ^ h)
    (ht : guards h n (pack (2 ^ (h + 1)) n f) (pack (2 ^ (h + 1)) n g) = true)
    (hi : i < n) : g i ≤ f i := by
  let a : ℕ → ℕ := fun _ ↦ 2 ^ h
  have ha (j) (_ : j < n) : a j < 2 ^ (h + 1) := by
    change 2 ^ h < _
    rw [pow_succ]
    have := Nat.two_pow_pos h
    omega
  have h₁ (j) (hj : j < n) : g j ≤ (f + a) j :=
    (hg j hj).le.trans (Nat.le_add_left _ _)
  have h₂ (j) (hj : j < n) : (f + a - g) j < 2 ^ (h + 1) := by
    change f j + 2 ^ h - g j < _
    rw [pow_succ]
    have := hf j hj
    omega
  have hm : mask h n = pack (2 ^ (h + 1)) n a := mask_eq_pack h n
  simp only [guards, beq_iff_eq, hm, ← pack_add, ← pack_sub _ _ h₁] at ht
  have hk := congrArg (fun z : ℕ ↦ z.testBit (h + (h + 1) * i)) ht
  have hb : (a i).testBit h = true := Nat.testBit_two_pow_self
  simp only [Nat.testBit_and, pack_testBit ha hi, pack_testBit h₂ hi, hb, Bool.and_true] at hk
  have hv : 2 ^ h ≤ f i + 2 ^ h - g i := Nat.ge_two_pow_of_testBit hk
  have := Nat.two_pow_pos h
  omega

end ManyBody.PolynomialCertificate

end
