/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Radix

/-!
# Comparing many numbers by one bitwise operation

Let `f i, g i < 2^h`, `i < n`. Store them in two natural numbers with `h + 1` bits for each, so
that the highest bit of each group, called the guard bit, is zero. Adding `2^h` to every group of
the first number and subtracting the second gives the groups `f i + 2^h - g i`. There is no borrow
between groups, and the guard bit of group `i` is one exactly when `g i ≤ f i`. One bitwise
conjunction with the number `mask h n`, which consists of all guard bits, therefore tests
`g i ≤ f i` for all `i`.

## Main definitions

* `ManyBody.PolynomialCertificate.mask`: the number consisting of all guard bits.
* `ManyBody.PolynomialCertificate.guards`: the test.

## Main results

* `ManyBody.PolynomialCertificate.guards_le`: if the test succeeds, `g i ≤ f i` for all `i < n`.
-/

open Finset

noncomputable section

namespace ManyBody.PolynomialCertificate

/-- The natural number with the highest bit of each of `n` groups of `h + 1` bits set. -/
def mask (h n : ℕ) :=
  let q := 2 ^ (h + 1)
  2 ^ h * ((q ^ n - 1) / (q - 1))

/-- The test whether all guard bits of `p + mask h n - m` are set. -/
def guards (h n p m : ℕ) : Bool :=
  let b := mask h n
  ((p + b - m) &&& b) == b

variable {h n i : ℕ} {f g : ℕ → ℕ}

/-- The number `mask h n` has the base-`2^(h+1)` digits `2^h`. -/
theorem mask_eq_pack (h n : ℕ) :
    mask h n = pack (2 ^ (h + 1)) n (fun _ ↦ 2 ^ h) := by
  have hq : 1 < (2 : ℕ) ^ (h + 1) := Nat.one_lt_two_pow (by omega)
  simp only [mask, pack, ← mul_sum]
  rw [Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hq) (geom_sum_mul_of_one_le hq.le n).symm]

/-- The highest bit of the `i`th group is that of the `i`th digit. -/
theorem pack_testBit (hf : ∀ i < n, f i < 2 ^ (h + 1)) (hi : i < n) :
    (pack (2 ^ (h + 1)) n f).testBit (h + (h + 1) * i) = (f i).testBit h := by
  rw [Nat.testBit_add, pow_mul, ← pack_digit hf hi, Nat.testBit_mod_two_pow]
  simp

/-- If `f i, g i < 2^h` for `i < n` and the test succeeds for the packed numbers, then `g i ≤ f i`
for all `i < n`. -/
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
