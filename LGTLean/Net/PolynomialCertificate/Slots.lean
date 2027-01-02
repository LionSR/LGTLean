/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Packed

/-!
# The set of weighted sums of bounded degree as a bit pattern

Let `w i` be natural numbers, the weights of `n` variables. The weighted degree of a monomial with
exponents `x` is `loc w x = ∑ i, x i * w i`. For a width `q` and a degree `d`, the natural number
`slots q w d` has the bits in positions `q j, …, q j + q - 1` equal to one exactly for those `j`
that are weighted degrees of monomials of total degree at most `d`.

It is computed by adding one variable of weight `w` at a time, using that a monomial of degree at
most `d` either does not contain this variable or is its product with a monomial of degree at most
`d - 1`; the product corresponds to a shift by `q w` bits. With `q = 1` this describes the set of
weighted degrees; with larger `q` it is a mask for groups of `q` bits.

## Main definitions

* `ManyBody.PolynomialCertificate.loc`, `ManyBody.PolynomialCertificate.slots`.

## Main results

* `ManyBody.PolynomialCertificate.slots_iff`: the description of the bits.
-/

open Finset

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n q d b j : ℕ}

/-- The weighted degree `∑ i, x i * w i` of the monomial with exponents `x`. -/
def loc (w x : Fin n → ℕ) := ∑ i, x i * w i

/-- The bit pattern for one further variable of weight `w`, given the patterns `F d` for the other
variables. -/
def bitStep (q : ℕ) (F : ℕ → ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => 2 ^ q - 1
  | d + 1 => F (d + 1) ||| (bitStep q F w d <<< (q * w))

/-- The natural number whose `j`th group of `q` bits is set exactly when `j` is the weighted degree
of a monomial of total degree at most `d`, for a list of weights. -/
def slots (q : ℕ) : List ℕ → ℕ → ℕ
  | [] => fun _ ↦ 2 ^ q - 1
  | w :: ws => bitStep q (slots q ws) w

/-- For degree zero only the group of the constant monomial is set. -/
theorem slots_zero (q : ℕ) (ws : List ℕ) : slots q ws 0 = 2 ^ q - 1 := by
  cases ws <;> rfl

/-- The bits after adding a variable of weight `w`: group `j` is set if and only if `j = e w + r`
with `e ≤ d` and group `r` is set for the other variables in degree `d - e`. -/
theorem bitStep_iff (hb : b < q) (w : ℕ) (ws : List ℕ) (j d : ℕ) :
    (slots q (w :: ws) d).testBit (q * j + b) = true ↔
      ∃ e r, e ≤ d ∧ j = e * w + r ∧
        (slots q ws (d - e)).testBit (q * r + b) = true := by
  have hp : 0 < q := by omega
  induction d generalizing j with
  | zero =>
    have he (i : ℕ) : q * i + b < q ↔ i = 0 := by
      constructor
      · intro h
        by_contra! hi
        have := Nat.mul_le_mul_left q (show 1 ≤ i by omega)
        omega
      · rintro rfl
        simpa using hb
    simp [slots_zero, Nat.testBit_two_pow_sub_one, he]
  | succ d ih =>
    rw [slots, bitStep, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h₁, h₂⟩)
      · exact ⟨0, j, by omega, by simp, h⟩
      have hl : w ≤ j := by
        by_contra! hg
        have := Nat.mul_le_mul_left q (show j + 1 ≤ w by omega)
        rw [Nat.mul_succ] at this
        omega
      rw [show q * j + b - q * w = q * (j - w) + b by
        rw [Nat.mul_sub]; have := Nat.mul_le_mul_left q hl; omega] at h₂
      obtain ⟨e, r, he, hr, h⟩ := (ih (j - w)).mp h₂
      refine ⟨e + 1, r, by omega, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rwa [Nat.succ_sub_succ]
    · rintro ⟨_ | e, r, he, rfl, h⟩
      · left
        simpa using h
      · right
        rw [Nat.succ_mul, show e * w + w + r = w + (e * w + r) by omega, Nat.mul_add]
        refine ⟨by omega, ?_⟩
        rw [show q * w + q * (e * w + r) + b - q * w = q * (e * w + r) + b by omega]
        exact (ih _).mpr ⟨e, r, by omega, rfl, by simpa only [Nat.succ_sub_succ] using h⟩

/-- For `b < q`, bit `q j + b` of `slots q w d` is set if and only if `j` is the weighted degree of
a monomial of total degree at most `d`. -/
theorem slots_iff (hb : b < q) (w : Fin n → ℕ) (d j : ℕ) :
    (slots q (List.ofFn w) d).testBit (q * j + b) = true ↔
      ∃ x : Fin n → ℕ, (∑ i, x i) ≤ d ∧ loc w x = j := by
  induction n generalizing d j with
  | zero =>
    rw [List.ofFn_zero, slots, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · intro h
      have hj : j = 0 := by
        by_contra! hn
        have := Nat.mul_le_mul_left q (show 1 ≤ j by omega)
        omega
      exact ⟨0, by simp, by simp [loc, hj]⟩
    · rintro ⟨x, _, rfl⟩
      simpa [loc] using hb
  | succ n ih =>
    rw [List.ofFn_succ, bitStep_iff hb]
    constructor
    · rintro ⟨e, r, he, rfl, h⟩
      obtain ⟨x, hx, rfl⟩ := (ih _ _ _).mp h
      refine ⟨Fin.cons e x, ?_, ?_⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        omega
      · simp only [loc, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    · rintro ⟨x, hx, rfl⟩
      rw [Fin.sum_univ_succ] at hx
      rw [loc, Fin.sum_univ_succ]
      exact ⟨x 0, _, by omega, rfl, (ih _ _ _).mpr ⟨fun i ↦ x i.succ, by simp only; omega, rfl⟩⟩

end ManyBody.PolynomialCertificate

end
