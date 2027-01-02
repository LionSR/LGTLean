/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Packed

/-!
# Sparse Kronecker substitution by total degree

For a chosen vector of weights, generate the set of sums attained
using at most `d` weights with repetition. A single shift implements
a translation of the whole set. At width one this tests collisions.
At larger widths it allocates whole slots for the coefficients.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n q d b j : ℕ}

/-- Location of a monomial in the weighted grid. -/
def loc (w x : Fin n → ℕ) := ∑ i, x i * w i

/-- Insert all possible exponents of one more variable. -/
def bitStep (q : ℕ) (F : ℕ → ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => 2 ^ q - 1
  | d + 1 => F (d + 1) ||| (bitStep q F w d <<< (q * w))

/-- A mask of the slots reachable by monomials of bounded total degree. -/
def slots (q : ℕ) : List ℕ → ℕ → ℕ
  | [] => fun _ ↦ 2 ^ q - 1
  | w :: ws => bitStep q (slots q ws) w

theorem slots_zero (q : ℕ) (ws : List ℕ) : slots q ws 0 = 2 ^ q - 1 := by
  cases ws <;> rfl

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

/-- Occupied bits correspond exactly to allowed monomials. -/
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
