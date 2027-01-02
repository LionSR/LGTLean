/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.MonomialSlots
import LGTLean.Net.PolynomialCertificate.GuardBits
import Mathlib.Basic.Real.Basic

/-!
# Comparing the coefficients of two polynomials by evaluations

Let `P` and `M` be polynomials with natural coefficients in `k` variables, of total degree smaller
than `q`, with `P (1, …, 1) < 2^h` and `M (1, …, 1) < 2^h`; then all coefficients are smaller than
`2^h`. The values of `P` and `M` at the point `(b^(q^i))_i`, `b = 2^(h+1)`, contain the coefficients
as base-`b` digits. If the bitwise test `guards` succeeds for these two values, every coefficient of
`M` is at most that of `P`. It follows that `M x ≤ P x` for all `x ≥ 0` in an ordered semiring.

## Main results

* `ManyBody.PolynomialCertificate.coeff_le_of_guards`: the comparison of coefficients.
* `ManyBody.PolynomialCertificate.eval_le_of_coeff_le`: the inequality for the values.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {k q h : ℕ} {P M : MvPolynomial (Fin k) ℕ}

/-- If `P` and `M` have total degree smaller than `q` and values smaller than `2^h` at `(1, …, 1)`,
and the test `guards` succeeds for their values at the point `(2^((h+1) q^i))_i`, then every
coefficient of `M` is at most that of `P`. -/
theorem coeff_le_of_guards (hp : P.totalDegree < q) (hm : M.totalDegree < q)
    (hap : eval (fun _ ↦ 1) P < 2 ^ h) (ham : eval (fun _ ↦ 1) M < 2 ^ h)
    (hg : guards h (q ^ k)
      (eval (grid k (2 ^ (h + 1)) q) P) (eval (grid k (2 ^ (h + 1)) q) M) = true)
    (m : Fin k →₀ ℕ) : M.coeff m ≤ P.coeff m := by
  by_cases hs : m ∈ M.support
  · rw [eval_grid hp, eval_grid hm] at hg
    have he := exponent_bound hm hs
    have h₀ := guards_le (fun i _ ↦ (slot_le q i P).trans_lt hap)
      (fun i _ ↦ (slot_le q i M).trans_lt ham) hg (pack_lt he)
    change slot q M (position q m) ≤ slot q P (position q m) at h₀
    rwa [slot_position hm he, slot_position hp he] at h₀
  · rw [notMem_support_iff.mp hs]
    exact Nat.zero_le _

/-- If every coefficient of `M` is at most that of `P`, then `M x ≤ P x` at every point with
nonnegative coordinates. -/
theorem eval_le_of_coeff_le {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Fin k → R} (hx : ∀ i, 0 ≤ x i) (hf : ∀ m, M.coeff m ≤ P.coeff m) :
    eval₂ (Nat.castRingHom R) x M ≤ eval₂ (Nat.castRingHom R) x P := by
  have hs : M.support ⊆ P.support := by
    intro m h
    by_contra hn
    have := hf m
    rw [notMem_support_iff.mp hn] at this
    exact (mem_support_iff.mp h) (Nat.eq_zero_of_le_zero this)
  rw [eval₂_eq', eval₂_eq']
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · exact sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf m))
      (prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)
  · exact fun m _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)

end ManyBody.PolynomialCertificate

end
