/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Expression

/-!
# Proving that a polynomial is nonnegative by two evaluations

Let `e` be a polynomial expression in `k` variables over the integers, with the formal degree
`d = e.degree`, written as a difference `P - M` of polynomials with natural coefficients. If every
coefficient of `P - M` is nonnegative, then `e x ≥ 0` for all `x ≥ 0`. The function `e.check h`
tests this condition with natural number arithmetic: it evaluates `P` and `M` at `(1, …, 1)`, to see
that all coefficients are smaller than `2^h`, and at a point whose coordinates are powers of
`2^(h+1)`, where the values contain all coefficients in separate groups of `h + 1` bits. One bitwise
operation then compares them.

The evaluations use numbers of at most `(d+1)^k (h+1)` bits. If `h` is too small the check returns
`false`. The theorems say that a check with result `true` proves the inequality; the check is an
ordinary computation with natural numbers.

## Main definitions

* `ManyBody.PolynomialCertificate.Expr.check`: the test.

## Main results

* `ManyBody.PolynomialCertificate.Expr.nonneg`: a successful check implies `e x ≥ 0` for `x ≥ 0`.
* `ManyBody.PolynomialCertificate.Expr.pos`: a successful check for `e - 1` implies `e x > 0` for
  `x ≥ 0`.
-/

open MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

namespace Expr

variable {k : ℕ}

/-- The test whether all coefficients of the polynomial `e` are nonnegative, with `h + 1` bits for
each coefficient. It returns `false` also if the coefficients of the two natural polynomials are
not certified to be smaller than `2^h`. -/
def check (e : Expr k) (h : ℕ) : Bool :=
  let q := e.degree + 1
  let a := e.parts (fun _ ↦ 1)
  let b := e.parts (grid k (2 ^ (h + 1)) q)
  decide (a.1 < 2 ^ h) && decide (a.2 < 2 ^ h) && guards h (q ^ k) b.1 b.2

/-- If the check succeeds, the polynomial is nonnegative at every point with nonnegative
coordinates. -/
theorem nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (e : Expr k) {h : ℕ} (hc : e.check h = true) (x : Fin k → R) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ e.value x := by
  simp only [check, ← parts_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [value_eq, sub_nonneg]
  apply eval_le_of_coeff_le hx
  exact coeff_le_of_guards (Nat.lt_succ_of_le e.degree_polys.1)
    (Nat.lt_succ_of_le e.degree_polys.2) hc.1.1 hc.1.2 hc.2

/-- If the check succeeds for `e - 1`, the polynomial `e` is positive at every point with
nonnegative coordinates. -/
theorem pos {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (e : Expr k) {h : ℕ} (hc : (e.minus (.lit 1)).check h = true)
    (x : Fin k → R) (hx : ∀ i, 0 ≤ x i) : 0 < e.value x := by
  have he := nonneg _ hc x hx
  rw [value, value, Nat.cast_one, sub_nonneg] at he
  exact one_pos.trans_le he

end Expr

end ManyBody.PolynomialCertificate

end
