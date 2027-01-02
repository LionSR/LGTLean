/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Circuit

/-!
# Proving an inequality between two sums of products of polynomials

Let `a` and `b` be expressions formed by sums and products from polynomial inputs (`Circuit n`),
and let `p : Plan n` be weights and sizes for a computation in two stages. If

* the plan is consistent (`p.good`),
* the inputs of `a` and `b` have nonnegative coefficients, the degrees are admissible and all
  coefficients are smaller than `2^p.large.height` (`a.ready p`, `b.ready p`), and
* one bitwise comparison of two natural numbers, containing all coefficients of `a` and of `b`,
  succeeds (`a.check p b`),

then `a z ≤ b z` for every real point `z` with nonnegative coordinates. The conditions are Boolean
computations and can be verified in separate declarations; the first one depends on the plan only.

## Main results

* `ManyBody.PolynomialCertificate.Circuit.le`.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n : ℕ}

namespace Circuit

/-- The test whether the inputs of `a` have nonnegative coefficients, the degree of `a` is at most
that of the plan, and its value at `(1, …, 1)`, hence every coefficient, is smaller than
`2^p.large.height`. -/
def ready (p : Plan n) (a : Circuit n) :=
  a.prepare p.small && decide (a.degree ≤ p.large.degree) &&
    decide (a.size < 2 ^ p.large.height)

/-- The bitwise test whether each coefficient of `a` is at most that of `b`, applied to the values
of both at the large point. -/
def check (p : Plan n) (a b : Circuit n) :=
  compareSlots p.large.height (p.large.degree * p.large.top + 1) (b.run p.encode) (a.run p.encode)

/-- If the plan is consistent and the tests for `a`, for `b` and for their comparison succeed, then
`a z ≤ b z` at every real point with nonnegative coordinates. -/
theorem le {p : Plan n} {a b : Circuit n} (hp : p.good = true)
    (ha : a.ready p = true) (hb : b.ready p = true) (hc : a.check p b = true)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) : a.value z ≤ b.value z := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  obtain ⟨A, ha₁, ha₂, ha₃, hA⟩ := realizes hp ha.1.1
  obtain ⟨B, hb₁, hb₂, hb₃, hB⟩ := realizes hp hb.1.1
  have hg := (Plan.grids hp).2
  rw [check, ← ha₃, ← hb₃] at hc
  rw [← hA, ← hB]
  apply eval_le_of_coeff_le hz
  exact coeff_le_of_compare (Grid.separates hg) (loc_bound (Grid.bound hg))
    (hb₁.trans hb.1.2) (ha₁.trans ha.1.2) (hb₂.trans_lt hb.2) (ha₂.trans_lt ha.2) hc

end Circuit

end ManyBody.PolynomialCertificate

end
