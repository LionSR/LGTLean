/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Circuit

/-!
# Proving a polynomial inequality by a two-stage computation

The three checks can reside in different declarations. Separation
of weights need only be checked once for a family of polynomials.
The final comparison uses two products of a common set of inputs
without returning to the individual low-degree terms.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n : ℕ}

namespace Circuit

/-- The size bound also certifies an absence of carries at every
output digit. -/
def ready (p : Plan n) (a : Circuit n) :=
  a.prepare p.small && decide (a.degree ≤ p.large.degree) &&
    decide (a.size < 2 ^ p.large.height)

/-- A single parallel comparison of the output words. -/
def check (p : Plan n) (a b : Circuit n) :=
  compareSlots p.large.height (p.large.degree * p.large.top + 1) (b.run p.encode) (a.run p.encode)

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
