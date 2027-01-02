/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Expression

/-!
# A kernel-checked nonnegativity certificate in two evaluations

For `k` variables of total degree `d`, this uses `(d+1)^k` slots of
`h+1` bits. Its intended regime is small fixed degree and arity,
with many terms after expansion. An insufficient bit budget returns
false. There is no trust in a numerical or symbolic solver.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

namespace Expr

variable {k : ℕ}

/-- `h` is the number of payload bits per coefficient. -/
def check (e : Expr k) (h : ℕ) : Bool :=
  let q := e.degree + 1
  let a := e.parts (fun _ ↦ 1)
  let b := e.parts (grid k (2 ^ (h + 1)) q)
  decide (a.1 < 2 ^ h) && decide (a.2 < 2 ^ h) && guards h (q ^ k) b.1 b.2

/-- A successful check proves nonnegativity on the whole orthant. -/
theorem nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (e : Expr k) {h : ℕ} (hc : e.check h = true) (x : Fin k → R) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ e.value x := by
  simp only [check, ← parts_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [value_eq, sub_nonneg]
  apply eval_le_of_coeff_le hx
  exact coeff_le_of_guards (Nat.lt_succ_of_le e.degree_polys.1)
    (Nat.lt_succ_of_le e.degree_polys.2) hc.1.1 hc.1.2 hc.2

/-- Reserve one unit to certify a strict inequality. -/
theorem pos {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (e : Expr k) {h : ℕ} (hc : (e.minus (.lit 1)).check h = true)
    (x : Fin k → R) (hx : ∀ i, 0 ≤ x i) : 0 < e.value x := by
  have he := nonneg _ hc x hx
  rw [value, value, Nat.cast_one, sub_nonneg] at he
  exact one_pos.trans_le he

end Expr

end ManyBody.PolynomialCertificate

end
