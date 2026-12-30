/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# Column estimates in the ordered chamber

Write the ordered counts as partial sums. In the active estimate
subtract one explicit square before testing coefficients.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

def stages {R : Type*} [Add R] (x : Fin 3 → R) : Fin 3 → R :=
  ![x 0, x 0 + x 1, x 0 + x 1 + x 2]

def restSquare {R : Type*} [Add R] [Sub R] [Mul R] (x y t : R) :=
  (x + y) * (x * x - y * y) * (x * x - y * y) * t * t

def orderedSlack {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2] (s : Bool)
    (x y : Fin 3 → R) (t : R) :=
  let b := colSlack s (stages x) (stages y) t
  if s then b else b - restSquare (x 2) (y 2) t

theorem orderedSlack_check (s : Bool) :
    (orderedSlack s inputX inputY inputT).check 26 = true := by
  cases s <;> decide +kernel

theorem colSlack_stages (s : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ colSlack s (stages x) (stages y) t := by
  have he : (orderedSlack s inputX inputY inputT).value (inputs x y t) = orderedSlack s x y t := by
    cases s <;> rfl
  have h := Expr.nonneg _ (orderedSlack_check s) _ (inputs_nonneg hx hy ht)
  rw [he, orderedSlack] at h
  dsimp only at h
  split at h
  · exact h
  · have hr : 0 ≤ restSquare (x 2) (y 2) t := by
      unfold restSquare
      rw [mul_assoc (x 2 + y 2)]
      exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (hx 2) (hy 2))
        (mul_self_nonneg _)) ht) ht
    exact hr.trans (sub_nonneg.mp h)

end LGT.SU3Vertex.LoopChart

end
