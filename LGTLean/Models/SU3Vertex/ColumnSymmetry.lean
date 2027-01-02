/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# Independent permutations of the column sums

Only the column sums and the tilt are invariant under independent
permutations. The common denominator will be compared separately.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- Either adjacent interchange on three counts. -/
def interchange {R : Type*} (b : Bool) (x : Fin 3 → R) :=
  if b then ![x 0, x 2, x 1] else ![x 1, x 0, x 2]

theorem interchange_twice {R : Type*} (b : Bool) (x : Fin 3 → R) :
    interchange b (interchange b x) = x := by
  funext i
  cases b <;> fin_cases i <;> rfl

theorem interchange_nonneg (b : Bool) {x : Fin 3 → ℝ} (hx : 0 ≤ x) :
    0 ≤ interchange b x := by
  intro i
  cases b <;> fin_cases i <;> first | exact hx 0 | exact hx 1 | exact hx 2

def permDifference {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (s reverse b : Bool) (x y : Fin 3 → R) (t : R) :=
  colMass s x y t - if reverse then colMass s y x t else colMass s (interchange b x) y t

theorem permDifference_check (s reverse b : Bool) :
    (permDifference s reverse b inputX inputY inputT).check 28 = true := by
  cases reverse <;> cases s <;> cases b <;> decide +kernel

variable (s b : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

theorem permDifference_nonneg (reverse : Bool) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ permDifference s reverse b x y t := by
  have he : (permDifference s reverse b inputX inputY inputT).value (inputs x y t) =
      permDifference s reverse b x y t := by
    cases reverse <;> cases s <;> cases b <;> rfl
  rw [← he]
  exact Expr.nonneg _ (permDifference_check s reverse b) _ (inputs_nonneg hx hy ht)

theorem colMass_symm (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    colMass s x y t = colMass s y x t := by
  apply le_antisymm
  · exact sub_nonneg.mp (permDifference_nonneg s false true hy hx ht)
  · exact sub_nonneg.mp (permDifference_nonneg s false true hx hy ht)

theorem colMass_interchange (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    colMass s (interchange b x) y t = colMass s x y t := by
  apply le_antisymm
  · exact sub_nonneg.mp (permDifference_nonneg s b false hx hy ht)
  · have h := permDifference_nonneg s b false (interchange_nonneg b hx) hy ht
    rw [permDifference, ite_eq_right (by decide), interchange_twice] at h
    exact sub_nonneg.mp h

end LGT.SU3Vertex.LoopChart

end
