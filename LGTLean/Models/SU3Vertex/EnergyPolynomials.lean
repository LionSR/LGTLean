/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# Energy left after cancellation of the outer diagonal

The same nearest coefficient absorbs the two possible central
coefficients, on either side of the edge. The two extra terms on the
right cover the incoming coefficients from the opposite direction.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

section Raw

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

/-- Allowance for the two terms entering from smaller indices. -/
def leftCost := volume (y + 1 + 1) * edgeValue s (y + 1 + 1) x t

/-- Allowance for the two terms entering from larger indices. -/
def rightCost := volume (y + 1) * edgeValue s (y + 1) (x + 1 + 1) t

def residual (before plus : Bool) :=
  let h := unitScale (x + 1) y t
  let p := edgeValue s (x + 1) y t
  let d := if before then siteValue s x (y + 1) t else siteValue s (x + 1) y t
  (if plus then 2 * h * p + (2 + 2 : R) * d - 2 * h * h
    else 2 * h * p - (2 + 2 : R) * d) - (leftCost s x y t + rightCost s x y t)

end Raw

theorem residual_check (s before plus : Bool) :
    ((residual s inputX inputY inputT before plus).minus (.lit 1)).check 28 = true := by
  cases s <;> cases before <;> cases plus <;> decide +kernel

theorem residual_pos (s before plus : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < residual s x y t before plus := by
  have he : (residual s inputX inputY inputT before plus).value (inputs x y t) =
      residual s x y t before plus := by
    cases s <;> cases before <;> cases plus <;> rfl
  rw [← he]
  exact Expr.pos _ (residual_check s before plus) _ (inputs_nonneg hx hy ht)

private theorem abs_estimate {d h p c : ℝ}
    (ha : 0 < 2 * h * p + (2 + 2) * d - 2 * h * h - c)
    (hb : 0 < 2 * h * p - (2 + 2) * d - c) :
    (h / 2) ^ 2 + |d - (h / 2) ^ 2| + c / 4 < h / 2 * p := by
  rcases le_total (d - (h / 2) ^ 2) 0 with hl | hl
  · rw [abs_of_nonpos hl]
    linarith only [ha]
  · rw [abs_of_nonneg hl]
    linarith only [hb]

theorem edge_energy (s before : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    let c := leftCost s x y t + rightCost s x y t
    let h := unitScale (x + 1) y t / 2
    let d := if before then siteValue s x (y + 1) t else siteValue s (x + 1) y t
    h ^ 2 + |d - h ^ 2| + c / 4 < h * edgeValue s (x + 1) y t :=
  abs_estimate (residual_pos s before true hx hy ht) (residual_pos s before false hx hy ht)

end LGT.SU3Vertex.LoopChart

end
