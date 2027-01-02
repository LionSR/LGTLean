/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# Growth of a nearest coefficient

Both comparisons with a translated triple and a lower bound by half
the common scale reduce to degree-three polynomials.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

def growth {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (s shift right : Bool) (x y : Fin 3 → R) (t : R) :=
  if shift then
    (if right then edgeValue s x (y + 1) t else edgeValue s (x + 1) y t) -
      edgeValue s x y t
  else 2 * edgeValue s x y t - unitScale x y t

theorem growth_check (s shift right : Bool) :
    ((growth s shift right inputX inputY inputT).minus (.lit 1)).check 20 = true := by
  cases s <;> cases shift <;> cases right <;> decide +kernel

variable (s : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

theorem growth_pos (shift right : Bool) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 < growth s shift right x y t := by
  have he : (growth s shift right inputX inputY inputT).value (inputs x y t) =
      growth s shift right x y t := by
    cases s <;> cases shift <;> cases right <;> rfl
  rw [← he]
  exact Expr.pos _ (growth_check s shift right) _ (inputs_nonneg hx hy ht)

theorem edge_left (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    edgeValue s x y t < edgeValue s (x + 1) y t :=
  sub_pos.mp (growth_pos s true false hx hy ht)

theorem edge_right (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    edgeValue s x y t < edgeValue s x (y + 1) t :=
  sub_pos.mp (growth_pos s true true hx hy ht)

theorem edge_scale (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    unitScale x y t / 2 < edgeValue s x y t :=
  (div_lt_iff₀' (by norm_num)).mpr (sub_pos.mp (growth_pos s false false hx hy ht))

end LGT.SU3Vertex.LoopChart

end
