/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CutLoops

/-!
# Pentadiagonal factors for the seventh Casimir

The positive spectrum of the operator in arXiv:2407.19181v2, Eq. (67),
can be studied on the shorter chain by moving both creators to the
right. Here we compute the two resulting creation and annihilation
pairs in chart coordinates. The outer coefficient, before restoring the
ordinary factorials, is exactly minus one in both factors.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

section Scalars

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (r x y : Fin 3 → R)

/-- Nearest entry of the active factor at excess `u`. -/
def activeNear (u : R) := near r x y - volume (x - 1) + u * drift r x

/-- Central entry of the active factor. -/
def activeCenter (u : R) :=
  near r x y * volume x + near r y x * volume y + u * stay r x y u

/-- Nearest entry of the opposite factor. -/
def passiveNear := near r x (y + 1) - volume (x + 1)

/-- Central entry of the opposite factor. -/
def passiveCenter :=
  near r (x + 1) y * volume (x + 1) + near r (y + 1) x * volume (y + 1)

end Scalars

/-- Three free coefficients determine the whole five-term action. -/
def five (d l u : ℂ) (F : PairPoly) :=
  C d * F + (C l * shift false F - shift false (shift false F)) +
    (C u * shift true F - shift true (shift true F))

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}
variable {x y : Fin 3 → ℂ}

theorem IsVertexPolynomial.active_value (h : IsVertexPolynomial t w F)
    (g : Powers false 0 1 2 x y (off F)) :
    C (H w) * chart (tripleDeriv false (pairFun false t F)) =
      five (activeCenter (legFactor w) x y t) (activeNear (legFactor w) x y t)
        (activeNear (legFactor w) y x t) (off F) := by
  have g' : Powers true 0 1 2 y x (off F) := g.flip
  rw [chart_active, mul_add, mul_left_comm, h.numerator, g.passive_expansion, mul_add,
    g.boundary_descent, g'.boundary_descent, mul_left_comm (C (H w)), h.correction_value g]
  simp only [five, activeCenter, activeNear, map_add, map_sub, map_mul, map_natCast]
  ring

theorem IsVertexPolynomial.passive_value (h : IsVertexPolynomial t w F)
    (g : Powers false 0 1 2 x y (off F)) :
    C (H w) * chart (tripleDeriv true (pairFun false t F)) =
      descent false (legFactor w) x y (off F) + descent true (legFactor w) y x (off F) := by
  rw [h.chart_passive, g.passive_expansion]

theorem Powers.passive_pair (g : Powers false 0 1 2 x y F) (r : Fin 3 → ℂ) :
    (descent false r (x + 1) y (loop false 0 1 2 * F) +
      descent true r y (x + 1) (loop false 0 1 2 * F)) +
    (descent false r x (y + 1) (loop true 0 1 2 * F) +
      descent true r (y + 1) x (loop true 0 1 2 * F)) =
    five (passiveCenter r x y) (passiveNear r x y) (passiveNear r y x) F := by
  have g' : Powers true 0 1 2 y x F := g.flip
  have hx := g.created_descent r
  have hy := g'.created_descent r
  rw [Bool.not_false] at hx
  rw [Bool.not_true] at hy
  rw [add_add_add_comm, hx, add_comm (descent true r _ _ _), hy, five, passiveCenter,
    passiveNear, passiveNear, map_add, add_mul]
  abel

end LGT.SU3Vertex.LoopChart

end
