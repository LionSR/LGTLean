/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TurnValues
import LGTLean.Models.SU3Vertex.ChartAction

/-!
# Four terms for the annihilator of the opposite species

Three leg factors clear the denominator. The two outer coefficients
are pure falling factorials. These formulas are independent of the
length of the loop chain.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- Coefficient of a single downward circuit with the three leg factors
`r` cleared. The link counts on the circuit are `x`, those in reverse `y`. -/
def near {R : Type*} [Add R] [Sub R] [Mul R] [One R] (r x y : Fin 3 → R) : R :=
  r 0 * r 1 * r 2 +
    r 1 * r 2 * (y 0 + 1) + r 2 * r 0 * (y 1 + 1) + r 0 * r 1 * (y 2 + 1) +
    r 2 * y 0 + r 1 * (y 2 + 1) + r 2 * (y 1 + 1) -
    (x 0 - 1) * (y 1 + 1) * (y 2 + 1) - x 1 * y 0 * (y 2 + 1) - (x 2 + 1) * y 0 * y 1

/-- The two contributions for a fixed orientation. -/
def descent (s : Bool) (r x y : Fin 3 → ℂ) (F : PairPoly) : PairPoly :=
  C (near r x y) * cut s 0 1 2 F - loop (!s) 0 1 2 * cut s 0 1 2 (cut s 0 1 2 F)

theorem cycle_cut (i j k : Fin 3) (F : PairPoly) :
    cycle j i k F + cycle k i j F = cut false i j k F + cut true i j k F := by
  simp only [cycle, cut, arrow, Bool.false_eq_true, ite_true, ite_false, pderiv_comm, add_comm]

theorem Powers.passive_expansion {x y : Fin 3 → ℂ} {F : PairPoly}
    (h : Powers false 0 1 2 x y F) (w : Bool × Fin 3 → ℕ) :
    passiveNum w F = descent false (legFactor w) x y F + descent true (legFactor w) y x F := by
  have ha : (0 : Fin 3) ≠ 1 := by decide
  have hb : (0 : Fin 3) ≠ 2 := by decide
  have hc : (1 : Fin 3) ≠ 2 := by decide
  have g : Powers true 0 1 2 y x F := h.flip
  simp only [passiveNum, cycle_cut, reroute_eq, contract_add, turn_add]
  rw [h.contract_turn_eq ha hb hc, g.contract_turn_eq ha hb hc,
    h.rot.contract_turn_eq hc ha.symm hb.symm, g.rot.contract_turn_eq hc ha.symm hb.symm,
    h.rot.rot.contract_turn_eq hb.symm hc.symm ha, g.rot.rot.contract_turn_eq hb.symm hc.symm ha,
    h.turn_contract_eq ha hb hc, g.turn_contract_eq ha hb hc,
    turn_parallel ha hb hc false, turn_parallel ha hb hc true]
  have h0 := h.turn_first_eq ha hb hc
  have h1 := h.turn_second_eq ha hb hc
  have h2 := h.turn_third_eq ha hb hc
  have g0 := g.turn_first_eq ha hb hc
  have g1 := g.turn_second_eq ha hb hc
  have g2 := g.turn_third_eq ha hb hc
  simp only [Bool.not_true, Bool.not_false] at h0 h1 h2 g0 g1 g2
  rw [h0, h1, h2, g0, g1, g2]
  simp only [descent, H, near, Bool.not_false, Bool.not_true, cut_rot _ 1 2 0, cut_rot _ 0 1 2,
    map_add, map_sub, map_mul, map_one]
  ring

end LGT.SU3Vertex.LoopChart

end
