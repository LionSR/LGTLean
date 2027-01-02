/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TurnValues
import LGTLean.Models.SU3Vertex.ChartAction

/-!
# The annihilation operator `T_B` on an eigenvector of the link numbers

Let `N_IJ = ∑_c a_c(I) b_c(J)` be the pairings of the bosons of the two species `a`, `b` on the legs
`I`, `J` of a trivalent `SU(3)` vertex, and `T_a` the determinant of the nine bosons of species `a`.
Harmonic polynomials are those annihilated by the three operators `∑_c ∂_{a_c(I)} ∂_{b_c(I)}`. The
pairings are represented by nine variables `X_IJ`. For a polynomial `F` in the nine variables,
`IsVertexPolynomial t w F` says that `T_a ^ t * F(N)` is harmonic and has `w (false, i)` bosons `a`
and `w (true, i)` bosons `b` on each leg `i`. The leg factors are
`r_i = w (false, i) + w (true, i) + 1` (`legFactor w i`). On such a polynomial the determinant of
the derivatives of species `b`, which is the annihilation operator `T_B` of the vertex, is
represented by the operator `passiveNum w` in the six off-diagonal variables, after multiplication
with `r_0 r_1 r_2`.

The predicate `Powers s i j k x y F` says that `F` is an eigenvector, or zero, of the number
operators `X_m ∂_m` of the six directed links, with the eigenvalue `x l` on the link of orientation
`s` opposite the vertex `l` and `y l` on the reversed link. The orientation `false` is the circuit
`i → j → k → i`. For an orientation `s`, `loop s i j k` is the product of the three link variables
of the circuit and `cut s i j k` the product of the three corresponding derivatives.

On an eigenvector `F` with the eigenvalues `x` on the circuit `0 → 1 → 2 → 0` and `y` on the reverse
one, `passiveNum w F` has four terms, two for each orientation:

  `near r x y * cut false F - loop true * cut false (cut false F)`

and the same with the orientations and `x`, `y` exchanged. Here `near r x y` is an explicit
polynomial. So `T_B` removes a circuit, or removes two circuits of one orientation and adds one of
the other. The number of complete circuits does not enter the form of the result.

## Main definitions

* `LGT.SU3Vertex.LoopChart.near`: the coefficient of the removal of one circuit.
* `LGT.SU3Vertex.LoopChart.descent`: the two terms for one orientation.

## Main results

* `LGT.SU3Vertex.LoopChart.Powers.passive_expansion`: the formula above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- The coefficient of the removal of one circuit in `r_0 r_1 r_2 T_B`, where `r` are the leg
factors, `x` the numbers of links on the removed circuit, and `y` those on the reverse one. -/
def near {R : Type*} [Add R] [Sub R] [Mul R] [One R] (r x y : Fin 3 → R) : R :=
  r 0 * r 1 * r 2 +
    r 1 * r 2 * (y 0 + 1) + r 2 * r 0 * (y 1 + 1) + r 0 * r 1 * (y 2 + 1) +
    r 2 * y 0 + r 1 * (y 2 + 1) + r 2 * (y 1 + 1) -
    (x 0 - 1) * (y 1 + 1) * (y 2 + 1) - x 1 * y 0 * (y 2 + 1) - (x 2 + 1) * y 0 * y 1

/-- The two terms of `r_0 r_1 r_2 T_B` that remove links of orientation `s`:
`near r x y * cut s F - loop (!s) * cut s (cut s F)`. -/
def descent (s : Bool) (r x y : Fin 3 → ℂ) (F : PairPoly) : PairPoly :=
  C (near r x y) * cut s 0 1 2 F - loop (!s) 0 1 2 * cut s 0 1 2 (cut s 0 1 2 F)

/-- The two products of derivatives along the circuits through `i, j, k`, as they occur in the
determinant of derivatives, are `cut false` and `cut true`. -/
theorem cycle_cut (i j k : Fin 3) (F : PairPoly) :
    cycle j i k F + cycle k i j F = cut false i j k F + cut true i j k F := by
  simp only [cycle, cut, arrow, Bool.false_eq_true, ite_true, ite_false, pderiv_comm, add_comm]

/-- **The action of `r_0 r_1 r_2 T_B`** in the six off-diagonal variables on an eigenvector of the
link numbers, with `r` the leg factors of the weight `w`: the sum of `descent` for the two
orientations. -/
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
