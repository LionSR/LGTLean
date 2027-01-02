/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PowerMode
import LGTLean.Models.SU3Vertex.HarmonicTrace

/-!
# Products of operators that reroute a path at a vertex

In the polynomial ring in nine variables `X_IJ`, `I, J : Fin 3`, where `X_IJ` stands for a directed
link `I → J` between two legs of a vertex, let `n_m = X_m ∂_m` be the number operator of a link
(`number m`). The links between distinct `i, j, k` form two circuits; the orientation `false` is
`i → j → k → i`, and `arrow s i j` is the link between `i` and `j` of orientation `s`. For an
orientation `s`, `loop s i j k` is the product of the three link variables of the circuit and
`cut s i j k` the product of the three corresponding derivatives.

For a vertex `i` and an orientation `s` the operator `turn s i j k` removes the two links of
orientation `s` at `i` and adds the link between `j` and `k` of the reverse orientation, which joins
the same end points: for `s = false` it is `X_kj ∂_ki ∂_ij`. The sum over the two orientations is
`reroute i j k`.

A product of three reroutings, one at each vertex, is a sum of eight products of turns. If the three
orientations agree, the product is `loop (!s) * cut s * cut s` (`turn_parallel`). Otherwise two of
the orientations are `s`, and the product is `cut s` followed by a polynomial of degree three in the
number operators (`turn_first`, `turn_second`, `turn_third`, according to the position of the third
one).

## Main definitions

* `LGT.SU3Vertex.LoopChart.turn`: the rerouting for one orientation.

## Main results

* `LGT.SU3Vertex.LoopChart.turn_parallel`, `LGT.SU3Vertex.LoopChart.turn_first`,
  `LGT.SU3Vertex.LoopChart.turn_second`, `LGT.SU3Vertex.LoopChart.turn_third`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- Removal of the two links of orientation `s` at the vertex `i`, and multiplication by the link
between `j` and `k` of the reverse orientation, which joins the same end points. -/
def turn (s : Bool) (i j k : Fin 3) (F : PairPoly) :=
  X (arrow (!s) j k) * pderiv (arrow s k i) (pderiv (arrow s i j) F)

/-- The rerouting at the vertex `i` is the sum of its parts for the two orientations. -/
theorem reroute_eq (i j k : Fin 3) (F : PairPoly) :
    reroute i j k F = turn false i j k F + turn true i j k F := by
  simp only [reroute, turn, arrow, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
    ite_false, pderiv_comm, add_comm]

theorem turn_add (s : Bool) (i j k : Fin 3) (F G : PairPoly) :
    turn s i j k (F + G) = turn s i j k F + turn s i j k G := by
  simp only [turn, map_add, mul_add]

theorem contract_add (j k : Fin 3) (F G : PairPoly) :
    contract j k (F + G) = contract j k F + contract j k G := by
  simp only [contract, map_add]

variable {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
  (s : Bool) (F : PairPoly)

include hjk in
/-- The operator `∂_jk ∂_kj` after a turn of orientation `s` at `i` is `(n + 1) cut s`, with `n` the
number operator of the link between `j` and `k` of the reverse orientation. -/
theorem contract_turn :
    contract j k (turn s i j k F) =
      number (arrow (!s) j k) (cut s i j k F) + cut s i j k F := by
  cases s <;>
    simp [turn, contract, cut, number, arrow, Derivation.leibniz,
      hjk, hjk.symm, pderiv_comm]

/-- A turn of orientation `s` at `i` after `∂_jk ∂_kj` is `n cut s`, with `n` the number operator of
the link between `j` and `k` of the reverse orientation. -/
theorem turn_contract :
    turn s i j k (contract j k F) =
      number (arrow (!s) j k) (cut s i j k F) := by
  cases s <;>
    simp [turn, contract, cut, number, arrow, pderiv_comm]

include hij hik hjk

/-- Three turns of the same orientation `s`, one at each vertex, remove two circuits of orientation
`s` and add one of the reverse orientation. -/
theorem turn_parallel :
    turn s i j k (turn s j k i (turn s k i j F)) =
      loop (!s) i j k * cut s i j k (cut s i j k F) := by
  cases s <;>
    simp [turn, cut, loop, arrow, Derivation.leibniz,
      hij, hik, hjk, hij.symm, hik.symm, hjk.symm, pderiv_comm] <;> ring

omit hjk in
/-- Three turns at `i`, `j`, `k`, of which the one at `i`, applied last, has the orientation
opposite to the others: the circuit of orientation `s` is removed, with a polynomial in number
operators as coefficient. -/
theorem turn_first :
    turn (!s) i j k (turn s j k i (turn s k i j F)) =
      number (arrow s j k)
        (number (arrow (!s) k i) (number (arrow (!s) i j) (cut s i j k F) + cut s i j k F) +
          (number (arrow (!s) i j) (cut s i j k F) + cut s i j k F)) := by
  cases s <;>
    simp [turn, cut, number, arrow, Derivation.leibniz,
      hij, hik, hij.symm, hik.symm, pderiv_comm]

/-- Three turns at `i`, `j`, `k`, of which the one at `j` has the orientation opposite to the
others: the circuit of orientation `s` is removed, with a polynomial in number operators as
coefficient. -/
theorem turn_second :
    turn s i j k (turn (!s) j k i (turn s k i j F)) =
      number (arrow (!s) j k)
        (number (arrow s k i) (number (arrow (!s) i j) (cut s i j k F) + cut s i j k F) +
          (number (arrow (!s) i j) (cut s i j k F) + cut s i j k F)) := by
  cases s <;>
    simp [turn, cut, number, arrow, Derivation.leibniz,
      hij, hjk, hij.symm, hik.symm, pderiv_comm]

/-- Three turns at `i`, `j`, `k`, of which the one at `k`, applied first, has the orientation
opposite to the others: the circuit of orientation `s` is removed, with a polynomial in number
operators as coefficient. -/
theorem turn_third :
    turn s i j k (turn s j k i (turn (!s) k i j F)) =
      number (arrow (!s) j k) (number (arrow (!s) k i)
        (number (arrow s i j) (cut s i j k F) + cut s i j k F + cut s i j k F)) := by
  cases s <;>
    simp [turn, cut, number, arrow, Derivation.leibniz,
      hij, hik, hjk, hij.symm, hik.symm, hjk.symm, pderiv_comm]

end LGT.SU3Vertex.LoopChart

end
