/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PowerMode
import LGTLean.Models.SU3Vertex.HarmonicTrace

/-!
# Normal ordering of three reroutings

Of the eight choices of orientations only the two parallel products
differentiate twice around a loop. The others cost a single circuit
and three number operators.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- Remove the two links that visit a vertex, then join the path across it. -/
def turn (s : Bool) (i j k : Fin 3) (F : PairPoly) :=
  X (arrow (!s) j k) * pderiv (arrow s k i) (pderiv (arrow s i j) F)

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
theorem contract_turn :
    contract j k (turn s i j k F) =
      number (arrow (!s) j k) (cut s i j k F) + cut s i j k F := by
  cases s <;>
    simp [turn, contract, cut, number, arrow, Derivation.leibniz,
      hjk, hjk.symm, pderiv_comm]

theorem turn_contract :
    turn s i j k (contract j k F) =
      number (arrow (!s) j k) (cut s i j k F) := by
  cases s <;>
    simp [turn, contract, cut, number, arrow, pderiv_comm]

include hij hik hjk

theorem turn_parallel :
    turn s i j k (turn s j k i (turn s k i j F)) =
      loop (!s) i j k * cut s i j k (cut s i j k F) := by
  cases s <;>
    simp [turn, cut, loop, arrow, Derivation.leibniz,
      hij, hik, hjk, hij.symm, hik.symm, hjk.symm, pderiv_comm] <;> ring

omit hjk in
theorem turn_first :
    turn (!s) i j k (turn s j k i (turn s k i j F)) =
      number (arrow s j k)
        (number (arrow (!s) k i) (number (arrow (!s) i j) (cut s i j k F) + cut s i j k F) +
          (number (arrow (!s) i j) (cut s i j k F) + cut s i j k F)) := by
  cases s <;>
    simp [turn, cut, number, arrow, Derivation.leibniz,
      hij, hik, hij.symm, hik.symm, pderiv_comm]

theorem turn_second :
    turn s i j k (turn (!s) j k i (turn s k i j F)) =
      number (arrow (!s) j k)
        (number (arrow s k i) (number (arrow (!s) i j) (cut s i j k F) + cut s i j k F) +
          (number (arrow (!s) i j) (cut s i j k F) + cut s i j k F)) := by
  cases s <;>
    simp [turn, cut, number, arrow, Derivation.leibniz,
      hij, hjk, hij.symm, hik.symm, pderiv_comm]

theorem turn_third :
    turn s i j k (turn s j k i (turn (!s) k i j F)) =
      number (arrow (!s) j k) (number (arrow (!s) k i)
        (number (arrow s i j) (cut s i j k F) + cut s i j k F + cut s i j k F)) := by
  cases s <;>
    simp [turn, cut, number, arrow, Derivation.leibniz,
      hij, hik, hjk, hij.symm, hik.symm, hjk.symm, pderiv_comm]

end LGT.SU3Vertex.LoopChart

end
