/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PowerMode
import LGTLean.Models.SU3Vertex.BoundaryMinors

/-!
# Normal ordering of the terms in a two-row minor

Both mixed orientations leave the link powers unchanged.
The other two shift them by exactly one circuit.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : PairPoly)

include hij hik hjk

theorem diagonalMinor_eq :
    diagonalMinor i j k F = number (i, j) (number (j, i) F) + number (i, j) (number (j, k) F) +
      number (i, k) (number (j, i) F) := by
  simp [diagonalMinor, doubleCount, number, Derivation.leibniz,
    hij, hik, hij.symm, hjk.symm]
  ring

omit hik hjk in
theorem contract_number :
    X (j, i) * X (i, j) * contract i j F = number (i, j) (number (j, i) F) := by
  simp [contract, number, Derivation.leibniz,
    hij, hij.symm]
  ring

theorem cross_left :
    X (j, i) * X (i, k) * pderiv (j, k) (reroute i j k F) =
      loop true i j k * cut false i j k F + number (i,
        k) (number (j, i) (number (j, k) F + F)) := by
  simp [reroute, loop, cut, arrow, number, Derivation.leibniz,
    hik, hjk, hij.symm, hik.symm, hjk.symm, pderiv_comm]
  ring

theorem cross_right :
    X (j, k) * X (i, j) * pderiv (i, k) (reroute j k i F) =
      loop false i j k * cut true i j k F + number (j,
        k) (number (i, j) (number (i, k) F + F)) := by
  simp [reroute, loop, cut, arrow, number, Derivation.leibniz,
    hij, hik, hjk, hik.symm, hjk.symm, pderiv_comm]
  ring

theorem cross_both :
    X (j, i) * X (i, j) * reroute i j k (reroute j k i F) =
      loop true i j k * number (i, j) (cut false i j k F) +
      loop false i j k * number (j, i) (cut true i j k F) +
      number (i, j) (number (j, i)
        (number (k, j) (number (k, i) F + F) + number (j, k) (number (i, k) F + F))) := by
  simp [reroute, loop, cut, arrow, number, Derivation.leibniz,
    hij, hik, hij.symm, hik.symm, hjk.symm, pderiv_comm]
  ring

end LGT.SU3Vertex.LoopChart

end
