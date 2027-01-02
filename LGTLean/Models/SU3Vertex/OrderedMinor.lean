/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PowerMode
import LGTLean.Models.SU3Vertex.BoundaryMinors

/-!
# Normal ordering of the terms of a two-by-two minor

In the polynomial ring in nine variables `X_IJ`, `I, J : Fin 3`, where `X_IJ` stands for a directed
link `I → J` between two legs of a vertex, let `n_ab = X_ab ∂_ab` be the number operator of a link
(`number (a, b)`), `∂_ij ∂_ji` the operator `contract i j`, and
`R_i = X_jk ∂_ik ∂_ji + X_kj ∂_ij ∂_ki` the operator `reroute i j k`. For an orientation `s`,
`loop s i j k` is the product of the three link variables of the circuit and `cut s i j k` the
product of the three corresponding derivatives. The orientation `false` is the circuit
`i → j → k → i`.

For distinct `i, j, k` this file writes the products that occur in the minor of the rows `i, j` in
the annihilation operator of the vertex in normal order: as a polynomial in the number operators,
plus terms `loop true * cut false` and `loop false * cut true`, which replace one complete circuit
by the reverse one. For example

  `X_ji X_ik ∂_jk R_i = loop true * cut false + n_ik n_ji (n_jk + 1)`.

## Main results

* `LGT.SU3Vertex.LoopChart.cross_left`, `LGT.SU3Vertex.LoopChart.cross_right`,
  `LGT.SU3Vertex.LoopChart.cross_both`: the normal ordering of the three products with one or two
  operators `R`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : PairPoly)

include hij hik hjk

/-- The part of the minor of the rows `i, j` that preserves all exponents, in terms of number
operators: `n_ij n_ji + n_ij n_jk + n_ik n_ji`. -/
theorem diagonalMinor_eq :
    diagonalMinor i j k F = number (i, j) (number (j, i) F) + number (i, j) (number (j, k) F) +
      number (i, k) (number (j, i) F) := by
  simp [diagonalMinor, doubleCount, number, Derivation.leibniz,
    hij, hik, hij.symm, hjk.symm]
  ring

omit hik hjk in
/-- `X_ji X_ij ∂_ij ∂_ji = n_ij n_ji`. -/
theorem contract_number :
    X (j, i) * X (i, j) * contract i j F = number (i, j) (number (j, i) F) := by
  simp [contract, number, Derivation.leibniz,
    hij, hij.symm]
  ring

/-- `X_ji X_ik ∂_jk R_i = loop true * cut false + n_ik n_ji (n_jk + 1)`, with `R_i = reroute i j k`.
-/
theorem cross_left :
    X (j, i) * X (i, k) * pderiv (j, k) (reroute i j k F) =
      loop true i j k * cut false i j k F + number (i,
        k) (number (j, i) (number (j, k) F + F)) := by
  simp [reroute, loop, cut, arrow, number, Derivation.leibniz,
    hik, hjk, hij.symm, hik.symm, hjk.symm, pderiv_comm]
  ring

/-- `X_jk X_ij ∂_ik R_j = loop false * cut true + n_jk n_ij (n_ik + 1)`, with `R_j = reroute j k i`.
-/
theorem cross_right :
    X (j, k) * X (i, j) * pderiv (i, k) (reroute j k i F) =
      loop false i j k * cut true i j k F + number (j,
        k) (number (i, j) (number (i, k) F + F)) := by
  simp [reroute, loop, cut, arrow, number, Derivation.leibniz,
    hij, hik, hjk, hik.symm, hjk.symm, pderiv_comm]
  ring

/-- The normal ordering of `X_ji X_ij R_i R_j`: each of the two terms that replace a circuit by the
reverse one has a number operator as a factor. -/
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
