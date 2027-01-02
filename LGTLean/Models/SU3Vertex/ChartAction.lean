/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ClearNormals
import LGTLean.Models.SU3Vertex.BoundaryMinors

/-!
# The determinants of derivatives in the six variables of the chart

The variables of the polynomial ring `Fock` are the bosons `a_c(I)` and `b_c(I)` of two species,
`c : Fin 3`, on the three legs `I : Fin 3` of a trivalent `SU(3)` vertex; derivatives are the
annihilation operators. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). The chart
`chart` maps `Fock` to the polynomials in nine variables `X_IJ` (`PairPoly`). It sets the matrix of
the species `a` to the identity, so that `N_IJ` becomes `X_IJ` and `T_a` becomes `1`, and then sets
the three diagonal variables `X_II` to zero; the last step alone is `off`. It is injective on the
harmonic polynomials of the form `T_a ^ t * F(N)` with `t` fixed.

For a polynomial `F` in the nine variables, `IsVertexPolynomial t w F` says that `T_a ^ t * F(N)` is
harmonic and has `w (false, i)` bosons `a` and `w (true, i)` bosons `b` on each leg `i`. The leg
factors are `r_i = w (false, i) + w (true, i) + 1` (`legFactor w i`). Their product is `H w`.

The determinant of the derivatives of species `b` acts on `T_a ^ t * F(N)` by Cayley's operator
`Ω = det (∂/∂X_IJ)` (`omega`), and the one of species `a` by `Ω` and the minors `M_ij` of two rows
(`minor i j`). Both contain derivatives in the diagonal variables. For harmonic polynomials these
derivatives are determined by the restriction `off F`, so that

  `H w * off (Ω F) = passiveNum w (off F)`,
  `r_i r_j * off (M_ij F) = minorNum w i j k (off F)`,

where `passiveNum w` and `minorNum w i j k` are explicit polynomial differential operators in the
six off-diagonal variables. The second identity holds for distinct `i, j, k`. No assumption on the
degrees in these variables is made, which may be zero.

## Main definitions

* `LGT.SU3Vertex.LoopChart.passiveNum`, `LGT.SU3Vertex.LoopChart.minorNum`: the two operators.

## Main results

* `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.numerator`,
  `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.numerator_minor`: the two identities.
* `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.chart_passive`: the determinant of species `b` in the
  chart.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}

/-- The differential operator in the six off-diagonal variables that represents `H w` times Cayley's
operator `det (∂/∂X_IJ)` on harmonic polynomials of weight `w`. It is obtained from the determinant
by eliminating the derivatives in the diagonal variables. -/
def passiveNum (w : Bool × Fin 3 → ℕ) (F : PairPoly) :=
  let a := C (legFactor w 0)
  let b := C (legFactor w 1)
  let c := C (legFactor w 2)
  C (H w) * (cycle 1 0 2 F + cycle 2 0 1 F) +
    b * c * contract 1 2 (reroute 0 1 2 F) +
    c * a * contract 2 0 (reroute 1 2 0 F) +
    a * b * contract 0 1 (reroute 2 0 1 F) +
    c * reroute 0 1 2 (contract 1 2 F) +
    b * contract 0 1 (reroute 2 0 1 F) +
    c * contract 2 0 (reroute 1 2 0 F) -
    reroute 0 1 2 (reroute 1 2 0 (reroute 2 0 1 F))

/-- The differential operator in the six off-diagonal variables that represents `r_i r_j` times the
minor `M_ij` of the rows `i, j` on harmonic polynomials of weight `w`, with `r_i` the leg factors,
for distinct `i, j, k`. -/
def minorNum (w : Bool × Fin 3 → ℕ) (i j k : Fin 3) (F : PairPoly) :=
  let a := C (legFactor w i)
  let b := C (legFactor w j)
  a * b * diagonalMinor i j k F -
    X (j, i) * X (i, j) *
      (reroute i j k (reroute j k i F) - b * contract i j F) +
    b * X (j, i) * X (i, k) * pderiv (j, k) (reroute i j k F) +
    a * X (j, k) * X (i, j) * pderiv (i, k) (reroute j k i F)

namespace IsVertexPolynomial

variable (h : IsVertexPolynomial t w F)

include h

/-- On harmonic polynomials of weight `w`, `H w` times the restriction of `Ω F` to zero diagonal
variables is `passiveNum w (off F)`, with `Ω` Cayley's operator. -/
theorem numerator :
    C (H w) * off (omega F) = passiveNum w (off F) := by
  have h₁ := h.clear_contract (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have h₂ := h.clear_contract (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have h₃ := h.clear_contract (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  have ht := h.clear_three
  rw [omega, map_sub, map_sub, map_sub, map_add, map_add,
    off_contract (by decide : (1 : Fin 3) ≠ 2), off_contract (by decide : (0 : Fin 3) ≠ 1),
    off_contract (by decide : (0 : Fin 3) ≠ 2), contract_symm 0 2,
    off_cycle (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide),
    off_cycle (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide)]
  simp only [passiveNum, H, map_mul] at ht ⊢
  linear_combination ht - C (legFactor w 1) * C (legFactor w 2) * h₁ -
    C (legFactor w 2) * C (legFactor w 0) * h₂ -
    C (legFactor w 0) * C (legFactor w 1) * h₃

/-- On harmonic polynomials of weight `w`, `r_i r_j` times the restriction of the minor `M_ij F` to
zero diagonal variables is `minorNum w i j k (off F)`. -/
theorem numerator_minor (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (legFactor w i) * C (legFactor w j) * off (minor i j F) = minorNum w i j k (off F) := by
  have h₁ := congrArg (pderiv (j, k)) (h.clear_one hij hik hjk)
  have h₂ := congrArg (pderiv (i, k)) (h.clear_one hjk hij.symm hik.symm)
  simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, map_neg] at h₁ h₂
  rw [off_minor hij hik hjk, minorNum]
  dsimp only
  linear_combination -X (j, i) * X (i, j) * h.clear_two hij hik hjk -
    C (legFactor w j) * X (j, i) * X (i, k) * h₁ -
    C (legFactor w i) * X (j, k) * X (i, j) * h₂

/-- The chart maps the determinant of the derivatives of species `b` of the harmonic polynomial
`T_a ^ t * F(N)` to `(H w)⁻¹ * passiveNum w (off F)`; the statement is multiplied by `H w`. -/
theorem chart_passive :
    C (H w) * chart (tripleDeriv true (pairFun false t F)) = passiveNum w (off F) := by
  rw [passive, chart_pairFun, h.numerator]

end IsVertexPolynomial

end LGT.SU3Vertex.LoopChart

end
