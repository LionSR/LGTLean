/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CapelliShift

/-!
# The determinant of derivatives of the species with unpaired determinants

The variables of the polynomial ring `Fock` are the bosons `a_c(I)` and `b_c(I)` of two species,
`c : Fin 3`, on the three legs `I : Fin 3` of a trivalent `SU(3)` vertex; derivatives are the
annihilation operators. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). The chart
`chart` maps `Fock` to the polynomials in nine variables `X_IJ` (`PairPoly`). It sets the matrix of
the species `a` to the identity, so that `N_IJ` becomes `X_IJ` and `T_a` becomes `1`, and then sets
the three diagonal variables `X_II` to zero; the last step alone is `off`. It is injective on the
harmonic polynomials of the form `T_a ^ t * F(N)` with `t` fixed.

The annihilation operator `T_A` acts on harmonic polynomials as the determinant of the derivatives
of species `a` (`tripleDeriv false`). This file computes it on `T_a ^ t * F(N)`, for `F` a
polynomial in the nine variables. By Capelli's identity the result is the one for `t = 0`, which is
given by Cayley's operator `Ω = det (∂/∂X_IJ)` (`omega`), plus `t` times an operator of second
order:

  `chart (tripleDeriv false (T_a ^ t * F(N)))`
  `  = (X_01 X_12 X_20 + X_10 X_21 X_02) off (Ω F) + t off (L_t F)`,

  `L_t = ∑_{i<j} M_ij + (t + 1) ∑_{I,J} X_IJ ∂_IJ + (t + 1) (t + 2)` (`correction t`),

where `M_ij = ∑_{a,b} (X_ia X_jb - X_ja X_ib) ∂_ia ∂_jb` (`minor i j`) is the sum of the two-by-two
minors of the rows `i, j` times the corresponding derivatives.

## Main definitions

* `LGT.SU3Vertex.LoopChart.minor`, `LGT.SU3Vertex.LoopChart.correction`: the operators `M_ij` and
  `L_t`.

## Main results

* `LGT.SU3Vertex.LoopChart.chart_active`: the formula above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}

/-- The operator `∑_{a,b} (X_ia X_jb - X_ja X_ib) ∂_ia ∂_jb`: the two-by-two minors of the rows
`i, j` of the matrix of variables times the corresponding derivatives. -/
def minor (i j : Fin 3) (F : PairPoly) :=
  ∑ a, ∑ b, (X (i, a) * X (j, b) - X (j, a) * X (i, b)) *
    pderiv (i, a) (pderiv (j, b) F)

/-- The operator `L_t = ∑_{i<j} M_ij + (t + 1) ∑_{I,J} X_IJ ∂_IJ + (t + 1) (t + 2)`, with
`M_ij = minor i j`. It is the coefficient of `t` in Capelli's identity for `T_a ^ t * F(N)`. -/
def correction (t : ℕ) (F : PairPoly) :=
  minor 0 1 F + minor 1 2 F + minor 0 2 F +
    (t + 1 : PairPoly) * (rowOp 0 0 0 F + rowOp 0 1 1 F + rowOp 0 2 2 F) +
    (t + 1 : PairPoly) * (t + 2 : PairPoly) * F

theorem row_zero (l i : Fin 3) (F : PairPoly) :
    rowOp 0 l i F = ∑ a, X (l, a) * pderiv (i, a) F := by simp [rowOp]

/-- The normal ordering of a product of two row operators `∑_a X_la ∂_ia` and `∑_b X_mb ∂_jb`. -/
theorem row_product (l i m j : Fin 3) (F : PairPoly) :
    rowOp 0 l i (rowOp 0 m j F) =
      (∑ a, ∑ b, X (l, a) * X (m, b) * pderiv (i, a) (pderiv (j, b) F)) +
      if m = i then rowOp 0 l j F else 0 := by
  simp only [row_zero, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib, mul_assoc, pderiv_X, Pi.single_apply, Prod.mk.injEq]
  split
  next he => simp [he, mul_ite]
  next he => simp [he]

/-- The minor of the rows `i ≠ j` as a combination of products of row operators `∑_a X_la ∂_ia`,
which is the form in which it occurs in Capelli's identity. -/
theorem minor_eq (h : i ≠ j) (F : PairPoly) :
    rowOp 0 i i (rowOp 0 j j F) - rowOp 0 j i (rowOp 0 i j F) + rowOp 0 j j F =
    minor i j F := by
  rw [row_product, row_product, ite_eq_right h.symm, ite_eq_left rfl, add_zero,
    sub_add_eq_sub_sub, sub_add_cancel]
  simp only [minor, sub_mul, Finset.sum_sub_distrib]

theorem minor_pairEval (h : i ≠ j) (F : PairPoly) :
    pairMinor false i j (pairEval false F) = pairEval false (minor i j F) := by
  have hr (l k : Fin 3) (G : PairPoly) :
      replaceLeg false l k (pairEval false G) = pairEval false (rowOp 0 l k G) := by
    simpa [pairFun_apply] using replaceLeg_pairFun false 0 l k G
  simp only [pairMinor, hr, ← map_sub, ← map_add, minor_eq h]

/-- The operator of second order in Capelli's identity for species `a` maps `F(N)` to `(L_t F)(N)`,
with `L_t = correction t`. -/
theorem lowerCapelli_pairEval (t : ℕ) (F : PairPoly) :
    lowerCapelli false t (pairEval false F) = pairEval false (correction t F) := by
  have hr (l : Fin 3) :
      replaceLeg false l l (pairEval false F) = pairEval false (rowOp 0 l l F) := by
    simpa [pairFun_apply] using replaceLeg_pairFun false 0 l l F
  rw [lowerCapelli, minor_pairEval (by decide : (0 : Fin 3) ≠ 1),
    minor_pairEval (by decide : (1 : Fin 3) ≠ 2), minor_pairEval (by decide : (0 : Fin 3) ≠ 2)]
  simp only [hr, correction, map_add, map_mul, map_natCast, map_one, map_ofNat]

/-- **The determinant of the derivatives of species `a` in the six variables of the chart.** On
`T_a ^ t * F(N)` it is the product of `X_01 X_12 X_20 + X_10 X_21 X_02` and the restriction of
`Ω F`, with `Ω` Cayley's operator, plus `t` times the restriction of `correction t F`. -/
theorem chart_active (t : ℕ) (F : PairPoly) :
    chart (tripleDeriv false (pairFun false t F)) =
      boundaryDet * off (omega F) + (t : PairPoly) * off (correction t F) := by
  have he := congrArg chart (capelli_shift false t (pairEval false F))
  rw [pairFun_apply]
  simpa only [map_mul, map_add, map_natCast, map_pow, chart_triple, one_pow, one_mul,
    active_zero, chart_triple_other, lowerCapelli_pairEval, chart_pairEval] using he

end LGT.SU3Vertex.LoopChart

end
