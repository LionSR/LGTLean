/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PassiveTriple
import LGTLean.Models.SU3Vertex.SwapSpecies

/-!
# The two determinants on polynomials in the pairings

The variables of the polynomial ring `Fock` are the bosons `a_c(I)` and `b_c(I)` of two species,
`c : Fin 3`, on the three legs `I : Fin 3` of a trivalent `SU(3)` vertex; derivatives are the
annihilation operators. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). Let `F` be a
polynomial in nine variables `X_IJ` and `F(N)` its value at the pairings (`pairEval false F`). With
Cayley's operator `Ω = det (∂/∂X_IJ)` (`omega`), the determinants of the derivatives of the two
species act by

  `tripleDeriv true (F(N)) = T_a * (Ω F)(N)`, `tripleDeriv false (F(N)) = T_b * (Ω F)(N)`.

The second formula follows from the first, since the exchange of the species transposes the matrix
`N`, and `Ω` commutes with the transposition of the variables (`flip`).

The chart `chart` maps `Fock` to the polynomials in nine variables `X_IJ` (`PairPoly`). It sets the
matrix of the species `a` to the identity, so that `N_IJ` becomes `X_IJ` and `T_a` becomes `1`, and
then sets the three diagonal variables `X_II` to zero; the last step alone is `off`. It is injective
on the harmonic polynomials of the form `T_a ^ t * F(N)` with `t` fixed. The file also computes the
image of the determinant `T_b`: it is the determinant of a matrix with zero diagonal,
`X_01 X_12 X_20 + X_10 X_21 X_02` (`boundaryDet`).

## Main results

* `LGT.SU3Vertex.LoopChart.passive_zero`, `LGT.SU3Vertex.LoopChart.active_zero`: the two formulas.
* `LGT.SU3Vertex.LoopChart.chart_triple_other`: the image of `T_b` under the chart.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- The transposition `X_IJ ↦ X_JI` of the nine variables. -/
def flip : PairPoly →ₐ[ℂ] PairPoly := rename Prod.swap

theorem flip_pderiv (i j : Fin 3) (F : PairPoly) :
    flip (pderiv (i, j) F) = pderiv (j, i) (flip F) :=
  (pderiv_rename (f := Prod.swap) (Function.Involutive.injective Prod.swap_swap) (i, j) F).symm

@[simp] theorem flip_flip (F : PairPoly) : flip (flip F) = F := by
  rw [flip, rename_rename]
  exact rename_id_apply _

/-- Cayley's operator `det (∂/∂X_IJ)` commutes with the transposition of the variables. -/
theorem flip_omega (F : PairPoly) : flip (omega F) = omega (flip F) := by
  simp only [omega, normal, cycle, contract, map_add, map_sub, flip_pderiv, pderiv_comm]
  abel

/-- The exchange of the two species maps `F(N)` to `F(Nᵀ)`. -/
theorem swap_pairEval (F : PairPoly) :
    swapSpecies (pairEval false F) = pairEval false (flip F) := by
  have he : swapSpecies.comp (pairEval false) = (pairEval false).comp flip := by
    ext ⟨i, j⟩
    simp [flip, pairEval, swapSpecies_pair]
  exact DFunLike.congr_fun he F

/-- The determinant of the derivatives of species `b` maps `F(N)` to `T_a * (Ω F)(N)`, with `Ω`
Cayley's operator. -/
theorem passive_zero (F : PairPoly) :
    tripleDeriv true (pairEval false F) = triple false * pairEval false (omega F) := by
  simpa only [pairFun_apply, pow_zero, one_mul, zero_add, pow_one] using passive 0 F

/-- The determinant of the derivatives of species `a` maps `F(N)` to `T_b * (Ω F)(N)`, with `Ω`
Cayley's operator. -/
theorem active_zero (F : PairPoly) :
    tripleDeriv false (pairEval false F) = triple true * pairEval false (omega F) := by
  have he : ∀ p, swapSpecies (tripleDeriv true p) = tripleDeriv false (swapSpecies p) := by
    intro p
    simp only [tripleDeriv, map_sum, map_smul, swapSpecies_pderiv, Bool.not_true]
  have ht := congrArg swapSpecies (passive_zero (flip F))
  simpa only [he, swap_pairEval, flip_flip, map_mul, swapSpecies_triple, Bool.not_false,
    flip_omega] using ht

/-- The polynomial `X_01 X_12 X_20 + X_10 X_21 X_02`, the determinant of the matrix of variables
with zero diagonal: the sum of the products of the links along the two circuits. -/
def boundaryDet : PairPoly :=
  X (0, 1) * X (1, 2) * X (2, 0) + X (1, 0) * X (2, 1) * X (0, 2)

/-- The chart maps `F(N)` to the restriction of `F` to zero diagonal variables. -/
@[simp] theorem chart_pairEval (F : PairPoly) : chart (pairEval false F) = off F := by
  simpa only [pairFun_apply, pow_zero, one_mul] using chart_pairFun 0 F

/-- The chart maps the determinant of species `b` to `X_01 X_12 X_20 + X_10 X_21 X_02`. -/
theorem chart_triple_other : chart (triple true) = boundaryDet := by
  have he : chart (triple true) = X (0, 1) * X (1, 2) * X (2, 0) + X (0, 2) * X (1, 0) * X (2,
    1) := by
    simpa [Matrix.det_fin_three] using congrArg chart (triple_mul_triple false)
  rw [he, boundaryDet]
  ring

end LGT.SU3Vertex.LoopChart

end
