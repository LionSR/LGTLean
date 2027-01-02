/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PassiveTriple
import LGTLean.Models.SU3Vertex.SwapSpecies

/-!
# The two triples at zero excess

On a polynomial in pairings with no unpaired determinant, exchanging
the two species transposes the pair matrix. The Cayley differential
operator commutes with this transposition.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- Exchange the row and the column of each variable. -/
def flip : PairPoly →ₐ[ℂ] PairPoly := rename Prod.swap

theorem flip_pderiv (i j : Fin 3) (F : PairPoly) :
    flip (pderiv (i, j) F) = pderiv (j, i) (flip F) :=
  (pderiv_rename (f := Prod.swap) (Function.Involutive.injective Prod.swap_swap) (i, j) F).symm

@[simp] theorem flip_flip (F : PairPoly) : flip (flip F) = F := by
  rw [flip, rename_rename]
  exact rename_id_apply _

theorem flip_omega (F : PairPoly) : flip (omega F) = omega (flip F) := by
  simp only [omega, normal, cycle, contract, map_add, map_sub, flip_pderiv, pderiv_comm]
  abel

theorem swap_pairEval (F : PairPoly) :
    swapSpecies (pairEval false F) = pairEval false (flip F) := by
  have he : swapSpecies.comp (pairEval false) = (pairEval false).comp flip := by
    ext ⟨i, j⟩
    simp [flip, pairEval, swapSpecies_pair]
  exact DFunLike.congr_fun he F

theorem passive_zero (F : PairPoly) :
    tripleDeriv true (pairEval false F) = triple false * pairEval false (omega F) := by
  simpa only [pairFun_apply, pow_zero, one_mul, zero_add, pow_one] using passive 0 F

theorem active_zero (F : PairPoly) :
    tripleDeriv false (pairEval false F) = triple true * pairEval false (omega F) := by
  have he : ∀ p, swapSpecies (tripleDeriv true p) = tripleDeriv false (swapSpecies p) := by
    intro p
    simp only [tripleDeriv, map_sum, map_smul, swapSpecies_pderiv, Bool.not_true]
  have ht := congrArg swapSpecies (passive_zero (flip F))
  simpa only [he, swap_pairEval, flip_flip, map_mul, swapSpecies_triple, Bool.not_false,
    flip_omega] using ht

/-- Restricted determinant in the six surviving coordinates. -/
def boundaryDet : PairPoly :=
  X (0, 1) * X (1, 2) * X (2, 0) + X (1, 0) * X (2, 1) * X (0, 2)

@[simp] theorem chart_pairEval (F : PairPoly) : chart (pairEval false F) = off F := by
  simpa only [pairFun_apply, pow_zero, one_mul] using chart_pairFun 0 F

theorem chart_triple_other : chart (triple true) = boundaryDet := by
  have he : chart (triple true) = X (0, 1) * X (1, 2) * X (2, 0) + X (0, 2) * X (1, 0) * X (2,
    1) := by
    simpa [Matrix.det_fin_three] using congrArg chart (triple_mul_triple false)
  rw [he, boundaryDet]
  ring

end LGT.SU3Vertex.LoopChart

end
