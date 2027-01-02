/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CapelliShift

/-!
# The lower Capelli terms on the pair matrix

The second-order part is a sum of ordinary two-by-two minors.
The cancellation of first derivatives in this expression matters
when the diagonal variables are set to zero.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}

/-- A minor times the corresponding two derivatives. -/
def minor (i j : Fin 3) (F : PairPoly) :=
  ∑ a, ∑ b, (X (i, a) * X (j, b) - X (j, a) * X (i, b)) *
    pderiv (i, a) (pderiv (j, b) F)

/-- The lower-order terms on the coordinate ring of the pair matrix. -/
def correction (t : ℕ) (F : PairPoly) :=
  minor 0 1 F + minor 1 2 F + minor 0 2 F +
    (t + 1 : PairPoly) * (rowOp 0 0 0 F + rowOp 0 1 1 F + rowOp 0 2 2 F) +
    (t + 1 : PairPoly) * (t + 2 : PairPoly) * F

theorem row_zero (l i : Fin 3) (F : PairPoly) :
    rowOp 0 l i F = ∑ a, X (l, a) * pderiv (i, a) F := by simp [rowOp]

theorem row_product (l i m j : Fin 3) (F : PairPoly) :
    rowOp 0 l i (rowOp 0 m j F) =
      (∑ a, ∑ b, X (l, a) * X (m, b) * pderiv (i, a) (pderiv (j, b) F)) +
      if m = i then rowOp 0 l j F else 0 := by
  simp only [row_zero, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib, mul_assoc, pderiv_X, Pi.single_apply, Prod.mk.injEq]
  split
  next he => simp [he, mul_ite]
  next he => simp [he]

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

theorem lowerCapelli_pairEval (t : ℕ) (F : PairPoly) :
    lowerCapelli false t (pairEval false F) = pairEval false (correction t F) := by
  have hr (l : Fin 3) :
      replaceLeg false l l (pairEval false F) = pairEval false (rowOp 0 l l F) := by
    simpa [pairFun_apply] using replaceLeg_pairFun false 0 l l F
  rw [lowerCapelli, minor_pairEval (by decide : (0 : Fin 3) ≠ 1),
    minor_pairEval (by decide : (1 : Fin 3) ≠ 2), minor_pairEval (by decide : (0 : Fin 3) ≠ 2)]
  simp only [hr, correction, map_add, map_mul, map_natCast, map_one, map_ofNat]

/-- **Active annihilation in six variables.** The first term uses the
very same determinant of derivatives as the other species. -/
theorem chart_active (t : ℕ) (F : PairPoly) :
    chart (tripleDeriv false (pairFun false t F)) =
      boundaryDet * off (omega F) + (t : PairPoly) * off (correction t F) := by
  have he := congrArg chart (capelli_shift false t (pairEval false F))
  rw [pairFun_apply]
  simpa only [map_mul, map_add, map_natCast, map_pow, chart_triple, one_pow, one_mul,
    active_zero, chart_triple_other, lowerCapelli_pairEval, chart_pairEval] using he

end LGT.SU3Vertex.LoopChart

end
