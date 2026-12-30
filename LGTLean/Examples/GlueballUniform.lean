/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballForm
import LGTLean.Examples.GlueballSecondOrderMatrix

/-!
# The oriented square matrix at a uniform real coupling

Every square has `8 D - 12` neighbours. When all the magnetic coefficients
are `-x`, the diagonal is constant and the hopping between two different
squares depends only on how they traverse their common link. This is
the uniform case of the general-colour extension of the first band in
`mission.yaml`.
-/

open Matrix ManyBody LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

theorem sum_card_inter_links (hL : 3 ≤ L) (p : PlaquetteIndex L D) :
    (∑ q ∈ Finset.univ.erase p,
      (((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card : ℝ)) =
      8 * D - 12 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hc := congrArg (Nat.cast (R := ℝ)) (card_common_link_all hL p)
  push_cast at hc
  rw [← hc, add_sub_cancel_right]
  have h : Finset.univ.filter (fun r ↦ r ≠ p ∧ ¬Disjoint (hypercubicSquares L D p).2.links
      (hypercubicSquares L D r).2.links) =
      (Finset.univ.erase p).filter (fun r ↦ ¬Disjoint (hypercubicSquares L D r).2.links
      (hypercubicSquares L D p).2.links) := by
    ext r
    simp [disjoint_comm]
  rw [h, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [card_inter_links_eq hL, ite_eq_right (Finset.mem_erase.1 hq).1]
  split_ifs <;> simp_all only [Nat.cast_zero, Nat.cast_one]

omit [NeZero L] in
theorem loopCoefficient_const_neg (i : PlaquetteIndex L D × Bool) (x : ℝ) :
    loopCoefficient (fun _ ↦ -(x : ℂ)) i = -(x : ℂ) := by
  simp [loopCoefficient]

theorem diagonalShift_const (hL : 3 ≤ L) (N : ℕ) (p : PlaquetteIndex L D) (x : ℝ) :
    diagonalShift N (fun _ ↦ -(x : ℂ)) p =
      (singleSquareShift N - (8 * D - 12) * (parallelExchange N + oppositeExchange N)) *
        x ^ 2 := by
  simp only [diagonalShift, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, sum_card_inter_links hL]
  ring

theorem glueballMatrix_const_neg (hL : 3 ≤ L) (N : ℕ) (a x : ℝ)
    (i j : PlaquetteIndex L D × Bool) :
    glueballMatrix N a (fun _ ↦ -(x : ℂ)) i j =
      ((if i = j then
          (singleSquareShift N - (8 * D - 12) * (parallelExchange N + oppositeExchange N)) *
            (x ^ 2 / a)
        else if i.1 = j.1 then orientationShift N * (x ^ 2 / a)
        else -squareExchange N i j * (x ^ 2 / a) : ℝ) : ℂ) := by
  rw [glueballMatrix, Matrix.of_apply, glueballForm, diagonalShift_const hL,
    loopCoefficient_const_neg, loopCoefficient_const_neg, ← Complex.ofReal_neg,
    orientationAmplitude_real]
  split_ifs <;> simp only [Complex.star_def, Complex.conj_ofReal, div_eq_mul_inv] <;>
    push_cast <;> ring

/-- Reversing both orientations leaves the correction unchanged. -/
theorem glueballMatrix_flip (hL : 3 ≤ L) (N : ℕ) (a x : ℝ)
    (p : PlaquetteIndex L D) (s : Bool) (q : PlaquetteIndex L D) (s' : Bool) :
    glueballMatrix N a (fun _ ↦ -(x : ℂ)) (p, !s) (q, !s') =
      glueballMatrix N a (fun _ ↦ -(x : ℂ)) (p, s) (q, s') := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h := squareExchange_flipLoop N (p, s) (q, s')
  simp only [flipLoop] at h
  simp [glueballMatrix_const_neg hL, h]

end LGT.YangMills
