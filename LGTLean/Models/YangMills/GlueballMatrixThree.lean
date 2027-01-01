/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbourCount
import LGTLean.Models.YangMills.SquareExchange

/-!
# The explicit second-order matrix in three colours

Each plaquette carries a complex coefficient. The operator proof in
`Examples/GlueballFormThree` identifies this matrix with the perturbation
of the physical one-glueball band. The identities here are finite sums.
They can be used without importing the spectral construction.
-/

noncomputable section

namespace LGT.YangMills

open LGT.RepFunctions

variable {L D : ℕ}

/-- The extra contribution from common edges in the diagonal resolvent,
relative to two disjoint squares. Only its values for distinct squares
are needed. -/
def sharedCorrection (i j : PlaquetteIndex L D × Bool) : ℝ :=
  squareExchange 3 i j

theorem sharedCorrection_eq_sum (i j : PlaquetteIndex L D × Bool) :
    sharedCorrection i j =
      ∑ e ∈ (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links,
        if squareDirection i e = squareDirection j e then (1 : ℝ) / 144 else 3 / 272 := by
  rw [sharedCorrection, squareExchange]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> norm_num [parallelExchange, oppositeExchange, fundamentalCasimir]

variable [NeZero L]

/-- Diagonal correction in units of inverse electric coupling. Each
neighbor occurs once, with the squared modulus of its own coefficient. -/
def diagonalThree (β : PlaquetteIndex L D → ℂ) (p : PlaquetteIndex L D) : ℝ :=
  23 / 80 * ‖β p‖ ^ 2 - 11 / 612 * ∑ q ∈ Finset.univ.erase p,
    ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card * ‖β q‖ ^ 2

/-- Linear and quadratic coefficients of the glueball band above the
vacuum, in the basis of oriented square traces. -/
def glueballFormThree (a : ℝ) (β : PlaquetteIndex L D → ℂ)
    (i j : PlaquetteIndex L D × Bool) : ℂ :=
  if i = j then ((diagonalThree β i.1 * a⁻¹ : ℝ) : ℂ)
  else if i.1 = j.1 then
    star (loopCoefficient β i) + loopCoefficient β i ^ 2 * ((3 / 80 * a⁻¹ : ℝ) : ℂ)
  else -(loopCoefficient β i * star (loopCoefficient β j)) *
    ((sharedCorrection i j * a⁻¹ : ℝ) : ℂ)

/-- Linear and quadratic terms of the one-particle Hamiltonian in SU(3),
with both the vacuum energy and the constant electric energy subtracted. -/
def glueballMatrixThree (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ :=
  .of (glueballFormThree a β)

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

theorem diagonalThree_const (hL : 3 ≤ L) (p : PlaquetteIndex L D) (x : ℝ) :
    diagonalThree (fun _ ↦ -(x : ℂ)) p =
      (23 / 80 - (8 * D - 12) * (11 / 612)) * x ^ 2 := by
  simp only [diagonalThree, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, sum_card_inter_links hL]
  ring

omit [NeZero L] in
theorem loopCoefficient_const_neg (i : PlaquetteIndex L D × Bool) (x : ℝ) :
    loopCoefficient (fun _ ↦ -(x : ℂ)) i = -(x : ℂ) := by
  simp [loopCoefficient]

theorem glueballMatrixThree_const_neg (hL : 3 ≤ L) (a x : ℝ) (i j : PlaquetteIndex L D × Bool) :
    glueballMatrixThree a (fun _ ↦ -(x : ℂ)) i j =
      ((if i = j then (23 / 80 - (8 * D - 12) * (11 / 612)) * (x ^ 2 / a)
        else if i.1 = j.1 then -x + 3 / 80 * (x ^ 2 / a)
        else -sharedCorrection i j * (x ^ 2 / a) : ℝ) : ℂ) := by
  rw [glueballMatrixThree, Matrix.of_apply, glueballFormThree, diagonalThree_const hL,
    loopCoefficient_const_neg, loopCoefficient_const_neg]
  split_ifs <;> simp only [star_neg, Complex.star_def, Complex.conj_ofReal, div_eq_mul_inv] <;>
    push_cast <;> ring

end LGT.YangMills

end
