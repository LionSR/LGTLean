/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbourCount
import LGTLean.Models.YangMills.SquareExchange

/-!
# The one-glueball matrix of `SU(3)` to second order in the coupling

Setting: the torus `(ℤ/L)^D`, the gauge group `SU(3)`, and the Hamiltonian
`H = a ∑_e E_e² + ∑_p (β_p tr U_p + β̄_p tr U_p†)` with a complex coefficient `β_p` for every
plaquette `p`. To zeroth order the states of one glueball are the oriented plaquettes
`i = (p, s)`, with the energy `16 a / 3`. This file defines the matrix `M` of the terms of first
and second order between them, with the vacuum energy and `16 a / 3` subtracted. With `b_i = β_p`
or `β̄_p` according to the orientation (`loopCoefficient`),

* `M(i, i) = d_p / a`, with `d_p = (23/80) |β_p|² - (11/612) ∑_{q ≠ p} |p ∩ q| |β_q|²`, where
  `|p ∩ q|` is the number of common links;
* `M(i, j) = b̄_i + (3/80) b_i² / a` for the two orientations `i ≠ j` of the same plaquette;
* `M(i, j) = -b_i b̄_j c(i, j) / a` for different plaquettes, where every common link contributes
  `1/144` to `c(i, j)` if both plaquettes traverse it in the same direction, and `3/272` if not.

The file contains only these definitions and finite sums. That `M` is the perturbation of the
physical one-glueball states is proved in `Examples/GlueballFormThree`.

## Main definitions

* `LGT.YangMills.glueballMatrixThree`, with the entries `LGT.YangMills.glueballFormThree`.

## Main results

* `LGT.YangMills.sum_card_inter_links`: `∑_{q ≠ p} |p ∩ q| = 8 D - 12` for `L ≥ 3`.
* `LGT.YangMills.glueballMatrixThree_const_neg`: the matrix for a constant negative coefficient.
-/

noncomputable section

namespace LGT.YangMills

open LGT.RepFunctions

variable {L D : ℕ}

/-- The coefficient `c(i, j)` of the exchange between two oriented plaquettes: a sum over their
common links, see `sharedCorrection_eq_sum`. It is used only for different plaquettes. -/
def sharedCorrection (i j : PlaquetteIndex L D × Bool) : ℝ :=
  squareExchange 3 i j

/-- Every common link of the plaquettes contributes `1/144` to `c(i, j)` if `i` and `j` traverse
it in the same direction, and `3/272` otherwise. -/
theorem sharedCorrection_eq_sum (i j : PlaquetteIndex L D × Bool) :
    sharedCorrection i j =
      ∑ e ∈ (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links,
        if squareDirection i e = squareDirection j e then (1 : ℝ) / 144 else 3 / 272 := by
  rw [sharedCorrection, squareExchange]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> norm_num [parallelExchange, oppositeExchange, fundamentalCasimir]

variable [NeZero L]

/-- The diagonal coefficient `d_p = (23/80) |β_p|² - (11/612) ∑_{q ≠ p} |p ∩ q| |β_q|²`, which
multiplies `1 / a`. -/
def diagonalThree (β : PlaquetteIndex L D → ℂ) (p : PlaquetteIndex L D) : ℝ :=
  23 / 80 * ‖β p‖ ^ 2 - 11 / 612 * ∑ q ∈ Finset.univ.erase p,
    ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card * ‖β q‖ ^ 2

/-- The entry `M(i, j)` of the first and second order terms of the one-glueball Hamiltonian of
`SU(3)` between the oriented plaquettes `i` and `j`, with the vacuum energy and the electric
energy `16 a / 3` subtracted: `d_p / a` on the diagonal, `b̄_i + (3/80) b_i² / a` between the two
orientations of a plaquette, and `-b_i b̄_j c(i, j) / a` otherwise. -/
def glueballFormThree (a : ℝ) (β : PlaquetteIndex L D → ℂ)
    (i j : PlaquetteIndex L D × Bool) : ℂ :=
  if i = j then ((diagonalThree β i.1 * a⁻¹ : ℝ) : ℂ)
  else if i.1 = j.1 then
    star (loopCoefficient β i) + loopCoefficient β i ^ 2 * ((3 / 80 * a⁻¹ : ℝ) : ℂ)
  else -(loopCoefficient β i * star (loopCoefficient β j)) *
    ((sharedCorrection i j * a⁻¹ : ℝ) : ℂ)

/-- The matrix with the entries `glueballFormThree a β i j`: the one-glueball Hamiltonian of
`SU(3)` to second order, with the vacuum energy and the electric energy `16 a / 3` subtracted. -/
def glueballMatrixThree (a : ℝ) (β : PlaquetteIndex L D → ℂ) :
    Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ :=
  .of (glueballFormThree a β)

/-- For `L ≥ 3` a plaquette has `8 D - 12` common links with the other plaquettes of the torus:
each of its four links lies in `2 D - 3` others. -/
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

/-- For the constant coefficient `β = -x` and `L ≥ 3`, `d_p = (23/80 - (8 D - 12) 11/612) x²`. -/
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

/-- The matrix for the constant coefficient `β = -x`, `x` real, and `L ≥ 3`: the entry is
`(23/80 - (8 D - 12) 11/612) x² / a` on the diagonal, `-x + (3/80) x² / a` between the two
orientations of a plaquette, and `-c(i, j) x² / a` for different plaquettes. -/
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
