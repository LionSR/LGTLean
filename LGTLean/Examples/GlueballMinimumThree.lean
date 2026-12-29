/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballBandThree
import LGTLean.Examples.GlueballSecondOrderMatrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# The bottom of the SU(3) glueball matrix at second order

For uniform magnetic coefficient `-x` with `0 ≤ x ≤ a`, the off-diagonal
entries of the matrix through second order are nonpositive. Its constant
row sum is the lowest eigenvalue and gives the second order correction
to the mass gap. This is the lowest energy in the finite-torus problem
of `mission.yaml`. It does not identify a momentum of the actual lowest
particle at nonzero coupling.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- The coefficient of `x² / a` at the bottom of the band. -/
def massCoefficientThree (D : ℕ) : ℝ := 13 / 40 - 2 * (8 * D - 12) * (11 / 612)

theorem massCoefficientThree_square : massCoefficientThree 2 = 1109 / 6120 := by
  norm_num [massCoefficientThree]

theorem massCoefficientThree_cubic : massCoefficientThree 3 = -(217 / 2040) := by
  norm_num [massCoefficientThree]

/-- Energy relative to the vacuum through the quadratic term, for a
coefficient `-x` on every square. -/
def massThree (D : ℕ) (a x : ℝ) : ℝ :=
  a * (16 / 3) - x + massCoefficientThree D * (x ^ 2 / a)

section Matrix

variable {L D : ℕ} [NeZero L]

omit [NeZero L] in
theorem sharedCorrection_nonneg (i j : PlaquetteIndex L D × Bool) :
    0 ≤ sharedCorrection i j := by
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs <;> norm_num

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

theorem glueballMatrixThree_offdiag (hL : 3 ≤ L) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (hxa : x ≤ a) {i j : PlaquetteIndex L D × Bool} (hij : i ≠ j) :
    (glueballMatrixThree a (fun _ ↦ -(x : ℂ)) i j).re =
      -‖glueballMatrixThree a (fun _ ↦ -(x : ℂ)) i j‖ := by
  rw [glueballMatrixThree_const_neg hL, ite_eq_right hij, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs]
  refine Eq.symm (neg_eq_iff_eq_neg.2 (abs_of_nonpos ?_))
  split_ifs
  · have h1 : x ^ 2 / a ≤ x := (div_le_iff₀ ha).2 (by nlinarith)
    linarith
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sharedCorrection_nonneg _ _))
      (by positivity)

end Matrix

variable {L D : ℕ} [NeZero L]

/-- Summing over the two orientations cancels the dependence on the
sign of a common edge. -/
theorem sum_glueballMatrixThree_pair (hL : 3 ≤ L) (a x : ℝ)
    (i : PlaquetteIndex L D × Bool) (q : PlaquetteIndex L D) :
    (∑ s, glueballMatrixThree a (fun _ ↦ -(x : ℂ)) i (q, s)) =
      ((if q = i.1 then -x + (13 / 40 - (8 * D - 12) * (11 / 612)) * (x ^ 2 / a)
        else -(((hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D q).2.links).card *
          (11 / 612)) * (x ^ 2 / a) : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [Fintype.sum_bool, glueballMatrixThree_const_neg hL, glueballMatrixThree_const_neg hL,
    ← Complex.ofReal_add]
  congr 1
  by_cases hp : q = i.1
  · subst q
    obtain ⟨p, s⟩ := i
    cases s <;> simp <;> ring
  have h := sharedCorrection_add_flipLoop i (q, false)
  simp only [flipLoop, Bool.not_false] at h
  have ht : i ≠ (q, true) := fun he ↦ hp (congrArg Prod.fst he.symm)
  have hf : i ≠ (q, false) := fun he ↦ hp (congrArg Prod.fst he.symm)
  simp only [ite_eq_right hp, ite_eq_right ht, ite_eq_right hf, ite_eq_right (Ne.symm hp)]
  linear_combination -(x ^ 2 / a) * h

/-- The constant vector is an eigenvector of the second order matrix. -/
theorem sum_glueballMatrixThree (hL : 3 ≤ L) (a x : ℝ) (i : PlaquetteIndex L D × Bool) :
    (∑ j, glueballMatrixThree a (fun _ ↦ -(x : ℂ)) i j) =
      ((massThree D a x - a * (16 / 3) : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type (α₂ := Bool)]
  simp_rw [sum_glueballMatrixThree_pair hL]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.1), ite_eq_left rfl,
    Finset.sum_congr (s₁ := Finset.univ.erase i.1) rfl
      (fun q hq ↦ ite_eq_right (Finset.mem_erase.1 hq).1)]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, sum_card_inter_links hL,
    massThree, massCoefficientThree]
  ring

/-- **The least eigenvalue through second order.** The shifted matrix
has constant row sum and nonpositive off-diagonal entries. -/
theorem isLeast_glueballShiftsThree (hD : 2 ≤ D) (hL : 3 ≤ L) {a x : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x ≤ a) :
    IsLeast (Set.range (glueballShiftsThree (L := L) (D := D) a (fun _ ↦ -(x : ℂ))))
      (massThree D a x - a * (16 / 3)) := by
  let A := glueballMatrixThree (L := L) (D := D) a (fun _ ↦ -(x : ℂ))
  let m := massThree D a x - a * (16 / 3)
  have hA : A.IsHermitian := isHermitian_glueballMatrixThree _ _
  have hs : ∀ i, ∑ j, A i j = (m : ℂ) := sum_glueballMatrixThree hL a x
  have hm : (m : ℂ) ∈ spectrum ℂ A := by
    rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
    have hn : (fun _ : PlaquetteIndex L D × Bool ↦ (1 : ℂ)) ≠ 0 := by
      let q : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
      intro h
      exact one_ne_zero (congrFun h ((0, q), false))
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (funext fun i ↦ by
        simp [Matrix.mulVec, dotProduct, hs]), hn⟩
  constructor
  · rw [hA.spectrum_eq_image_range] at hm
    obtain ⟨y, hy, he⟩ := hm
    obtain ⟨j, hj⟩ := hy
    exact ⟨j, hj.trans (Complex.ofReal_injective he)⟩
  rintro _ ⟨i, rfl⟩
  have hi : (hA.eigenvalues i : ℂ) ∈ spectrum ℂ A := by
    rw [hA.spectrum_eq_image_range]
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hi
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hi
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hk
  have h1 := (Complex.re_le_norm _).trans hk
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  have h2 := congrArg Complex.re (hs k)
  rw [Complex.re_sum, Complex.ofReal_re, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    Finset.sum_congr (s₁ := Finset.univ.erase k) rfl fun j hj ↦
      glueballMatrixThree_offdiag hL ha hx hxa (Ne.symm (Finset.mem_erase.1 hj).1),
    Finset.sum_neg_distrib] at h2
  change m ≤ hA.eigenvalues i
  dsimp only [A] at h1 h2
  linarith

end LGT.YangMills
