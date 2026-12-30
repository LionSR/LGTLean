/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballParityShift
import LGTLean.Examples.GlueballUniform

/-!
# The bottom of the quadratic glueball matrix for four or more colours

For a uniform real magnetic coefficient on the torus the lighter block is
odd under reversal when `D = 2` and `N ≥ 5`, and even otherwise. In that
block the constant vector attains the lower bound given by the absolute
row sums. The other block obeys a strictly higher bound whenever the
magnetic coefficient is nonzero.

This computes the lowest matrix shift in the general-colour extension
of the first band in `mission.yaml`. The assertions about parity here
concern the quadratic matrix.
-/

open Matrix ManyBody LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {N L D : ℕ} [NeZero L]

/-- Diagonal and hopping terms in the even and odd blocks. -/
theorem parityMatrix_glueballMatrix (hL : 3 ≤ L) (N : ℕ) (a x : ℝ)
    (r : Bool) (p q : PlaquetteIndex L D) :
    parityMatrix (glueballMatrix N a (fun _ ↦ -(x : ℂ))) r p q =
      (((if p = q then parityDiagonal N D r else -parityExchange N r p q) *
        (x ^ 2 / a) : ℝ) : ℂ) := by
  rw [parityMatrix, Matrix.of_apply, glueballMatrix_const_neg hL, glueballMatrix_const_neg hL,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  by_cases h : p = q
  · subst q
    simp [parityDiagonal]
    ring
  · simp [h, parityExchange]
    ring

/-- A lower bound in each parity block by the left ends of the
Gershgorin discs. -/
theorem parity_row_bound_of_three_le (hN : 3 ≤ N) (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (x : ℝ) (r : Bool) (p : PlaquetteIndex L D) :
    let A := parityMatrix (glueballMatrix N a (fun _ ↦ -(x : ℂ))) r
    parityLower N D r * (x ^ 2 / a) + (∑ q ∈ Finset.univ.erase p, ‖A p q‖) ≤
      (A p p).re := by
  have : Fact (1 < L) := ⟨by omega⟩
  dsimp only
  rw [parityMatrix_glueballMatrix hL, ite_eq_left rfl, Complex.ofReal_re, parityLower, sub_mul,
    sub_add_eq_add_sub, sub_le_iff_le_add, add_le_add_iff_left]
  rw [← sum_card_inter_links hL p, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  rw [parityMatrix_glueballMatrix hL, ite_eq_right (Ne.symm (Finset.mem_erase.1 hq).1),
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity :
      0 ≤ x ^ 2 / a)]
  exact mul_le_mul_of_nonneg_right (abs_parityExchange_le (by omega) r p q) (by positivity)

theorem parity_row_bound (hN : 4 ≤ N) (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (x : ℝ) (r : Bool) (p : PlaquetteIndex L D) :
    let A := parityMatrix (glueballMatrix N a (fun _ ↦ -(x : ℂ))) r
    parityLower N D r * (x ^ 2 / a) + (∑ q ∈ Finset.univ.erase p, ‖A p q‖) ≤
      (A p p).re :=
  parity_row_bound_of_three_le (by omega) hL ha x r p

/-- The row bound is attained when every off-diagonal exchange has the
same sign and maximal magnitude on its common links. -/
theorem sum_parityMatrix_of_exchange (hL : 3 ≤ L) (N : ℕ) (a x : ℝ) (r : Bool)
    (p : PlaquetteIndex L D) (hr : ∀ q, p ≠ q → parityExchange N r p q =
      ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card *
        parityHopping N r) :
    (∑ q, parityMatrix (glueballMatrix N a (fun _ ↦ -(x : ℂ))) r p q) =
      ((parityLower N D r * (x ^ 2 / a) : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  simp_rw [parityMatrix_glueballMatrix hL]
  rw [← Complex.ofReal_sum, ← Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ite_eq_left rfl, parityLower, ← sum_card_inter_links hL p, Finset.sum_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 3
  exact Finset.sum_congr rfl fun q hq ↦ by
    have h := Ne.symm (Finset.mem_erase.1 hq).1
    rw [ite_eq_right h, hr q h]

/-- The absolute row bound is attained in the lighter block. -/
theorem sum_parityMatrix_light (hL : 3 ≤ L) (N : ℕ) (a x : ℝ) (p : PlaquetteIndex L D) :
    (∑ q, parityMatrix (glueballMatrix N a (fun _ ↦ -(x : ℂ))) (lightParity N D) p q) =
      ((parityLower N D (lightParity N D) * (x ^ 2 / a) : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact sum_parityMatrix_of_exchange hL N a x _ p fun _ h ↦ parityExchange_light N h

/-- **The lowest second-order shift.** Either sign of the uniform
real coefficient is allowed. -/
theorem isLeast_glueballShifts (hN : 4 ≤ N) (hD : 2 ≤ D) (hL : 3 ≤ L)
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IsLeast (Set.range (glueballShifts (L := L) (D := D) N a (fun _ ↦ -(x : ℂ))))
      (parityLower N D (lightParity N D) * (x ^ 2 / a)) := by
  let dir : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (PlaquetteIndex L D) := ⟨(0, dir)⟩
  refine isLeast_eigenvalues_of_parityMatrix (isHermitian_glueballMatrix _ _ _)
    (glueballMatrix_flip hL N a x) (lightParity N D) (sum_parityMatrix_light hL N a x)
    fun r p ↦ ?_
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (parityLower_light_le hN hD r)
    (by positivity : 0 ≤ x ^ 2 / a)) _).trans (parity_row_bound hN hL ha x r p)

/-- The opposite parity block lies above the minimum by a strictly
positive multiple of the squared magnetic coupling. -/
theorem parity_gap_glueballMatrix (hN : 4 ≤ N) (hD : 2 ≤ D) (hL : 3 ≤ L)
    {a x y : ℝ} (ha : 0 < a) (hx : x ≠ 0)
    (hy : (y : ℂ) ∈ spectrum ℂ (parityMatrix
      (glueballMatrix (L := L) (D := D) N a (fun _ ↦ -(x : ℂ))) (!lightParity N D))) :
    parityLower N D (lightParity N D) * (x ^ 2 / a) <
      parityLower N D (!lightParity N D) * (x ^ 2 / a) ∧
      parityLower N D (!lightParity N D) * (x ^ 2 / a) ≤ y := by
  exact ⟨mul_lt_mul_of_pos_right (parityLower_light_lt hN hD) (by positivity),
    le_of_mem_spectrum_of_row_bound hy (parity_row_bound hN hL ha x _)⟩

end LGT.YangMills
