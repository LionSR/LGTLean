/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicSpacing
import LGTLean.Models.SU3Vertex.GroundOverlaps
import LGTLean.Net.PositiveLower

/-!
# Overlaps of the naive kets of a vertex with equal legs and large excess

The naive kets of a sector of a trivalent `SU(3)` vertex are not orthogonal. This file shows that
for equal legs they are nearly orthogonal when the number `t` of unpaired determinants is large.

This file treats equal legs: the residual counts are zero (`equalLegs : LoopChain`), so ket `i` of
the chain with `N + 1` kets has the power `i` of each of the three links of one cyclic
orientation, the power `N - i` of the other three, and `t` unpaired determinants. Each leg carries
the irreducible representation `(N + t, N)`. The signed ket is `e_i = (-1)^i ket_i`
(`ketAt N t i`).

For `N = n + 1` the zero mode of the seventh Casimir operator is `g = ∑ i, z_i e_i`
(`equalLegs.ground false (n + 1) t`) with positive integers `z_i = equalLegs.amplitude n t i`.

Let `G_{ij} = Re ⟨e_i, e_j⟩` be the Gram matrix for `N = n + 1`. It has nonnegative entries, and
the overlap `⟨e_i, g⟩ = c` does not depend on `i`. So `∑ j, z_j G_{ij} = c` for every `i`. The
main estimate is

  `t² (c - z_i G_{ii}) ≤ 4 (n + 1)³ c`,

which bounds the part `∑ j ≠ i, z_j G_{ij}` by a fraction `4 (n + 1)³ / t²` of `c`, uniformly in
`i`.

The proof uses the symmetry of the cubic operator `X`, `⟨X e_i, e_j⟩ = ⟨e_i, X e_j⟩`. By the
tridiagonal action it expresses `(d_i - d_j) G_{ij}` by neighbouring entries, where
`|d_i - d_j| ≥ 4 t² |i - j|`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.gram`,
  `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.common` — the matrix `G` and the number `c`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.gram_bound` — the estimate.
* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.share` — the diagonal holds a fraction `1 - δ` of
  every row if `4 (n + 1)³ ≤ δ t²`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

open ManyBody ManyBody.InversePositive ManyBody.ThreeTerm

variable (N n t : ℕ)

/-- The real part `G_{ij}` of the overlap of the signed kets `e_i` and `e_j`. -/
def gram (i j : ℕ) := (⟪ketAt N t i, ketAt N t j⟫_ℂ).re

/-- The real part `c` of the overlap of the signed ket `e_0` with the zero mode `g` of the seventh
Casimir operator. -/
def common := (⟪ketAt (n + 1) t 0, equalLegs.ground false (n + 1) t⟫_ℂ).re

/-- Every signed ket `e_i`, `i ≤ n + 1`, has the same overlap `c` with the zero mode `g`. -/
theorem common_row {i : ℕ} (hi : i ≤ n + 1) :
    (⟪ketAt (n + 1) t i, equalLegs.ground false (n + 1) t⟫_ℂ).re = common n t :=
  congrArg Complex.re (equalLegs.ground_inner false _ _ hi)

/-- The Gram matrix `G` of the signed kets has nonnegative entries and `∑ j, z_j G_{ij} = c`. By
symmetry of the cubic operator, `(d_i - d_j) G_{ij}` is the sum of
`4 j³ G_{i,j-1} - 4 (N-j)³ G_{i,j+1}` and `4 (N-i)³ G_{i+1,j} - 4 i³ G_{i-1,j}`, with `N = n + 1`.
-/
theorem identity :
    GramIdentity (n + 1) down (up (n + 1)) (equalLegs.amplitude n t) (diag (n + 1) t)
      (gram (n + 1) t) (common n t) where
  nn i hi j hj := by
    obtain ⟨r, hr, he⟩ := equalLegs.signedKet_pos false (n + 1) t hi hj
    rw [gram, ketAt, he, Complex.ofReal_re]
    exact hr.le
  row i hi := by
    rw [← Fin.sum_univ_eq_sum_range, ← common_row n t hi,
      ← (equalLegs.ground_expansion false n t).sum_eq, inner_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [groundTerm, inner_smul_right, Complex.re_ofReal_mul]
    rfl
  pair i hi j hj := by
    have h := inner_cubicOperator (harmonicAt (n + 1) t i) (harmonicAt (n + 1) t j)
    rw [action _ _ hi, action _ _ hj, inner_sub_left, inner_add_left, inner_sub_right,
      inner_add_right] at h
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at hh
    unfold gram
    linarith only [hh]

/-- For `i ≤ n + 1`, `t² (c - z_i G_{ii}) ≤ 4 (n + 1)³ c`. -/
theorem gram_bound {i : ℕ} (hi : i ≤ n + 1) :
    (t : ℝ) ^ 2 * (common n t - equalLegs.amplitude n t i * gram (n + 1) t i i) ≤
      4 * (n + 1 : ℝ) ^ 3 * common n t := by
  have hh := (identity n t).diagonal (residual n t) (gap (n + 1) t) (by positivity) hi
  simp only [down, Nat.cast_add, Nat.cast_one] at hh
  linarith only [hh]

/-- If `t > 0` and `4 (n + 1)³ ≤ δ t²`, then the summands `z_i e_i` of the zero mode `g` satisfy
`(1 - δ) Re ⟨z_i e_i, g⟩ ≤ ‖z_i e_i‖²`. -/
theorem share {δ : ℝ} (ht : 0 < t) (hd : 4 * (n + 1 : ℝ) ^ 3 ≤ δ * (t : ℝ) ^ 2) :
    DiagonalShare (equalLegs.ground false (n + 1) t)
      (equalLegs.groundTerm false n t) (1 - δ) := by
  intro i
  have hi : i.val ≤ n + 1 := by omega
  have hh : (1 - δ) * common n t ≤ equalLegs.amplitude n t i * gram (n + 1) t i i := by
    have hc := (identity n t).common_nonneg (residual n t)
    apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ) ^ 2 by positivity)
    linarith only [gram_bound n t hi, mul_le_mul_of_nonneg_right hd hc]
  rw [← common_row n t hi] at hh
  simp only [groundTerm, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (equalLegs.amplitude_pos n t hi).le

end LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

end
