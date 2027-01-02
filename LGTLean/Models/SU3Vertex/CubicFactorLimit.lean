/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicPartnerSigns
import LGTLean.Models.SU3Vertex.CubicTransfer
import LGTLean.Net.CommutingPencil.RescaledModes

/-!
# The factors of determinant creation for a large number of determinants

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of
order `n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`.

Let `V_n(t) = s.basis n 1 (s.rho n t)` be the matrix of the eigenvectors of `C` for `ζ = 1` and
`ρ = s.rho n t = (t + 1) (w + t + 2)`, `w = 3 n + a + b + c + d`, in decreasing order of the
eigenvalue and normalised by `∑ i, (-1)^i V_{ij} = (-1)^j`. Its columns are ordered eigenvectors of
the cubic operator `X` of a trivalent `SU(3)` vertex (`cubicOperator`) in the `n + 1` naive kets of
a sector with `t` unpaired determinants. Let `E = pairInclusion n` be the `(n + 2) × (n + 1)` matrix
with ones at `i = j` and `i = j + 1`. It is the matrix of the product `T_B† T_A†` of the two
determinant creators in the naive kets. Put

  `P(t) = V_n(t + 1)⁻¹ V_n(t)`   (`s.first n t`),
  `Q(t) = V_{n+1}(t)⁻¹ E V_n(t + 1)`   (`s.second n t`),

so that `Q P = V_{n+1}(t)⁻¹ E V_n(t)` (`s.creation n t`) is the matrix of `T_B† T_A†` in the
ordered eigenbases of `X`.

Put `z = 1 / (t + 1)`, so that `z` runs over `(0, 1]` for `t ≥ 0`, and `t = ∞` corresponds to
`z = 0`.

This file extends `Pᵀ` and `Q` continuously to `z = 0`, where the eigenbases are identity
matrices, so that

  `P = 1`,   `Q = E`   at `z = 0`.

It also proves two facts needed in `CubicFirst.lean` and `CubicSecond.lean`, where the entries of
`P` and `Q` are shown to be positive by continuity from `z = 0`: for `z ≠ 0` no column of `Pᵀ` or
`Q` vanishes, and where `E_{ij} = 0` the number `(i - j) (i - j - 1)` is positive. The column
statement for `Q` holds because `V_{n+1} Q = E V_n(t + 1)` has positive entries.

These facts will be used to prove the strong form of the seventh Casimir conjecture in
`docs/conjectures/seventh_casimir.md` (motivation, arXiv:2407.19181v2,
lines 883–885).

## Main definitions

* `LGT.SU3Vertex.Excess.movingFirst`, `LGT.SU3Vertex.Excess.movingSecond` — `Pᵀ` and `Q` as
  functions of `z ∈ [0, 1]`.

## Main results

* `LGT.SU3Vertex.Excess.movingFirst_eq`, `LGT.SU3Vertex.Excess.movingSecond_eq` — their values for
  `z ≠ 0`.
* `LGT.SU3Vertex.Excess.movingFirst_zero`, `LGT.SU3Vertex.Excess.movingSecond_zero` — the limits
  at `z = 0`.
* `LGT.SU3Vertex.Excess.movingFirst_nonzero`, `LGT.SU3Vertex.Excess.movingSecond_nonzero` — no
  column vanishes.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

/-- The transpose of `V_n(t + 1)⁻¹ V_n(t)` as a function of `z = 1/(t + 1)` in `[0, 1]`. The
transpose is used so that the quadratic equation acts on columns. -/
def movingFirst : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (coordinates (s.movingBasis n 1 z) (s.movingBasis n 0 z) 1)ᵀ

/-- The matrix `V_{n+1}(t)⁻¹ E V_n(t + 1)` as a function of `z = 1/(t + 1)` in `[0, 1]`. -/
def movingSecond : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  coordinates (s.movingBasis (n + 1) 0 z) (s.movingBasis n 1 z) (pairInclusion n)

/-- The matrix `Pᵀ` is continuous in `z ∈ [0, 1]`. -/
theorem continuous_movingFirst : Continuous (s.movingFirst n) :=
  ((s.continuous_movingBasis_inv n 1 zero_le_one).matrix_mul
    (continuous_const.matrix_mul (s.continuous_movingBasis n 0 le_rfl))).matrix_transpose

/-- The matrix `Q` is continuous in `z ∈ [0, 1]`. -/
theorem continuous_movingSecond : Continuous (s.movingSecond n) :=
  (s.continuous_movingBasis_inv (n + 1) 0 le_rfl).matrix_mul
    (continuous_const.matrix_mul (s.continuous_movingBasis n 1 zero_le_one))

/-- At `z = 0` the first factor is the identity. -/
theorem movingFirst_zero : s.movingFirst n 0 = 1 := by
  simp [movingFirst, movingBasis_zero, coordinates_apply]

/-- At `z = 0` the second factor is the matrix `E` with ones at `i = j` and `i = j + 1`. -/
theorem movingSecond_zero : s.movingSecond n 0 = pairInclusion n := by
  simp [movingSecond, movingBasis_zero, coordinates_apply]

/-- For `z ≠ 0` and `t = 1/z - 1` the matrix `s.movingFirst n z` is the transpose of
`P(t) = s.first n t`. -/
theorem movingFirst_eq (hz : z ≠ 0) : s.movingFirst n z = (s.first n (magnitude z))ᵀ := by
  rw [movingFirst, s.movingBasis_eq n 0 z le_rfl hz, s.movingBasis_eq n 1 z zero_le_one hz,
    add_zero, first]

/-- For `z ≠ 0` and `t = 1/z - 1` the matrix `s.movingSecond n z` is `Q(t) = s.second n t`. -/
theorem movingSecond_eq (hz : z ≠ 0) : s.movingSecond n z = s.second n (magnitude z) := by
  rw [movingSecond, s.movingBasis_eq (n + 1) 0 z le_rfl hz,
    s.movingBasis_eq n 1 z zero_le_one hz, add_zero, second]

/-- For `z ≠ 0` every column of `Pᵀ` has a nonzero entry. -/
theorem movingFirst_nonzero (hz : z ≠ 0) (j : Fin (n + 1)) :
    ∃ i, s.movingFirst n z i j ≠ 0 := by
  have ht := magnitude_nonneg hz
  have hv := s.basis_isUnit n zero_le_one (s.rho_pos n (show 0 ≤ magnitude z + 1 by linarith))
  have hw := s.basis_isUnit n zero_le_one (s.rho_pos n ht)
  rw [s.movingFirst_eq n z hz]
  have hu : IsUnit (s.first n (magnitude z)) := by
    rw [first, coordinates_apply, one_mul]
    exact (isUnit_nonsing_inv_iff.mpr hv).mul hw
  exact Function.ne_iff.mp ((linearIndependent_row_iff_isUnit.mpr hu).ne_zero j)

/-- For `z ≠ 0` every column of `Q` has a nonzero entry. -/
theorem movingSecond_nonzero (hz : z ≠ 0) (j : Fin (n + 1)) :
    ∃ i, s.movingSecond n z i j ≠ 0 := by
  let V := s.basis (n + 1) 1 (s.rho (n + 1) (magnitude z))
  let W := s.basis n 1 (s.rho n (magnitude z + 1))
  have ht := magnitude_nonneg hz
  have hv : IsUnit V := s.basis_isUnit _ zero_le_one (s.rho_pos _ ht)
  have hw (k : Fin (n + 1)) : 0 < W k j :=
    s.basis_pos n one_pos (s.rho_pos n (by linarith)) k j
  have hi : 0 < (pairInclusion n * W) j.castSucc j := by
    refine Finset.sum_pos' ?_ ⟨j, Finset.mem_univ _, ?_⟩
    · intro k _
      apply mul_nonneg _ (hw k).le
      simp only [pairInclusion, Matrix.of_apply]
      split_ifs <;> norm_num
    · apply mul_pos _ (hw j)
      simp [pairInclusion, j.castSucc_lt_succ.ne]
  have he : V * s.movingSecond n z = pairInclusion n * W := by
    rw [s.movingSecond_eq n z hz, second, coordinates_apply]
    exact mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det V).mp hv)
  by_contra! h
  rw [← he] at hi
  simp [Matrix.mul_apply, h] at hi

/-- The entries of `E = pairInclusion n` are nonnegative, and `E_{ij} = 0` implies
`(i - j) (i - j - 1) > 0`. -/
theorem inclusion_initial (i : Fin (n + 2)) (j : Fin (n + 1)) :
    0 ≤ pairInclusion n i j ∧ (pairInclusion n i j = 0 →
      0 < ((i.val : ℝ) - j.val) * ((i.val : ℝ) - j.val - 1)) := by
  constructor
  · simp only [pairInclusion, Matrix.of_apply]
    split_ifs <;> norm_num
  intro h
  have h₁ : i.val ≠ j.val := by
    intro he
    have e : i = j.castSucc := Fin.ext he
    simp [pairInclusion, e, j.castSucc_lt_succ.ne] at h
  have h₂ : i.val ≠ j.val + 1 := by
    intro he
    have e : i = j.succ := Fin.ext he
    simp [pairInclusion, e, j.castSucc_lt_succ.ne'] at h
  rcases lt_or_gt_of_ne h₁ with hl | hl
  · have hlt : (i.val : ℝ) < j.val := by exact_mod_cast hl
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (by linarith)
  have hgt : (j.val : ℝ) + 1 < i.val := by exact_mod_cast (show j.val + 1 < i.val by omega)
  exact mul_pos (by linarith) (by linarith)

end LGT.SU3Vertex.Excess
