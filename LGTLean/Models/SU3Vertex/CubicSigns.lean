/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicBasis
import LGTLean.Net.Krylov.JacobiSigns
import Mathlib.Topology.Order.IntermediateValue

/-!
# Signs of the eigenvectors of the cubic matrix

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of
order `n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`.

For `ζ ≥ 0`, `ρ > 0` let `V = s.basis n ζ ρ` be the matrix of its eigenvectors, in decreasing
order of the eigenvalue and normalised by `∑ i, (-1)^i V_{ij} = (-1)^j`. The results are, for
`ζ, ρ > 0`,

  `V_{ij} > 0`   and   `(-1)^(i+j) (V⁻¹)_{ij} > 0`   for all `i, j`.

For `ζ = 1` and the value of `ρ` in `CubicExcess.lean` the first one says that the eigenvectors of
the cubic operator of a trivalent `SU(3)` vertex have positive coefficients in the naive kets.

The proof. The diagonal of `C` is strictly decreasing and the two entries `C_{j+1,j}`, `C_{j,j+1}`
have opposite signs. Applying the three-term recurrence from both ends of the chain shows that all
entries of an eigenvector have the same strict sign, and that the entries of a left eigenvector
alternate. So the diagonal entries of `V` and `V⁻¹` never vanish for `ζ > 0`. At `ζ = 0` they are
`1`, and by continuity they are positive for all `ζ`.

The application is the missing-label problem of arXiv:2407.19181v2, lines 687–691.

## Main results

* `LGT.SU3Vertex.Excess.basis_pos` — the entries of `V` are positive.
* `LGT.SU3Vertex.Excess.inverse_pos` — the signs of the entries of `V⁻¹` are `(-1)^(i+j)`.
* `LGT.SU3Vertex.Excess.diagonalAt_dec` — the diagonal of `C` is strictly decreasing.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) {ζ ρ : ℝ}

/-- For `ζ ≥ 0` and `ρ > 0` the diagonal entries of the cubic matrix are strictly decreasing. -/
theorem diagonalAt_dec (hζ : 0 ≤ ζ) (hρ : 0 < ρ) (i : ℕ) (hi : i < n) :
    s.diagonalAt n ζ ρ ((i + 1 : ℕ) : ℝ) < s.diagonalAt n ζ ρ i := by
  have ha := s.ha
  have hb := s.hb
  have hc := s.hc
  have hd := s.hd
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have he : s.A i ≤ s.A (i + 1) := by
    unfold A
    gcongr <;> linarith
  have hf : s.B n (i + 1) ≤ s.B n i := by
    have hh := sub_nonneg.mpr hi'
    have hh' : 0 ≤ (n : ℝ) - i := by linarith
    unfold B
    gcongr <;> linarith
  rw [Nat.cast_add_one, diagonalAt, diagonalAt]
  linarith only [mul_le_mul_of_nonneg_left (sub_le_sub hf he) hζ, hρ]

/-- The rows of `V⁻¹` are left eigenvectors: `V⁻¹ C = diag(values) V⁻¹`, for `ζ ≥ 0`, `ρ > 0`. -/
theorem inverse_cubic (hζ : 0 ≤ ζ) (hρ : 0 < ρ) :
    (s.basis n ζ ρ)⁻¹ * s.cubic n ζ ρ = diagonal (s.values n ζ ρ) * (s.basis n ζ ρ)⁻¹ := by
  have hu := s.basis_isUnit n hζ hρ
  apply hu.mul_left_inj.mp
  rw [mul_assoc, s.cubic_basis n hζ hρ, ← mul_assoc, mul_assoc (diagonal _),
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), one_mul, mul_one]

private theorem column_sign (hζ : 0 < ζ) (hρ : 0 < ρ) (i j : Fin (n + 1)) :
    0 < s.basis n ζ ρ i j * s.basis n ζ ρ j j := by
  have hn := (linearIndependent_col_iff_isUnit.mpr (s.basis_isUnit n hζ.le hρ)).ne_zero j
  have he := eigen_columns.mp (s.cubic_basis n hζ.le hρ) j
  exact tri_same_sign (fun k hk ↦ mul_pos hζ (s.B_pos n (by exact_mod_cast hk)))
    (fun k _ ↦ mul_neg_of_neg_of_pos (neg_neg_of_pos hζ) (s.A_pos (by positivity)))
    (s.diagonalAt_dec n hζ.le hρ) he hn i j

private theorem row_sign (hζ : 0 < ζ) (hρ : 0 < ρ) (i j : Fin (n + 1)) :
    0 < ((-1 : ℝ) ^ j.val * (s.basis n ζ ρ)⁻¹ i j) *
      ((-1 : ℝ) ^ i.val * (s.basis n ζ ρ)⁻¹ i i) := by
  have ht := congrArg Matrix.transpose (s.inverse_cubic n hζ.le hρ)
  rw [transpose_mul, transpose_mul, diagonal_transpose] at ht
  have he := eigen_columns.mp ht i
  have hn := (linearIndependent_row_iff_isUnit.mpr
    (isUnit_nonsing_inv_iff.mpr (s.basis_isUnit n hζ.le hρ))).ne_zero i
  exact tri_left_sign (fun k hk ↦ mul_pos hζ (s.B_pos n (by exact_mod_cast hk)))
    (fun k _ ↦ mul_neg_of_neg_of_pos (neg_neg_of_pos hζ) (s.A_pos (by positivity)))
    (s.diagonalAt_dec n hζ.le hρ) he hn j i

private theorem positive_of_start {f : ℝ → ℝ} (hc : Continuous (fun t ↦ f |t|))
    (h0 : f 0 = 1) (hn : ∀ t, 0 < t → f t ≠ 0) (hζ : 0 ≤ ζ) : 0 < f ζ := by
  by_contra! h
  have ha : f |ζ| ≤ 0 := by rwa [abs_of_nonneg hζ]
  have hb : 0 ≤ f |0| := by simp [h0]
  obtain ⟨t, ht⟩ := intermediate_value_univ ζ 0 hc (show 0 ∈ Set.Icc (f |ζ|) (f |0|) from
    ⟨ha, hb⟩)
  rcases (abs_nonneg t).eq_or_lt with he | he
  · simp [← he, h0] at ht
  · exact hn _ he ht

/-- For `ζ, ρ > 0` all entries of the matrix `V` of normalised eigenvectors of the cubic matrix
are positive. -/
theorem basis_pos (hζ : 0 < ζ) (hρ : 0 < ρ) (i j : Fin (n + 1)) :
    0 < s.basis n ζ ρ i j := by
  have hd : 0 < s.basis n ζ ρ j j := by
    apply positive_of_start (f := fun z ↦ s.basis n z ρ j j) _ _ _ hζ.le
    · exact (s.continuous_basis n continuous_abs continuous_const abs_nonneg
        (fun _ ↦ hρ)).matrix_elem _ _
    · simp [s.basis_zero n hρ]
    · intro z hz h
      have hh := s.column_sign n hz hρ j j
      simp [h] at hh
  exact pos_of_mul_pos_left (s.column_sign n hζ hρ i j) hd.le

/-- For `ζ, ρ > 0` the entry `(i, j)` of `V⁻¹` has the strict sign `(-1)^(i+j)`. -/
theorem inverse_pos (hζ : 0 < ζ) (hρ : 0 < ρ) (i j : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (i.val + j.val) * (s.basis n ζ ρ)⁻¹ i j := by
  have hd : 0 < (s.basis n ζ ρ)⁻¹ i i := by
    apply positive_of_start (f := fun z ↦ (s.basis n z ρ)⁻¹ i i) _ _ _ hζ.le
    · exact (s.continuous_basis_inv n continuous_abs continuous_const abs_nonneg
        (fun _ ↦ hρ)).matrix_elem _ _
    · simp [s.basis_zero n hρ]
    · intro z hz h
      have hh := s.row_sign n hz hρ i i
      simp [h] at hh
  apply pos_of_mul_pos_left _ hd.le
  rw [pow_add]
  convert s.row_sign n hζ hρ i j using 1
  ring

end LGT.SU3Vertex.Excess
