/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicPascal
import LGTLean.Net.Krylov.JacobiPath

/-!
# The ordered eigenbasis of the cubic matrix, continuous up to its diagonal limit

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of
order `n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`.

For `ζ = 1` and a suitable `ρ` this is the matrix of the cubic operator of a trivalent `SU(3)`
vertex in the naive kets of a sector (`CubicExcess.lean`).

For `ζ ≥ 0` and `ρ > 0` the matrix `C` has `n + 1` distinct real eigenvalues. This file defines
the list `s.values n ζ ρ` of the eigenvalues in decreasing order, and the matrix
`V = s.basis n ζ ρ` whose column `j` is the eigenvector for the `j`-th eigenvalue, normalised by

  `∑ i, (-1)^i V_{ij} = (-1)^j`.

At `ζ = 0` the matrix `C` is diagonal and `V = 1`. Eigenvalues, `V` and `V⁻¹` are continuous
functions of `(ζ, ρ)` for `ζ ≥ 0`, `ρ > 0`, including `ζ = 0`.

The proof uses the signed Pascal matrix `P_{ij} = (-1)^j (j choose i)`. By `Excess.pascal_cubic`,
`P C P⁻¹` is a tridiagonal matrix whose off-diagonal entries are negative for `ζ > 0`. The
eigenvectors of such a matrix have nonzero first entry and are given by the three-term recurrence
from it. The first row of `P` is the alternating row, so a prescribed first entry becomes the
normalisation above.

Motivation: the stronger question in `docs/conjectures/seventh_casimir.md` (arXiv:2407.19181v2,
lines 687–691 and 883–885), in which the signs and the order of all eigenvectors matter.

## Main definitions

* `LGT.SU3Vertex.Excess.values`, `LGT.SU3Vertex.Excess.basis` — the eigenvalues and eigenvectors.

## Main results

* `LGT.SU3Vertex.Excess.cubic_basis` — `C V = V diag(values)`.
* `LGT.SU3Vertex.Excess.values_strictAnti`, `LGT.SU3Vertex.Excess.basis_isUnit`,
  `LGT.SU3Vertex.Excess.alternating_sum`, `LGT.SU3Vertex.Excess.basis_zero`.
* `LGT.SU3Vertex.Excess.continuous_basis`, `LGT.SU3Vertex.Excess.continuous_basis_inv`.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) {ζ ρ : ℝ}

/-- The eigenvalues of `C = s.cubic n ζ ρ` in decreasing order, for `ζ ≥ 0` and `ρ > 0`. -/
def values (ζ ρ : ℝ) : Fin (n + 1) → ℝ :=
  levels n (s.lower n ζ) (s.middle n ζ ρ) (s.upper n ζ ρ)

/-- The matrix `V` whose columns are the eigenvectors of `C = s.cubic n ζ ρ`, in decreasing order
of the eigenvalue and with `∑ i, (-1)^i V_{ij} = (-1)^j`, for `ζ ≥ 0` and `ρ > 0`. -/
def basis (ζ ρ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (pascal n)⁻¹ * frame (s.lower n ζ) (s.middle n ζ ρ) (s.upper n ζ ρ)
    (fun j ↦ (-1 : ℝ) ^ j.val)

/-- In signed Pascal coordinates the eigenvectors are the solutions of a three-term recurrence
with first entry `(-1)^j`. -/
theorem pascal_basis (ζ ρ : ℝ) :
    pascal n * s.basis n ζ ρ =
      frame (s.lower n ζ) (s.middle n ζ ρ) (s.upper n ζ ρ) (fun j ↦ (-1 : ℝ) ^ j.val) :=
  mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp (pascal_isUnit n))

/-- The normalisation `∑ i, (-1)^i V_{ij} = (-1)^j` of column `j`. -/
theorem alternating_sum (ζ ρ : ℝ) (j : Fin (n + 1)) :
    ∑ i, (-1 : ℝ) ^ i.val * s.basis n ζ ρ i j = (-1 : ℝ) ^ j.val := by
  simp_rw [← pascal_zero]
  change (pascal n * s.basis n ζ ρ) 0 j = _
  rw [s.pascal_basis, frame_zero, pascal_zero]

/-- At `ζ = 0` the matrix `C` is diagonal with entries `-ρ i`. -/
theorem cubic_zero (ρ : ℝ) :
    s.cubic n 0 ρ = diagonal (fun i : Fin (n + 1) ↦ -ρ * i.val) := by
  ext i j
  simp [cubic, tri, diagonalAt, diagonal_apply]

private theorem left_strict (hρ : 0 < ρ) :
    StrictAnti (fun i : Fin (n + 1) ↦ -ρ * i.val) :=
  fun _ _ h ↦ mul_lt_mul_of_neg_left (Nat.cast_lt.mpr h) (neg_neg_of_pos hρ)

/-- At `ζ = 0` and `ρ > 0` the `i`-th eigenvalue is `-ρ i`. -/
theorem values_zero (hρ : 0 < ρ) :
    s.values n 0 ρ = fun i : Fin (n + 1) ↦ -ρ * i.val := by
  have he : (fun i : Fin (n + 1) ↦ s.middle n 0 ρ i) =
      fun i : Fin (n + 1) ↦ -ρ * i.val := by
    funext i
    simp [middle, mul_comm]
  exact (levels_zero (d := s.middle n 0 ρ) (by simp [lower])
    (he.symm ▸ (left_strict n hρ).antitone)).trans he

/-- At `ζ = 0` and `ρ > 0` the eigenbasis is the identity matrix. -/
theorem basis_zero (hρ : 0 < ρ) : s.basis n 0 ρ = 1 := by
  have he : tri n (s.lower n 0) (s.middle n 0 ρ) (s.upper n 0 ρ) * pascal n =
      pascal n * diagonal (levels n (s.lower n 0) (s.middle n 0 ρ) (s.upper n 0 ρ)) := by
    change _ = pascal n * diagonal (s.values n 0 ρ)
    rw [← s.pascal_cubic, s.cubic_zero, s.values_zero n hρ]
  unfold basis
  rw [frame_eq (fun i hi ↦ (s.upper_neg n 0 ρ le_rfl hρ i hi).ne) he (pascal_zero (n := n))]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (pascal_isUnit n))

/-- For `ζ ≥ 0` and `ρ > 0` the eigenvalues are strictly decreasing in their index. -/
theorem values_strictAnti (hζ : 0 ≤ ζ) (hρ : 0 < ρ) : StrictAnti (s.values n ζ ρ) := by
  rcases hζ.eq_or_lt with h | h
  · rw [← h, s.values_zero n hρ]
    exact left_strict n hρ
  exact levels_strictAnti (s.lower_neg n ζ h) (s.upper_neg n ζ ρ hζ hρ)

/-- The eigenvalue equation `C V = V diag(values)`, for `ζ ≥ 0` and `ρ > 0`. -/
theorem cubic_basis (hζ : 0 ≤ ζ) (hρ : 0 < ρ) :
    s.cubic n ζ ρ * s.basis n ζ ρ = s.basis n ζ ρ * diagonal (s.values n ζ ρ) := by
  rcases hζ.eq_or_lt with h | h
  · rw [← h, s.basis_zero n hρ, s.values_zero n hρ, s.cubic_zero, mul_one, one_mul]
  apply (pascal_isUnit n).mul_right_inj.mp
  rw [← mul_assoc, s.pascal_cubic, mul_assoc, ← mul_assoc (pascal n), s.pascal_basis]
  exact frame_eigen (s.lower_neg n ζ h) (s.upper_neg n ζ ρ hζ hρ)

/-- The matrix `V` of eigenvectors is invertible for `ζ ≥ 0` and `ρ > 0`. -/
theorem basis_isUnit (hζ : 0 ≤ ζ) (hρ : 0 < ρ) : IsUnit (s.basis n ζ ρ) := by
  rcases hζ.eq_or_lt with h | h
  · rw [← h, s.basis_zero n hρ]
    exact isUnit_one
  exact (isUnit_nonsing_inv_iff.mpr (pascal_isUnit n)).mul
    (frame_isUnit (s.lower_neg n ζ h) (s.upper_neg n ζ ρ hζ hρ) fun j ↦ pow_ne_zero _ (by simp))

section Continuity

variable {α : Type*} [TopologicalSpace α] {ζ ρ : α → ℝ}
  (hc : Continuous ζ) (hd : Continuous ρ)

include hc hd

/-- Each eigenvalue is a continuous function of the parameters `ζ` and `ρ`. -/
theorem continuous_values (i : Fin (n + 1)) :
    Continuous fun z ↦ s.values n (ζ z) (ρ z) i := by
  unfold values
  apply continuous_levels
  · intro j
    unfold lower
    fun_prop
  · intro j
    unfold middle
    fun_prop
  · intro j
    unfold upper
    fun_prop

/-- The eigenbasis `V` is continuous in `ζ ≥ 0` and `ρ > 0`, also at `ζ = 0`. -/
theorem continuous_basis (hζ : ∀ z, 0 ≤ ζ z) (hρ : ∀ z, 0 < ρ z) :
    Continuous fun z ↦ s.basis n (ζ z) (ρ z) := by
  unfold basis
  refine continuous_const.matrix_mul (continuous_frame ?_ ?_ ?_ ?_)
  · intro j
    unfold lower
    fun_prop
  · intro j
    unfold middle
    fun_prop
  · intro j
    unfold upper
    fun_prop
  · exact fun z i hi ↦ (s.upper_neg n _ _ (hζ z) (hρ z) i hi).ne

/-- The inverse `V⁻¹` is continuous in `ζ ≥ 0` and `ρ > 0`, also at `ζ = 0`. -/
theorem continuous_basis_inv (hζ : ∀ z, 0 ≤ ζ z) (hρ : ∀ z, 0 < ρ z) :
    Continuous fun z ↦ (s.basis n (ζ z) (ρ z))⁻¹ := by
  have h := s.continuous_basis n hc hd hζ hρ
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.matrix_det.inv₀ fun z ↦
    ((isUnit_iff_isUnit_det _).mp (s.basis_isUnit n (hζ z) (hρ z))).ne_zero).smul h.matrix_adjugate

end Continuity

end LGT.SU3Vertex.Excess
