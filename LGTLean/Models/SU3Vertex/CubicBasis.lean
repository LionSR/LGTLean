/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicPascal
import LGTLean.Net.Krylov.JacobiPath

/-!
# Continuous cubic eigenvectors with signs fixed at the diagonal endpoint

In the stronger question in `docs/conjectures/seventh_casimir.md` (motivation,
arXiv:2407.19181v2, lines 687–691 and 883–885) the signs and order of all
the eigenvectors matter. We normalize column `j` by requiring its alternating
sum to be `(-1)^j`. This works all the way to the diagonal matrix at `ζ = 0`,
where the eigenbasis becomes the identity. We use the signed Pascal change
of coordinates to construct this basis and its inverse continuously.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) {ζ ρ : ℝ}

/-- For `ζ ≥ 0` and `ρ > 0`, the eigenvalues in decreasing order. -/
def values (ζ ρ : ℝ) : Fin (n + 1) → ℝ :=
  levels n (s.lower n ζ) (s.middle n ζ ρ) (s.upper n ζ ρ)

/-- For `ζ ≥ 0` and `ρ > 0`, the eigenvectors in monomial coordinates
with prescribed alternating sums. -/
def basis (ζ ρ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (pascal n)⁻¹ * frame (s.lower n ζ) (s.middle n ζ ρ) (s.upper n ζ ρ)
    (fun j ↦ (-1 : ℝ) ^ j.val)

theorem pascal_basis (ζ ρ : ℝ) :
    pascal n * s.basis n ζ ρ =
      frame (s.lower n ζ) (s.middle n ζ ρ) (s.upper n ζ ρ) (fun j ↦ (-1 : ℝ) ^ j.val) :=
  mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp (pascal_isUnit n))

theorem alternating_sum (ζ ρ : ℝ) (j : Fin (n + 1)) :
    ∑ i, (-1 : ℝ) ^ i.val * s.basis n ζ ρ i j = (-1 : ℝ) ^ j.val := by
  simp_rw [← pascal_zero]
  change (pascal n * s.basis n ζ ρ) 0 j = _
  rw [s.pascal_basis, frame_zero, pascal_zero]

theorem cubic_zero (ρ : ℝ) :
    s.cubic n 0 ρ = diagonal (fun i : Fin (n + 1) ↦ -ρ * i.val) := by
  ext i j
  simp [cubic, tri, diagonalAt, diagonal_apply]

private theorem left_strict (hρ : 0 < ρ) :
    StrictAnti (fun i : Fin (n + 1) ↦ -ρ * i.val) :=
  fun _ _ h ↦ mul_lt_mul_of_neg_left (Nat.cast_lt.mpr h) (neg_neg_of_pos hρ)

theorem values_zero (hρ : 0 < ρ) :
    s.values n 0 ρ = fun i : Fin (n + 1) ↦ -ρ * i.val := by
  have he : (fun i : Fin (n + 1) ↦ s.middle n 0 ρ i) =
      fun i : Fin (n + 1) ↦ -ρ * i.val := by
    funext i
    simp [middle, mul_comm]
  exact (levels_zero (d := s.middle n 0 ρ) (by simp [lower])
    (he.symm ▸ (left_strict n hρ).antitone)).trans he

theorem basis_zero (hρ : 0 < ρ) : s.basis n 0 ρ = 1 := by
  have he : tri n (s.lower n 0) (s.middle n 0 ρ) (s.upper n 0 ρ) * pascal n =
      pascal n * diagonal (levels n (s.lower n 0) (s.middle n 0 ρ) (s.upper n 0 ρ)) := by
    change _ = pascal n * diagonal (s.values n 0 ρ)
    rw [← s.pascal_cubic, s.cubic_zero, s.values_zero n hρ]
  unfold basis
  rw [frame_eq (fun i hi ↦ (s.upper_neg n 0 ρ le_rfl hρ i hi).ne) he (pascal_zero (n := n))]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (pascal_isUnit n))

theorem values_strictAnti (hζ : 0 ≤ ζ) (hρ : 0 < ρ) : StrictAnti (s.values n ζ ρ) := by
  rcases hζ.eq_or_lt with h | h
  · rw [← h, s.values_zero n hρ]
    exact left_strict n hρ
  exact levels_strictAnti (s.lower_neg n ζ h) (s.upper_neg n ζ ρ hζ hρ)

theorem cubic_basis (hζ : 0 ≤ ζ) (hρ : 0 < ρ) :
    s.cubic n ζ ρ * s.basis n ζ ρ = s.basis n ζ ρ * diagonal (s.values n ζ ρ) := by
  rcases hζ.eq_or_lt with h | h
  · rw [← h, s.basis_zero n hρ, s.values_zero n hρ, s.cubic_zero, mul_one, one_mul]
  apply (pascal_isUnit n).mul_right_inj.mp
  rw [← mul_assoc, s.pascal_cubic, mul_assoc, ← mul_assoc (pascal n), s.pascal_basis]
  exact frame_eigen (s.lower_neg n ζ h) (s.upper_neg n ζ ρ hζ hρ)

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

theorem continuous_basis_inv (hζ : ∀ z, 0 ≤ ζ z) (hρ : ∀ z, 0 < ρ z) :
    Continuous fun z ↦ (s.basis n (ζ z) (ρ z))⁻¹ := by
  have h := s.continuous_basis n hc hd hζ hρ
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.matrix_det.inv₀ fun z ↦
    ((isUnit_iff_isUnit_det _).mp (s.basis_isUnit n (hζ z) (hρ z))).ne_zero).smul h.matrix_adjugate

end Continuity

end LGT.SU3Vertex.Excess
