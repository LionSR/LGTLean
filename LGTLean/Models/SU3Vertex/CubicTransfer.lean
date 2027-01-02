/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicMixed
import LGTLean.Net.CommutingPencil.QuadraticModes
import LGTLean.Net.CommutingPencil.CauchyBinet

/-!
# The two factors of determinant creation in cubic coordinates

The first factor changes the baryon number and the second changes the
length. In cubic coordinates the rows of the first factor and the columns
of the second satisfy quadratic equations with strictly ordered slopes.
Consequently entrywise sign conditions suffice for the strict total
positivity problem in `docs/conjectures/seventh_casimir.md` (motivation,
arXiv:2407.19181v2, lines 883–885).
-/

open Matrix ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (t : ℝ)

/-- First factor, from baryon magnitude `t` to `t+1` at fixed length. -/
def first : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  coordinates (s.basis n 1 (s.rho n (t + 1))) (s.basis n 1 (s.rho n t)) 1

/-- Second factor, from the shorter chain at `t+1` to the longer one at `t`. -/
def second : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  coordinates (s.basis (n + 1) 1 (s.rho (n + 1) t)) (s.basis n 1 (s.rho n (t + 1)))
    (pairInclusion n)

theorem creation_factor (ht : 0 ≤ t) : s.creation n t = s.second n t * s.first n t := by
  have hw := s.basis_isUnit n zero_le_one (s.rho_pos n (show 0 ≤ t + 1 by linarith))
  rw [first, second, ← coordinates_mul _ hw, Matrix.mul_one]
  rfl

def firstSlope (x : ℝ) : ℝ := 2 * s.bias n - 2 * s.ratioGap n t * x

def firstConstant (x : ℝ) : ℝ := (s.ratioGap n t - 1) * x ^ 2 - 2 * s.bias n * x

def secondSlope (x : ℝ) : ℝ := s.mixedLeft n - 2 * (s.scale n t + 1) * x

def secondConstant (x : ℝ) : ℝ :=
  (s.scale n t + 2) * x ^ 2 + s.mixedRight n * x + s.mixedConst n t

variable {t}

theorem first_modes (ht : 0 ≤ t) :
    QuadraticModes (s.spectrum n t) (s.partner n t)ᵀ (s.first n t)ᵀ (s.ratioGap n t + 1)
      (fun j ↦ s.firstSlope n t (s.spectrum n (t + 1) j))
      (fun j ↦ s.firstConstant n t (s.spectrum n (t + 1) j)) := by
  let V := s.basis n 1 (s.rho n (t + 1))
  let W := s.basis n 1 (s.rho n t)
  have ht' : 0 ≤ t + 1 := by linarith
  have hv : IsUnit V := s.basis_isUnit n zero_le_one (s.rho_pos n ht')
  have hw : IsUnit W := s.basis_isUnit n zero_le_one (s.rho_pos n ht)
  let A := diagonal (s.spectrum n (t + 1))
  let B := diagonal (s.spectrum n t)
  have hl : coordinates V V (s.H n (t + 1)) = A := coordinates_eigen hv (s.H_basis n ht')
  have hr : coordinates W W (s.H n t) = B := coordinates_eigen hw (s.H_basis n ht)
  have hy : coordinates V W (s.J n t) = s.first n t * s.partner n t := by
    change _ = coordinates V W 1 * coordinates W W (s.J n t)
    rw [← coordinates_mul _ hw, one_mul]
  have hx : coordinates V W (s.H n (t + 1)) = A * s.first n t := by
    change _ = A * coordinates V W 1
    rw [← hl, ← coordinates_mul _ hv, mul_one]
  have hz : coordinates V W (s.H n t) = s.first n t * B := by
    change _ = coordinates V W 1 * B
    rw [← hr, ← coordinates_mul _ hw, one_mul]
  have he := congrArg (coordinates V W) (s.same_interval n t)
  rw [map_smul, hy, map_add, map_add, map_sub, map_smul, map_smul, map_smul, map_smul,
    map_sub, coordinates_mul V hv W, coordinates_mul V hv W, coordinates_mul V hw W,
    hl, hr, hx, hz] at he
  intro i j
  have e := Matrix.ext_iff.mpr he j i
  simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    diagonal_mul, mul_diagonal] at e
  simp only [← transpose_mul, transpose_apply, firstSlope, firstConstant]
  linear_combination e

theorem second_modes (ht : 0 ≤ t) :
    QuadraticModes (s.spectrum (n + 1) t) (s.partner (n + 1) t) (s.second n t)
      (s.scale (n + 1) t)
      (fun j ↦ s.secondSlope (n + 1) t (s.spectrum n (t + 1) j))
      (fun j ↦ s.secondConstant (n + 1) t (s.spectrum n (t + 1) j)) := by
  let V := s.basis (n + 1) 1 (s.rho (n + 1) t)
  let W := s.basis n 1 (s.rho n (t + 1))
  have ht' : 0 ≤ t + 1 := by linarith
  have hv : IsUnit V := s.basis_isUnit (n + 1) zero_le_one (s.rho_pos (n + 1) ht)
  have hw : IsUnit W := s.basis_isUnit n zero_le_one (s.rho_pos n ht')
  have hl := coordinates_eigen hv (s.H_basis (n + 1) ht)
  have hr := coordinates_eigen hw (s.H_basis n ht')
  have he := congrArg (coordinates V W) (s.next_interval n t)
  simp only [map_add, map_sub, map_smul] at he
  rw [coordinates_mul V hv W, coordinates_mul V hv W, coordinates_mul V hw W] at he
  simp only [map_sub, coordinates_mul V hv W (s.H (n + 1) t),
    coordinates_mul V hw W (pairInclusion n), hl, hr,
    show coordinates V V (s.J (n + 1) t) = s.partner (n + 1) t from rfl,
    show coordinates V W (pairInclusion n) = s.second n t from rfl] at he
  intro i j
  have e := Matrix.ext_iff.mpr he i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    diagonal_mul, mul_diagonal] at e
  simp only [secondSlope, secondConstant]
  linear_combination e

theorem ratioGap_pos (ht : 0 ≤ t) : 0 < s.ratioGap n t := by
  rw [s.gap_eq]
  linarith [s.scale_pos n t ht]

theorem first_order (ht : 0 ≤ t) :
    StrictMono (fun j ↦ s.firstSlope n t (s.spectrum n (t + 1) j)) := by
  intro i j hij
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (s.spectrum_strictAnti n (show 0 ≤ t + 1 by linarith) hij)
    (mul_pos (by norm_num) (s.ratioGap_pos n ht))) _

theorem second_order (ht : 0 ≤ t) :
    StrictMono (fun j ↦ s.secondSlope (n + 1) t (s.spectrum n (t + 1) j)) := by
  intro i j hij
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (s.spectrum_strictAnti n (show 0 ≤ t + 1 by linarith) hij)
    (mul_pos (by norm_num) (add_pos (s.scale_pos (n + 1) t ht) one_pos))) _

theorem first_pos_of_entries (ht : 0 ≤ t)
    (hY : ∀ i j, i ≠ j → 0 < s.partner n t i j)
    (hP : ∀ i j, 0 < s.first n t i j) : (s.first n t).IsStrictlyTotallyPos := by
  have hp := (s.first_modes n ht).strictlyTotallyPos (s.diagonal_pair n ht).transpose
    (s.spectrum_strictAnti n ht) (fun i j h ↦ hY j i (Ne.symm h)) (fun i j ↦ hP j i)
    (add_pos (s.ratioGap_pos n ht) one_pos) (s.first_order n ht)
  simpa only [transpose_transpose] using hp.transpose

theorem second_pos_of_entries (ht : 0 ≤ t)
    (hY' : ∀ i j, i ≠ j → 0 < s.partner (n + 1) t i j)
    (hQ : ∀ i j, 0 < s.second n t i j) : (s.second n t).IsStrictlyTotallyPos :=
  (s.second_modes n ht).strictlyTotallyPos (s.diagonal_pair (n + 1) ht)
    (s.spectrum_strictAnti (n + 1) ht) hY' hQ (s.scale_pos (n + 1) t ht) (s.second_order n ht)

/-- The inequalities to be checked involve single entries. -/
theorem creation_pos_of_entries (ht : 0 ≤ t)
    (hY : ∀ i j, i ≠ j → 0 < s.partner n t i j)
    (hY' : ∀ i j, i ≠ j → 0 < s.partner (n + 1) t i j)
    (hP : ∀ i j, 0 < s.first n t i j) (hQ : ∀ i j, 0 < s.second n t i j) :
    (s.creation n t).IsStrictlyTotallyPos := by
  rw [s.creation_factor n t ht]
  exact (s.second_pos_of_entries n ht hY' hQ).mul (s.first_pos_of_entries n ht hY hP) (by omega)

end LGT.SU3Vertex.Excess
