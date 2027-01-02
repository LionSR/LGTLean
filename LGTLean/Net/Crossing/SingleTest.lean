/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.Leakage

/-!
# A local obstruction from a projective commutation relation

A pair of band symmetries commute up to a nontrivial phase. Their local
approximations commute after compression by a new test. If the symmetries
move through the previous tests at small relative cost, the new test
must reduce the Hilbert–Schmidt norm by a fixed factor.

This belongs with the finite-dimensional subspace tools in QICLean.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A B P Q R U V X Y : Matrix n n ℂ} {a b : ℝ}

/-- A pair of symmetries with a detectable phase. The compression of the
approximations is allowed to lose all information outside the tested outcome. -/
structure Witness (R P U V : Matrix n n ℂ) : Prop where
  left : U ∈ unitary (Matrix n n ℂ)
  right : V ∈ unitary (Matrix n n ℂ)
  stable_left : Commute R U
  stable_right : Commute R V
  phase : ∃ z : ℂ, 1 ≤ ‖1 - z‖ ∧ U * V = z • (V * U)
  approx : ∃ A B : Matrix n n ℂ, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
    ‖U - A‖ ≤ 1 / 32 ∧ ‖V - B‖ ≤ 1 / 32 ∧ Commute (P * A * P) (P * B * P)

theorem Witness.separation (w : Witness R P U V) (X : Matrix n n ℂ) :
    hs X ≤ hs (U * V * X - V * U * X) := by
  obtain ⟨z, hz, he⟩ := w.phase
  have hs' (Y : Matrix n n ℂ) : Y - z • Y = (1 - z) • Y := by rw [sub_smul, one_smul]
  rw [hs_sub_rev, he, Matrix.smul_mul, hs', hs_smul, hs_unitary_mul (mul_mem w.right w.left)]
  exact le_mul_of_one_le_left (hs_nonneg _) hz

theorem Witness.rejection (w : Witness R P U V) (hP : IsStarProjection P)
    (h1 : drift Q U R ≤ b) (h2 : drift Q V R ≤ b) :
    7 / 8 * hs (Q * R) ≤ 6 * hs ((1 - P) * (Q * R)) + 6 * b := by
  obtain ⟨A, B, hA, hB, he, hf, hc⟩ := w.approx
  have hc' : P * A * P * B * P = P * B * P * A * P := by
    have eq := hc.eq
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ P P, hP.isIdempotentElem.eq] at eq
    exact eq
  have hl := double_approx hP w.left w.right w.stable_left w.stable_right hA hB he hf h1 h2
  have hr := double_approx hP w.right w.left w.stable_right w.stable_left hB hA hf he h2 h1
  rw [← hc', hs_sub_rev] at hr
  have h := (w.separation (Q * R)).trans ((hs_triangle _ _ _).trans (add_le_add hl hr))
  linarith only [h]

/-- Upper bound for the fraction of Hilbert–Schmidt norm surviving a test. -/
def survival : ℝ := 127 / 128

theorem survival_pos : 0 < survival := by norm_num [survival]

theorem survival_lt_one : survival < 1 := by norm_num [survival]

private theorem survival_bound {u v p : ℝ} (hu : 0 ≤ u) (hb : u ≤ b)
    (he : p ^ 2 + v ^ 2 = u ^ 2) (h : 7 / 8 * u ≤ 6 * v + 6 * (b / 64)) :
    p ≤ survival * b := by
  have hb0 := hu.trans hb
  have hpu : p ≤ u := by nlinarith [sq_nonneg v]
  unfold survival
  by_contra! hgt
  have hp' := pow_le_pow_left₀ (by positivity) hgt.le 2
  have hu' := pow_le_pow_left₀ hu hb 2
  have hv : v ≤ b / 8 := by nlinarith only [hp', hu', he, sq_nonneg b, hb0]
  linarith only [h, hv, hgt, hpu, hb0]

/-- **A multiplicative bound after one more test.** It suffices to control
the two commutators on the invariant input at the scale of the previous bound. -/
theorem Witness.contract (w : Witness R P U V) (hP : IsStarProjection P)
    (h : hs (Q * R) ≤ b) (h1 : drift Q U R ≤ b / 64) (h2 : drift Q V R ≤ b / 64) :
    hs (P * Q * R) ≤ survival * b := by
  rw [Matrix.mul_assoc]
  exact survival_bound (hs_nonneg _) h (hs_pythagoras hP _)
    (w.rejection hP h1 h2)

end ManyBody.Crossing

end
