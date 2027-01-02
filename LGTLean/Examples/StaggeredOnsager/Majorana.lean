/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Commutators of bilinears in Majorana operators

Let `γ_x` be Majorana operators in a real algebra, `γ_x γ_y + γ_y γ_x = 2 δ_{xy}`, with indices
`x` in a finite set. For a real matrix `X` put `bilinear γ X = (1/4) ∑ X_{xy} γ_x γ_y`. If `X` is
antisymmetric, then

    [bilinear γ X, γ_z] = ∑_x X_{xz} γ_x,    [bilinear γ X, bilinear γ Y] = bilinear γ (X Y - Y X).

So the commutator of two charges `(i/4) ∑ X_{xy} γ_x γ_y` is computed from their antisymmetric
matrices.

## Main definitions

* `LGT.StaggeredOnsager.bilinear`.

## Main results

* `LGT.StaggeredOnsager.bilinear_commutator`, `LGT.StaggeredOnsager.bilinear_lie`.
-/

open Finset Matrix

namespace LGT.StaggeredOnsager

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℝ A]

/-- The bilinear `(1/4) ∑ X_{xy} γ_x γ_y`. -/
noncomputable def bilinear (γ : ι → A) (X : Matrix ι ι ℝ) : A :=
  (1 / 4 : ℝ) • ∑ x, ∑ y, X x y • (γ x * γ y)

variable {γ : ι → A}

/-- For Majorana operators `γ` and an antisymmetric matrix `X`,
`[bilinear γ X, γ_z] = ∑_x X_{xz} γ_x`. -/
lemma bilinear_commutator (hγ : ∀ x y, γ x * γ y + γ y * γ x = if x = y then 2 else 0)
    {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) (z : ι) :
    bilinear γ X * γ z - γ z * bilinear γ X = ∑ x, X x z • γ x := by
  have hX' (x y : ι) : X y x = -X x y := congrFun₂ hX x y
  have h (x y : ι) : γ x * γ y * γ z - γ z * (γ x * γ y) =
      (if y = z then (2 : ℝ) • γ x else 0) - if x = z then (2 : ℝ) • γ y else 0 := by
    have e : γ x * γ y * γ z - γ z * (γ x * γ y) =
        γ x * (γ y * γ z + γ z * γ y) - (γ x * γ z + γ z * γ x) * γ y := by noncomm_ring
    rw [e, hγ, hγ]
    split_ifs <;> simp [two_smul, mul_two, two_mul]
  simp only [bilinear, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum, ← smul_sub,
    ← sum_sub_distrib, h]
  simp only [smul_sub, sum_sub_distrib, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [sum_comm (f := fun x y ↦ if x = z then X x y • (2 : ℝ) • γ y else 0)]
  simp only [sum_ite_eq', mem_univ, ite_true, ← smul_sub, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [hX' x z]
  module

/-- For Majorana operators `γ`, an antisymmetric matrix `X` and any matrix `Y`,
`[bilinear γ X, bilinear γ Y] = bilinear γ (X Y - Y X)`. -/
theorem bilinear_lie (hγ : ∀ x y, γ x * γ y + γ y * γ x = if x = y then 2 else 0)
    {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) (Y : Matrix ι ι ℝ) :
    bilinear γ X * bilinear γ Y - bilinear γ Y * bilinear γ X = bilinear γ (X * Y - Y * X) := by
  have hX' (x y : ι) : X y x = -X x y := congrFun₂ hX x y
  have h (z w : ι) : bilinear γ X * (γ z * γ w) - γ z * γ w * bilinear γ X =
      ∑ x, X x z • (γ x * γ w) - ∑ x, X w x • (γ z * γ x) := by
    have e : bilinear γ X * (γ z * γ w) - γ z * γ w * bilinear γ X =
        (bilinear γ X * γ z - γ z * bilinear γ X) * γ w +
          γ z * (bilinear γ X * γ w - γ w * bilinear γ X) := by noncomm_ring
    rw [e, bilinear_commutator hγ hX, bilinear_commutator hγ hX, sum_mul, mul_sum,
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun x _ ↦ smul_mul_assoc _ _ _
    · exact sum_congr rfl fun x _ ↦ by rw [mul_smul_comm, hX' w x, neg_smul]
  conv_lhs => rw [bilinear.eq_def γ Y]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul, ← smul_sub, ← sum_sub_distrib, h]
  rw [bilinear]
  congr 1
  simp only [smul_sub, sum_sub_distrib, Matrix.sub_apply, sub_smul, Matrix.mul_apply, sum_smul,
    smul_sum, smul_smul]
  congr 1
  · rw [sum_congr rfl fun z _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ ↦ sum_congr rfl fun z _ ↦ by rw [mul_comm]
  · exact sum_congr rfl fun z _ ↦ by rw [sum_comm]

end LGT.StaggeredOnsager
