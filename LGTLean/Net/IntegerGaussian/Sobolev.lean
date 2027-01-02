/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Line

/-!
# A uniform Sobolev inequality in a rectangular box

Apply the line estimate to the three directions. Two applications of
Cauchy–Schwarz give the three-dimensional Loomis–Whitney inequality.
The resulting bound on the sixth power uses the unnormalized counting
measure and the Dirichlet energy.
-/

open Finset
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

section

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Three nonnegative functions, each missing one coordinate. -/
theorem loom (a : Y → Z → ℝ) (b : X → Z → ℝ) (c : X → Y → ℝ)
    (ha : ∀ y z, 0 ≤ a y z) (hb : ∀ x z, 0 ≤ b x z) (hc : ∀ x y, 0 ≤ c x y) :
    (∑ x, ∑ y, ∑ z, √(c x y) * (√(a y z) * √(b x z))) ≤
      √(∑ x, ∑ y, c x y) * √((∑ x, ∑ z, b x z) * ∑ y, ∑ z, a y z) := by
  let d : X × Y → ℝ := fun p ↦ (∑ z, a p.2 z) * ∑ z, b p.1 z
  have hd (p : X × Y) : 0 ≤ d p :=
    mul_nonneg (sum_nonneg fun z _ ↦ ha _ z) (sum_nonneg fun z _ ↦ hb _ z)
  have he : ∑ p, d p = (∑ x, ∑ z, b x z) * ∑ y, ∑ z, a y z := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_comm _ _
  have H := Real.sum_sqrt_mul_sqrt_le univ (fun p : X × Y ↦ hc p.1 p.2) hd
  rw [he, Fintype.sum_prod_type, Fintype.sum_prod_type] at H
  refine le_trans (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_) H
  rw [← mul_sum, show √(d (x, y)) = _ from Real.sqrt_mul
    (sum_nonneg fun z _ ↦ ha y z) (∑ z, b x z)]
  exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ (ha y) (hb x))
    (Real.sqrt_nonneg _)

end

variable {l m n : ℕ}

/-- A rectangular array. A side may have length one. -/
abbrev Sites (l m n : ℕ) := Fin l × Fin m × Fin n

/-- Bilinear form of the Dirichlet Laplacian. -/
def energy (f g : Sites l m n → ℝ) : ℝ :=
  (∑ y, ∑ z, line (fun x ↦ f (x, y, z)) (fun x ↦ g (x, y, z))) +
  (∑ x, ∑ z, line (fun y ↦ f (x, y, z)) (fun y ↦ g (x, y, z))) +
  ∑ x, ∑ y, line (fun z ↦ f (x, y, z)) (fun z ↦ g (x, y, z))

theorem energy_nonneg (f : Sites l m n → ℝ) : 0 ≤ energy f f := by
  unfold energy
  exact add_nonneg (add_nonneg
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ line_nonneg _)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ line_nonneg _))
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ line_nonneg _)

private def bound (f : Fin n → ℝ) : ℝ :=
  8 * √(line f f) * √(∑ i, f i ^ 6)

private theorem bound_nn (f : Fin n → ℝ) : 0 ≤ bound f := by
  unfold bound
  positivity

private theorem sum_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Fin n → ℝ) {Q M : ℝ}
    (hQ : (∑ x, ∑ y, line (f x y) (f x y)) ≤ Q)
    (hM : (∑ x, ∑ y, ∑ i, f x y i ^ 6) = M) :
    ∑ x, ∑ y, bound (f x y) ≤ 8 * √Q * √M := by
  have H := Real.sum_sqrt_mul_sqrt_le univ (fun p : X × Y ↦ line_nonneg (f p.1 p.2))
    (fun p : X × Y ↦ sum_nonneg (s := univ) (fun i _ ↦
      show 0 ≤ f p.1 p.2 i ^ 6 by positivity))
  simp only [Fintype.sum_prod_type] at H
  rw [hM] at H
  simp only [bound, mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (H.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _)))
    (by norm_num)

private theorem eliminate {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (h : M ^ 2 ≤ (8 * √Q * √M) ^ 3) : M ≤ 8 ^ 6 * Q ^ 3 := by
  rcases hM.eq_or_lt with hM | hM
  · rw [← hM]
    positivity
  apply le_of_mul_le_mul_right _ (pow_pos hM 3)
  calc
    M * M ^ 3 = (M ^ 2) ^ 2 := by ring
    _ ≤ ((8 * √Q * √M) ^ 3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h _
    _ = ((8 : ℝ) ^ 2 * √Q ^ 2 * √M ^ 2) ^ 3 := by ring
    _ = _ := by rw [Real.sq_sqrt hQ, Real.sq_sqrt hM.le]; ring

/-- The box Sobolev inequality with zero boundary heights. -/
theorem sobolev (f : Sites l m n → ℝ) :
    ∑ i, f i ^ 6 ≤ 8 ^ 6 * energy f f ^ 3 := by
  let a y z := bound (fun x ↦ f (x, y, z))
  let b x z := bound (fun y ↦ f (x, y, z))
  let c x y := bound (fun z ↦ f (x, y, z))
  let M := ∑ i, f i ^ 6
  let Q := energy f f
  let B := 8 * √Q * √M
  have ha (y z) : 0 ≤ a y z := bound_nn _
  have hb (x z) : 0 ≤ b x z := bound_nn _
  have hc (x y) : 0 ≤ c x y := bound_nn _
  have h : M ≤ √(∑ x, ∑ y, c x y) *
      √((∑ x, ∑ z, b x z) * ∑ y, ∑ z, a y z) := by
    unfold M
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine le_trans (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ ?_)
      (loom a b c ha hb hc)
    rw [← Real.sqrt_mul (ha y z), ← Real.sqrt_mul (hc x y)]
    apply Real.le_sqrt_of_sq_le
    rw [show (f (x, y, z) ^ 6) ^ 2 =
        f (x, y, z) ^ 4 * (f (x, y, z) ^ 4 * f (x, y, z) ^ 4) by ring]
    exact mul_le_mul (fourth_le_line (fun z ↦ f (x, y, z)) z)
      (mul_le_mul (fourth_le_line (fun x ↦ f (x, y, z)) x)
        (fourth_le_line (fun y ↦ f (x, y, z)) y) (by positivity) (ha _ _))
      (by positivity) (hc _ _)
  have h₁ : ∑ y, ∑ z, a y z ≤ B := by
    refine sum_bound (fun y z x ↦ f (x, y, z)) ?_ ?_
    · unfold Q energy
      apply le_add_of_le_of_nonneg
      · exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ line_nonneg _)
      exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ line_nonneg _
    · simp only [M, Fintype.sum_prod_type]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
  have h₂ : ∑ x, ∑ z, b x z ≤ B := by
    refine sum_bound (fun x z y ↦ f (x, y, z)) ?_ ?_
    · unfold Q energy
      apply le_add_of_le_of_nonneg
      · exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ line_nonneg _)
      exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ line_nonneg _
    · simp only [M, Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ ↦ sum_comm
  have h₃ : ∑ x, ∑ y, c x y ≤ B := by
    refine sum_bound (fun x y z ↦ f (x, y, z)) ?_ ?_
    · unfold Q energy
      exact le_add_of_nonneg_left (add_nonneg
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ line_nonneg _)
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ line_nonneg _))
    · simp only [M, Fintype.sum_prod_type]
  have hM : 0 ≤ M := sum_nonneg fun _ _ ↦ by positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine eliminate (energy_nonneg _) hM ?_
  have h' : M ≤ √B * √(B * B) := by
    refine h.trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt h₃)
      (Real.sqrt_le_sqrt (mul_le_mul h₂ h₁
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ha _ _) hB))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (pow_le_pow_left₀ hM h' 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt (mul_self_nonneg _)]
  change B * (B * B) = B ^ 3
  ring

end ManyBody.IntegerGaussian.Box
