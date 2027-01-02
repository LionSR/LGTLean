/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Line

/-!
# The Sobolev inequality in a three-dimensional box with zero boundary values

The box is `Sites l m n = Fin l × Fin m × Fin n`. For real functions `f, g` on the box, extended
by zero outside, `energy f g` is the sum of `(f(y) - f(x)) (g(y) - g(x))` over the
nearest-neighbour bonds `{x, y}` with at least one end in the box. We prove

`∑_x f(x)⁶ ≤ 8⁶ (energy f f)³`,

with a constant that does not depend on the side lengths.

On each line parallel to an axis, `f(x)⁴` is bounded by `8` times the square roots of the energy
on that line and of the sum of `f⁶` over that line
(`ManyBody.IntegerGaussian.Box.fourth_le_line`). Multiplying the bounds for the three directions
bounds `f(x)⁶` by the product of the square roots of three functions, each independent of one
coordinate. The discrete Loomis–Whitney inequality `ManyBody.IntegerGaussian.Box.loom` sums this
product. The result is `M² ≤ (8 Q^{1/2} M^{1/2})³` with `M = ∑ f⁶` and `Q` the energy, which is
solved for `M`.

## Main definitions

* `ManyBody.IntegerGaussian.Box.Sites`: the sites of the box.
* `ManyBody.IntegerGaussian.Box.energy`: the bilinear form of the Dirichlet Laplacian.

## Main results

* `ManyBody.IntegerGaussian.Box.loom`: the Loomis–Whitney inequality for finite sums.
* `ManyBody.IntegerGaussian.Box.sobolev`: the Sobolev inequality.
-/

open Finset
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

section

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- **The Loomis–Whitney inequality for finite sums.** For nonnegative functions `a(y, z)`,
`b(x, z)` and `c(x, y)`, the sum of `(a b c)^{1/2}` over all `(x, y, z)` is at most
`(∑ c)^{1/2} ((∑ b) (∑ a))^{1/2}`. -/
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

/-- The sites of the box with side lengths `l`, `m` and `n`. -/
abbrev Sites (l m n : ℕ) := Fin l × Fin m × Fin n

/-- The bilinear form of the Dirichlet Laplacian on the box: the sum of
`(f(y) - f(x)) (g(y) - g(x))` over the nearest-neighbour bonds with at least one end in the box,
where `f` and `g` are extended by zero. -/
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

/-- **The Sobolev inequality with zero boundary values**: `∑_x f(x)⁶ ≤ 8⁶ (energy f f)³` for every
real function `f` on a box, with no dependence on the side lengths. -/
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
