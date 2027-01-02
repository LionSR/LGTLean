/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Dirichlet

/-!
# Fourth and fifth powers of the Green function of a three-dimensional box

Let `precision a l m n` be `a > 0` times the Dirichlet Laplacian of the box with side lengths
`l, m, n`, that is, the matrix of `a · energy`, where `energy f g` is the sum of products of
differences over nearest-neighbour bonds with zero values outside. The Green function `green a i`
is the row `i` of its inverse; it solves `a · energy f (green a i) = f i` for every `f`. We prove,
uniformly in the side lengths,

`∑_j (green a i j)⁴ ≤ (128/a)⁴`, `|green a i j| ≤ 128/a`, `∑_j |green a i j|⁵ ≤ (128/a)⁵`.

Let `u` be the real cube root of `green a i`. The elementary inequality
`(x² - y²)² ≤ 2 (x - y)(x³ - y³)` bounds the energy of `u²` by twice the energy of the pair
`(u, u³)`, which the Green equation evaluates as `u(i)/a`. The Sobolev inequality
`∑ f⁶ ≤ 8⁶ (energy f f)³` applied to `f = u²` bounds the sum of `u¹² = (green a i)⁴`. No pointwise
decay of the Green function is used.

## Main definitions

* `ManyBody.IntegerGaussian.Box.green`: the Green function.

## Main results

* `ManyBody.IntegerGaussian.Box.green_fourth_le`, `ManyBody.IntegerGaussian.Box.abs_green_le`,
  `ManyBody.IntegerGaussian.Box.green_fifth_le`: the three bounds.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}

theorem square_cube (x y : ℝ) :
    (x ^ 2 - y ^ 2) * (x ^ 2 - y ^ 2) ≤ 2 * ((x - y) * (x ^ 3 - y ^ 3)) := by
  nlinarith only [mul_nonneg (sq_nonneg (x - y)) (add_nonneg (sq_nonneg x) (sq_nonneg y))]

theorem line_square_cube (u : Fin n → ℝ) :
    line (fun i ↦ u i ^ 2) (fun i ↦ u i ^ 2) ≤ 2 * line u (fun i ↦ u i ^ 3) := by
  simp only [line, pad_pow u (by decide : 2 ≠ (0 : ℕ)), pad_pow u (by decide : 3 ≠ (0 : ℕ)),
    mul_sum]
  exact sum_le_sum fun _ _ ↦ square_cube _ _

/-- For every real function `u` on the box, the Dirichlet energy of `u²` is at most twice the
bilinear Dirichlet form of `u` and `u³`. -/
theorem energy_square_cube (u : Sites l m n → ℝ) :
    energy (fun i ↦ u i ^ 2) (fun i ↦ u i ^ 2) ≤ 2 * energy u (fun i ↦ u i ^ 3) := by
  simp only [energy, mul_sum, mul_add]
  exact add_le_add (add_le_add
    (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ line_square_cube _)
    (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ line_square_cube _))
    (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ line_square_cube _)

private theorem exists_cube (x : ℝ) : ∃ t : ℝ, t ^ 3 = x := by
  have hp := abs_nonneg x
  have h : |x| ≤ (|x|+1) ^ 3 := by nlinarith [pow_nonneg hp 3]
  have ha : -(|x|+1) ≤ |x|+1 := by linarith
  have hb : x ∈ Set.Icc ((-(|x|+1)) ^ 3) ((|x|+1) ^ 3) :=
    ⟨by linarith [neg_abs_le x], (le_abs_self x).trans h⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc ha
    (show ContinuousOn (fun s : ℝ ↦ s ^ 3) _ from (continuous_id.pow 3).continuousOn) hb
  exact ⟨t, ht⟩

/-- The row of the site `i` in the inverse of the matrix `precision a l m n`. -/
def green (a : ℝ) (i : Sites l m n) : Sites l m n → ℝ :=
  fun j ↦ (precision a l m n)⁻¹ i j

/-- The Green equation in weak form: `a · energy f (green a i) = f i` for every function `f` on
the box. -/
theorem green_test {a : ℝ} (ha : 0 < a) (i : Sites l m n) (f : Sites l m n → ℝ) :
    a * energy f (green a i) = f i := by
  have hA := precision_pos ha l m n
  have h : green a i = (precision a l m n)⁻¹ *ᵥ Pi.single i 1 := by
    ext j
    rw [mulVec, dotProduct_single, mul_one]
    exact hA.inv.isHermitian.isSymm.apply _ _
  rw [← precision_apply, h, mulVec_mulVec, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec, dotProduct_single, mul_one]

/-- The sum of the fourth powers of a row is bounded by its diagonal entry:
`∑_j (green a i j)⁴ ≤ 8⁶ (2/a)³ green a i i`. -/
theorem green_fourth {a : ℝ} (ha : 0 < a) (i : Sites l m n) :
    ∑ j, green a i j ^ 4 ≤ 8 ^ 6 * (2 / a) ^ 3 * green a i i := by
  choose u hu using fun j ↦ exists_cube (green a i j)
  have he := energy_square_cube u
  rw [show (fun j ↦ u j ^ 3) = green a i from funext hu] at he
  have ht := green_test ha i u
  have he' : energy (fun j ↦ u j ^ 2) (fun j ↦ u j ^ 2) ≤ 2 / a * u i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left he ha.le]
  calc
    _ = ∑ j, (u j ^ 2) ^ 6 := sum_congr rfl fun j _ ↦ by rw [← hu j]; ring
    _ ≤ _ := sobolev _
    _ ≤ 8 ^ 6 * (2 / a * u i) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (energy_nonneg _) he' _) (by norm_num)
    _ = _ := by rw [mul_pow, hu]; ring

/-- `∑_j (green a i j)⁴ ≤ (128/a)⁴`, uniformly in the box and in the site `i`. -/
theorem green_fourth_le {a : ℝ} (ha : 0 < a) (i : Sites l m n) :
    ∑ j, green a i j ^ 4 ≤ (128 / a) ^ 4 := by
  let C := (128 : ℝ) / a
  have hc : 0 < C := by unfold C; positivity
  have h := green_fourth ha i
  rw [show (8 : ℝ) ^ 6 * (2 / a) ^ 3 = C ^ 3 by unfold C; ring] at h
  have hi : green a i i ^ 4 ≤ ∑ j, green a i j ^ 4 :=
    single_le_sum (f := fun j ↦ green a i j ^ 4) (fun _ _ ↦ by positivity) (mem_univ i)
  have he : green a i i ≤ C := by
    by_contra! h'
    have hpos := hc.trans h'
    have hh := (pow_lt_pow_iff_left₀ hc.le hpos.le (by decide : (3 : ℕ) ≠ 0)).mpr h'
    nlinarith only [hi.trans h, mul_lt_mul_of_pos_right hh hpos]
  refine h.trans ((mul_le_mul_of_nonneg_left he (pow_nonneg hc.le _)).trans_eq ?_)
  change C ^ 3 * C = C ^ 4
  ring

/-- `|green a i j| ≤ 128/a`, uniformly in the box and in the sites. -/
theorem abs_green_le {a : ℝ} (ha : 0 < a) (i j : Sites l m n) :
    |green a i j| ≤ 128 / a := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [Even.pow_abs (show Even 4 from ⟨2, rfl⟩)]
  exact (single_le_sum (f := fun j ↦ green a i j ^ 4) (fun _ _ ↦ by positivity)
    (mem_univ j)).trans (green_fourth_le ha i)

/-- `∑_j |green a i j|⁵ ≤ (128/a)⁵`, uniformly in the box and in the site `i`. -/
theorem green_fifth_le {a : ℝ} (ha : 0 < a) (i : Sites l m n) :
    ∑ j, |green a i j| ^ 5 ≤ (128 / a) ^ 5 := by
  conv_rhs => rw [pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (green_fourth_le ha i) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  rw [pow_succ, Even.pow_abs (show Even 4 from ⟨2, rfl⟩)]
  exact mul_le_mul_of_nonneg_left (abs_green_le ha i j) (by positivity)

end ManyBody.IntegerGaussian.Box
