/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An elementary estimate for the inverse frequency on a square

Consider the sum of `1/(2 √(sin² x + sin² y))` on an equally spaced grid in
the first quadrant, omitting the origin. On `0 ≤ y ≤ x ≤ π/2`, concavity
gives `sin y ≥ (y/x) sin x`. We estimate the two factors separately by
quartics, keeping the endpoints of the inner sum at half weight.

These estimates give a finite-volume bound for Section 1 of
`docs/conjectures/z2_phase_diagram.md`. They can move to QICLean with
the infrared bound when its frequency estimates are gathered there.
-/

open Finset Real

noncomputable section

namespace LGT.Infrared

private theorem from_derivative {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h0 : f 0 = 0)
    (hd : ∀ t, 0 ≤ t → 0 ≤ deriv f t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hf.continuous.continuousOn
    hf.differentiableOn (fun t ht ↦ hd t (interior_subset ht))
  exact h0.ge.trans (hm (Set.mem_Ici.mpr le_rfl) hx hx)

private theorem sin_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have h4 : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u := by
    intro u hu
    refine from_derivative (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
      (by fun_prop) (by norm_num) (fun t ht ↦ ?_) hu
    simp (disch := fun_prop)
    linarith [sin_ge_sub_cube ht]
  have h5 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - sin u := by
    intro u hu
    refine from_derivative (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
      (by fun_prop) (by norm_num) (fun t ht ↦ ?_) hu
    simp (disch := fun_prop)
    linarith [h4 t ht]
  have h6 : ∀ u : ℝ, 0 ≤ u → 0 ≤ cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) := by
    intro u hu
    refine from_derivative (f := fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (by fun_prop) (by norm_num) (fun t ht ↦ ?_) hu
    simp (disch := fun_prop)
    linarith [h5 t ht]
  apply sub_nonneg.mp
  refine from_derivative (f := fun t ↦ sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by fun_prop) (by norm_num) (fun t ht ↦ ?_) hx
  simp (disch := fun_prop)
  linarith [h6 t ht]

private def radial (r : ℝ) : ℝ := (637 + 262 * r ^ 2 + 102 * r ^ 4) / 1000

private theorem radial_pos (r : ℝ) : 0 < radial r := by
  unfold radial
  positivity

private theorem radial_le {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) :
    r ≤ sin (π / 2 * r) * radial r := by
  let x := 157 / 100 * r
  have hx : 0 ≤ x := by unfold x; positivity
  have hsin : sin x ≤ sin (π / 2 * r) := by
    apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith [pi_pos]
    · exact mul_le_of_le_one_right pi_div_two_pos.le h1
    · exact mul_le_mul_of_nonneg_right (by linarith [pi_gt_three, pi_gt_d2]) hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((sin_lower hx).trans hsin) (radial_pos r).le)
  have h2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  unfold x radial
  linarith only [hr, pow_nonneg hr 3, pow_nonneg hr 5, mul_nonneg (pow_nonneg hr 5) h2,
    mul_nonneg (pow_nonneg hr 5) (sq_nonneg (1 - r ^ 2)), mul_nonneg (pow_nonneg hr 9) h2]

private def angular (u : ℝ) : ℝ := 1 - 45 / 100 * u ^ 2 + 17 / 100 * u ^ 4

private theorem angular_bounds {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ angular u ∧ 1 ≤ (1 + u ^ 2) * angular u ^ 2 := by
  have hu' : u ^ 2 ≤ 1 := by nlinarith
  unfold angular
  constructor
  · linarith [pow_nonneg hu 4]
  · have h : 0 ≤ (3571 / 15625 - 2737 / 50000 * (u ^ 2 - 3 / 5)) := by linarith
    have hc : 0 ≤ 1039 / 390625 + 263 / 312500 * (u ^ 2 - 3 / 5) := by nlinarith
    linarith only [mul_nonneg (sq_nonneg u) hc,
      mul_nonneg (mul_nonneg (sq_nonneg u) h) (sq_nonneg (u ^ 2 - 3 / 5)),
      mul_nonneg (sq_nonneg u) (show 0 ≤ (u ^ 2 - 3 / 5) ^ 4 by positivity)]

private theorem squares (n : ℕ) :
    ∑ j ∈ range n, (j : ℝ) ^ 2 = n * (n - 1 : ℝ) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem fourths (n : ℕ) :
    ∑ j ∈ range n, (j : ℝ) ^ 4 =
      n * (n - 1 : ℝ) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The two signs of a coordinate of positive magnitude. At the outer edge
of an even torus we allow this to overcount. -/
def signs (n : ℕ) : ℝ := if n = 0 then 1 else 2

theorem signs_pos (n : ℕ) : 0 < signs n := by unfold signs; split <;> norm_num

private theorem angular_sum {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ range m, signs j * angular (j / (m : ℝ))) + angular 1 ≤ 221 / 125 * m := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : ∀ j : ℕ, signs j * angular (j / (m : ℝ)) =
      2 * angular (j / (m : ℝ)) - if j = 0 then 1 else 0 := by
    intro j
    by_cases h : j = 0
    · simp [signs, h, angular]; ring
    · simp [signs, h]
  simp_rw [he, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr hm),
    ← mul_sum, angular, div_pow]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div,
    squares, fourths, sum_const, card_range, nsmul_eq_mul]
  field_simp
  nlinarith [sq_nonneg (m : ℝ)]

private theorem radial_sum {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range n, radial (((i + 1 : ℕ) : ℝ) / n) ≤ 745 / 1000 * n + 1 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : ∑ i ∈ range n, radial (((i + 1 : ℕ) : ℝ) / n) =
      (∑ i ∈ range n, radial (i / (n : ℝ))) + radial 1 - radial 0 := by
    have hu := sum_range_succ' (fun i ↦ radial (i / (n : ℝ))) n
    rw [sum_range_succ, div_self hn0.ne', Nat.cast_zero, zero_div] at hu
    exact (eq_sub_iff_add_eq.mpr hu.symm)
  rw [he]
  simp_rw [radial, div_pow]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div,
    squares, fourths, sum_const, card_range, nsmul_eq_mul]
  field_simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr h1), hn0,
    pow_nonneg hn0.le 2, pow_nonneg hn0.le 3, pow_nonneg hn0.le 4,
    pow_nonneg hn0.le 5]

/-- At the origin the value is zero by convention. -/
def inverseFrequency (N i j : ℕ) : ℝ :=
  (√(4 * (sin (π / 2 * (i / (N : ℝ))) ^ 2 + sin (π / 2 * (j / (N : ℝ))) ^ 2)))⁻¹

theorem inverseFrequency_nonneg (N i j : ℕ) : 0 ≤ inverseFrequency N i j := by
  unfold inverseFrequency
  positivity

private theorem inverseFrequency_le {N m j : ℕ} (hm : 0 < m) (hmN : m ≤ N) (hj : j ≤ m) :
    inverseFrequency N m j ≤
      (N : ℝ) * radial (m / (N : ℝ)) / (2 * m) * angular (j / (m : ℝ)) := by
  let r := m / (N : ℝ)
  let u := j / (m : ℝ)
  let x := π / 2 * r
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hm.trans_le hmN
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := (div_le_one hN0).mpr (by exact_mod_cast hmN)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast hj)
  have hx : 0 < x := mul_pos pi_div_two_pos hr
  have hx' : x ≤ π / 2 := mul_le_of_le_one_right pi_div_two_pos.le hr1
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hsu : u * sin x ≤ sin (π / 2 * (j / (N : ℝ))) := by
    rw [show π / 2 * (j / (N : ℝ)) = u * x by unfold u x r; field_simp]
    simpa using strictConcaveOn_sin_Icc.concaveOn.2
      (show x ∈ Set.Icc (0 : ℝ) π from ⟨hx.le, by linarith⟩)
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) π from ⟨le_rfl, pi_pos.le⟩)
      hu (sub_nonneg.mpr hu1) (by ring)
  obtain ⟨hp, hp'⟩ := angular_bounds hu hu1
  have hq : 2 * sin x ≤ √(4 * (sin x ^ 2 + sin (π / 2 * (j / (N : ℝ))) ^ 2)) * angular u := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    have hl := pow_le_pow_left₀ (mul_nonneg hu hs.le) hsu 2
    linarith only [mul_le_mul_of_nonneg_left hp' (sq_nonneg (sin x)),
      mul_le_mul_of_nonneg_right hl (sq_nonneg (angular u))]
  have hh : (2 * sin x)⁻¹ ≤ (N : ℝ) * radial r / (2 * m) := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hw := (div_le_iff₀ hN0).mp (radial_le hr.le hr1)
    change (m : ℝ) ≤ sin x * radial r * N at hw
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hp)
  unfold inverseFrequency
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rw [mul_assoc, mul_comm (angular _), le_inv_mul_iff₀ (by positivity), mul_one]
  exact hq

private theorem inverseFrequency_shell {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (∑ j ∈ range m, signs j * inverseFrequency N m j) + inverseFrequency N m m ≤
      221 / 250 * N * radial (m / (N : ℝ)) := by
  let c := (N : ℝ) * radial (m / (N : ℝ)) / (2 * m)
  have hc : 0 ≤ c := by unfold c; have := radial_pos (m / (N : ℝ)); positivity
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have h : ∀ j ∈ range m, signs j * inverseFrequency N m j ≤
      c * (signs j * angular (j / (m : ℝ))) := by
    intro j hj
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (inverseFrequency_le hm hmN (mem_range.mp hj).le)
      (signs_pos _).le
  have hd := inverseFrequency_le hm hmN (le_refl m)
  rw [div_self hm0.ne'] at hd
  refine (add_le_add (sum_le_sum h) hd).trans ?_
  rw [← mul_sum, ← mul_add]
  refine (mul_le_mul_of_nonneg_left (angular_sum hm) hc).trans_eq ?_
  unfold c
  field_simp
  ring

private theorem sum_square (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i) (h0 : f 0 0 = 0)
    (n : ℕ) :
    (∑ i ∈ range (n + 1), signs i * ∑ j ∈ range (n + 1), signs j * f i j) =
      ∑ m ∈ range n, 4 * ((∑ j ∈ range (m + 1), signs j * f (m + 1) j) +
        f (m + 1) (m + 1)) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ]
    conv_rhs => rw [sum_range_succ]
    have hs : signs (n + 1) = 2 := by simp [signs]
    simp only [sum_range_succ (n := n + 1), hs, mul_add, sum_add_distrib]
    rw [ih]
    have he : (∑ i ∈ range (n + 1), signs i * (2 * f i (n + 1))) =
        2 * ∑ i ∈ range (n + 1), signs i * f (n + 1) i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [hf i (n + 1)]; ring
    rw [he]
    simp only [mul_add, sum_add_distrib]
    ring

/-- An upper sum for the mean reciprocal frequency. The term linear in
`N` allows the outermost square of a `2N × 2N` torus to be counted in full. -/
theorem sum_inverseFrequency_le {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ range (N + 1), signs i * ∑ j ∈ range (N + 1), signs j * inverseFrequency N i j) ≤
      4 * (3293 / 5000 * (N : ℝ) ^ 2 + N) := by
  have hs : ∀ i j, inverseFrequency N i j = inverseFrequency N j i :=
    fun i j ↦ by rw [inverseFrequency, inverseFrequency, add_comm]
  rw [sum_square _ hs (by simp [inverseFrequency])]
  have h : ∀ i ∈ range N,
      4 * ((∑ j ∈ range (i + 1), signs j * inverseFrequency N (i + 1) j) +
        inverseFrequency N (i + 1) (i + 1)) ≤
      4 * (221 / 250 * N * radial (((i + 1 : ℕ) : ℝ) / N)) :=
    fun i hi ↦ mul_le_mul_of_nonneg_left
      (inverseFrequency_shell (Nat.succ_pos i) (mem_range.mp hi)) (by norm_num)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, ← mul_sum]
  have h' := mul_le_mul_of_nonneg_left (radial_sum hN) (Nat.cast_nonneg (α := ℝ) N)
  linarith only [h', Nat.cast_nonneg (α := ℝ) N, sq_nonneg (N : ℝ)]

end LGT.Infrared
