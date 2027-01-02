/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ColumnInfrared

/-!
# Simultaneous measurement of commuting observables with small disturbance

Let `A_i`, `i ∈ I`, be finitely many real functions on a set `Ω` with `|A_i| ≤ 2`, and let
`r ≥ 1`. We construct a finite set of outcomes `z`, real amplitudes `w_z(x)` with
`∑_z w_z(x)² = 1`, and estimates `q_i(z)` of the values `A_i(x)`, such that

`∑_z w_z(x)² ∑_i (q_i(z) A_i(x) - q_i(z)²/2) ≥ (1/2) ∑_i A_i(x)² - 8 |I| / r`,

`∑_z (w_z(x) - w_z(y))² ≤ (r/32) ∑_i (A_i(x) - A_i(y))²`.

The first inequality says that the estimates have small error, the second that the measurement
disturbs a wave function little.

For one number `a ∈ [-2, 2]` draw a sign with the probabilities `1/2 ± a/8`; four times the sign
has mean `a`. The average of `r` independent repetitions has mean `a` and variance at most `16/r`.
The square roots of the probabilities change by at most `r (a - a')²/32` in squared distance. For
several observables take independent measurements.

## Main results

* `LGT.Winding.exists_probe`: the amplitudes and estimates.
-/

open Finset

noncomputable section

namespace LGT.Winding

variable {I U : Type*} [Fintype I] [DecidableEq I] [Fintype U]

private theorem overlap_prod (p q : I → U → ℝ)
    (hp : ∀ i u, 0 ≤ p i u) (hq : ∀ i u, 0 ≤ q i u)
    (hp' : ∀ i, ∑ u, p i u ^ 2 = 1) (hq' : ∀ i, ∑ u, q i u ^ 2 = 1) :
    (∑ z : I → U, ((∏ i, p i (z i)) - ∏ i, q i (z i)) ^ 2) ≤
      ∑ i, ∑ u, (p i u - q i u) ^ 2 := by
  classical
  let c (i) := ∑ u, p i u * q i u
  have hc (i) : 0 ≤ c i := sum_nonneg fun u _ ↦ mul_nonneg (hp i u) (hq i u)
  have he (i) : ∑ u, (p i u - q i u) ^ 2 = 2 * (1 - c i) := by
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, hp', hq',
      mul_assoc (2 : ℝ), ← mul_sum, c]
    ring
  have hc' (i) : c i ≤ 1 := by
    have h := sum_nonneg (s := univ) (fun u _ ↦ sq_nonneg (p i u - q i u))
    rw [he] at h
    linarith
  have hb (s : Finset I) : 1 - ∏ i ∈ s, c i ≤ ∑ i ∈ s, (1 - c i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi]
      have hb : ∏ j ∈ s, c j ≤ 1 := by
        simpa using prod_le_prod₀ (s := s) (f := c) (g := fun _ ↦ (1 : ℝ))
          (fun j _ ↦ hc j) (fun j _ ↦ hc' j)
      linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (hc' i))]
  simp_rw [he]
  conv_lhs =>
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, mul_assoc (2 : ℝ), ← mul_sum,
      ← prod_pow, ← prod_mul_distrib]
  have h₁ := sum_prod_eq (p := fun i u ↦ p i u ^ 2) (k := fun _ ↦ 1) hp'
  have h₂ := sum_prod_eq (p := fun i u ↦ q i u ^ 2) (k := fun _ ↦ 1) hq'
  have h₃ := sum_prod_eq (p := fun i u ↦ p i u * q i u) (k := c) (fun _ ↦ rfl)
  rw [h₁, h₂, h₃]
  simp only [prod_const_one, ← mul_sum]
  linarith only [hb univ]

private def prob (x : ℝ) (u : Bool) : ℝ := if u then 1 / 2 + x / 8 else 1 / 2 - x / 8

private def result (u : Bool) : ℝ := if u then 4 else -4

private theorem prob_lower {x : ℝ} (hx : |x| ≤ 2) (u) : 1 / 4 ≤ prob x u := by
  rcases abs_le.mp hx with ⟨hl, hr⟩
  unfold prob
  split <;> linarith

private theorem prob_sum (x : ℝ) : ∑ u, prob x u = 1 := by simp [prob]; ring

private theorem prob_sq (x : ℝ) : ∑ u, prob x u * result u ^ 2 =
    (x ^ 2 + (16 - x ^ 2)) * 1 := by simp [prob, result]; ring

private theorem prob_mean (x : ℝ) : ∑ u, prob x u * result u = x * 1 := by
  simp [prob, result]
  ring

private theorem prob_root_sum {x : ℝ} (hx : |x| ≤ 2) : ∑ u, √(prob x u) ^ 2 = 1 := by
  rw [← prob_sum x]
  exact sum_congr rfl fun u _ ↦ Real.sq_sqrt (le_trans (by norm_num) (prob_lower hx u))

private theorem prob_diff {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    ∑ u, (√(prob x u) - √(prob y u)) ^ 2 ≤ (x - y) ^ 2 / 32 := by
  have h (u) : (√(prob x u) - √(prob y u)) ^ 2 ≤ (x - y) ^ 2 / 64 := by
    have hp := prob_lower hx u
    have hq := prob_lower hy u
    have hp' : 1 / 2 ≤ √(prob x u) := Real.le_sqrt_of_sq_le (by linarith)
    have hq' : 1 / 2 ≤ √(prob y u) := Real.le_sqrt_of_sq_le (by linarith)
    calc
      _ ≤ (√(prob x u) - √(prob y u)) ^ 2 * (√(prob x u) + √(prob y u)) ^ 2 := by
        exact le_mul_of_one_le_right (sq_nonneg _)
          (one_le_pow₀ (by linarith))
      _ = _ := by
        rw [← mul_pow, mul_comm (_ - _), ← sq_sub_sq, Real.sq_sqrt (by linarith : 0 ≤ prob x u),
          Real.sq_sqrt (by linarith : 0 ≤ prob y u)]
        cases u <;> simp [prob] <;> ring
  exact (sum_le_sum (s := univ) fun u _ ↦ h u).trans_eq (by simp; ring)

private def meter (r : ℕ) (x : ℝ) (z : Fin r → Bool) : ℝ :=
  ∏ i, √(prob x (z i))

private def estimate (r : ℕ) (z : Fin r → Bool) : ℝ :=
  ∑ i, (r : ℝ)⁻¹ * result (z i)

private theorem meter_sq (r : ℕ) {x : ℝ} (hx : |x| ≤ 2) (z) :
    meter r x z ^ 2 = ∏ i, prob x (z i) := by
  rw [meter, ← prod_pow]
  exact prod_congr rfl fun i _ ↦ Real.sq_sqrt (le_trans (by norm_num) (prob_lower hx _))

private theorem meter_norm (r : ℕ) {x : ℝ} (hx : |x| ≤ 2) :
    ∑ z, meter r x z ^ 2 = 1 := by
  simp_rw [meter_sq r hx]
  simpa using sum_prod_eq (p := fun _ : Fin r ↦ prob x) (k := fun _ ↦ 1)
    (fun _ ↦ prob_sum x)

private theorem meter_mean {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : |x| ≤ 2) :
    ∑ z, meter r x z ^ 2 * estimate r z = x := by
  simp_rw [meter_sq r hx, estimate]
  rw [sum_prod_mul_linear (p := fun _ : Fin r ↦ prob x) (k := fun _ ↦ 1)
    (m := fun _ ↦ x) (fun _ ↦ prob_sum x) (fun _ ↦ prob_mean x)]
  simp
  field_simp

private theorem meter_second {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : |x| ≤ 2) :
    ∑ z, meter r x z ^ 2 * estimate r z ^ 2 = x ^ 2 + (16 - x ^ 2) / r := by
  simp_rw [meter_sq r hx, estimate]
  rw [sum_prod_mul_sq (p := fun _ : Fin r ↦ prob x) (k := fun _ ↦ 1)
    (m := fun _ ↦ x) (v := fun _ ↦ 16 - x ^ 2)
    (fun _ ↦ prob_sum x) (fun _ ↦ prob_mean x) (fun _ ↦ prob_sq x)]
  simp
  field_simp

private theorem meter_diff (r : ℕ) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    ∑ z, (meter r x z - meter r y z) ^ 2 ≤ (r : ℝ) * (x - y) ^ 2 / 32 := by
  refine (overlap_prod (fun _ : Fin r ↦ fun u ↦ √(prob x u)) (fun _ ↦ fun u ↦ √(prob y u))
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ prob_root_sum hx) (fun _ ↦ prob_root_sum hy)).trans ?_
  exact (sum_le_sum (s := univ) (fun _ _ ↦ prob_diff hx hy)).trans_eq (by simp; ring)

/-- Let `|A_i| ≤ 2` for `i ∈ I` and `r ≥ 1`. There are amplitudes `w_z(x)`, for finitely many
outcomes `z`, with `∑_z w_z(x)² = 1`, and estimates `q_i(z)`, such that the mean of
`∑_i (q_i A_i - q_i²/2)` over the outcomes is at least `(1/2) ∑_i A_i² - 8 |I| / r`, and
`∑_z (w_z(x) - w_z(y))² ≤ (r/32) ∑_i (A_i(x) - A_i(y))²`. -/
theorem exists_probe {Ω : Type*} (A : I → Ω → ℝ) (hA : ∀ i x, |A i x| ≤ 2)
    {r : ℕ} (hr : 0 < r) :
    ∃ (w : (I → Fin r → Bool) → Ω → ℝ) (q : (I → Fin r → Bool) → I → ℝ),
      (∀ x, ∑ z, w z x ^ 2 = 1) ∧
      (∀ x, (∑ i, A i x ^ 2) / 2 - Fintype.card I * (8 / (r : ℝ)) ≤
        ∑ z, w z x ^ 2 * ∑ i, (q z i * A i x - q z i ^ 2 / 2)) ∧
      (∀ x y, ∑ z, (w z x - w z y) ^ 2 ≤
        (r : ℝ) / 32 * ∑ i, (A i x - A i y) ^ 2) := by
  let w (z : I → Fin r → Bool) (x) := ∏ i, meter r (A i x) (z i)
  let q (z : I → Fin r → Bool) (i) := estimate r (z i)
  have he (z x) : w z x ^ 2 = ∏ i, meter r (A i x) (z i) ^ 2 := (prod_pow _ _ _).symm
  have hn (x) := fun i ↦ meter_norm r (hA i x)
  refine ⟨w, q, ?_, ?_, ?_⟩
  · intro x
    simp_rw [he]
    simpa using sum_prod_eq (p := fun i z ↦ meter r (A i x) z ^ 2) (k := fun _ ↦ 1) (hn x)
  · intro x
    have hm (i) : ∑ z, w z x ^ 2 * q z i = A i x := by
      simp_rw [he]
      simpa [q] using sum_prod_mul_one (p := fun i z ↦ meter r (A i x) z ^ 2)
        (k := fun _ ↦ 1) (m := fun i ↦ A i x) (ζ := fun _ ↦ estimate r) (hn x)
        (fun j ↦ by rw [meter_mean hr (hA j x), mul_one]) i
    have hv (i) : ∑ z, w z x ^ 2 * q z i ^ 2 =
        A i x ^ 2 + (16 - A i x ^ 2) / r := by
      simp_rw [he]
      simpa [q] using sum_prod_mul_one (p := fun i z ↦ meter r (A i x) z ^ 2)
        (k := fun _ ↦ 1) (m := fun i ↦ A i x ^ 2 + (16 - A i x ^ 2) / r)
        (ζ := fun _ z ↦ estimate r z ^ 2) (hn x)
        (fun j ↦ by rw [meter_second hr (hA j x), mul_one]) i
    have hb (i) : A i x ^ 2 / 2 - 8 / (r : ℝ) ≤
        ∑ z, w z x ^ 2 * (q z i * A i x - q z i ^ 2 / 2) := by
      simp only [mul_sub, ← mul_assoc, ← mul_div_assoc, sum_sub_distrib,
        ← sum_mul, ← sum_div, hm, hv]
      field_simp
      nlinarith
    simp_rw [mul_sum]
    rw [sum_comm]
    simpa only [sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul,
      ← mul_div_assoc] using
      sum_le_sum (s := univ) (fun i _ ↦ hb i)
  intro x y
  have hn' (x : Ω) (i : I) (z) : 0 ≤ meter r (A i x) z :=
    prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  refine (overlap_prod _ _ (hn' x) (hn' y) (hn x) (hn y)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ (meter_diff r (hA i x) (hA i y)).trans_eq (by ring)

end LGT.Winding
