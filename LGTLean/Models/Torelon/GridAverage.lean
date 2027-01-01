/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Torelon.BesselSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A positive sum over half-shifted lattice momenta

Let `q_j = π (2 j + 1) / N`, `0 ≤ j < N`, be the compact momenta of a field that is antiperiodic on
a circle of `N` sites. For `N ≥ 2` and `y > 0`

`∑_j (y sin² q_j - cos q_j) e^{y cos q_j} > 0`  (`gridSum_pos`).

Up to the factor `1/y` this is the sum of the second derivatives of `e^{y cos q}` at the points
`q_j`. It is used for the one-loop splitting in arXiv:2612.00849.

*Proof.* If `3 y ≥ N²`, every summand is positive, since `sin² q_j ≥ sin² (π / N) ≥ 4 / N²`. If
`3 y < N²`, expand `e^{y cos q}` into the Fourier series with the coefficients `I_k(y)`. On the grid
only the multiples `k = m N` contribute, with the sign `(-1)^m`, and the sum is
`(2 N³ / y) ∑_{m ≥ 1} (-1)^{m-1} m² I_{mN}(y)`. The terms `m² I_{mN}(y)` decrease strictly by
`bessel_add_mul_le`.
-/

open Finset Filter Topology
open scoped Nat

namespace LGT.Torelon

/-- The half-shifted momenta `π (2 j + 1) / N`. -/
noncomputable def gridMom (N j : ℕ) : ℝ := Real.pi * (2 * j + 1) / N

/-- The sum of the half-shifted grid in question. -/
noncomputable def gridSum (N : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range N, (y * Real.sin (gridMom N j) ^ 2 - Real.cos (gridMom N j)) *
    Real.exp (y * Real.cos (gridMom N j))

theorem cos_gridMom_le {N j : ℕ} (hj : j < N) :
    Real.cos (gridMom N j) ≤ Real.cos (Real.pi / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hpi := Real.pi_pos
  have h1 : Real.pi / N ≤ gridMom N j := by
    unfold gridMom
    refine div_le_div_of_nonneg_right ?_ hN.le
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h2 : gridMom N j ≤ 2 * Real.pi - Real.pi / N := by
    unfold gridMom
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hN]
    nlinarith
  rcases le_or_gt (gridMom N j) Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h h1
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

theorem four_div_sq_le_sin_sq {N : ℕ} (hN : 2 ≤ N) :
    4 / (N : ℝ) ^ 2 ≤ Real.sin (Real.pi / N) ^ 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : Real.pi / N ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos hN'
  have h2 := Real.mul_le_sin (by positivity) h1
  have h3 : 2 / (N : ℝ) = 2 / Real.pi * (Real.pi / N) := by field_simp
  calc 4 / (N : ℝ) ^ 2 = (2 / N) ^ 2 := by rw [div_pow]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (h3 ▸ h2) 2

/-- Large `y`: every summand is positive. -/
theorem gridSum_pos_of_large {N : ℕ} (hN : 2 ≤ N) {y : ℝ} (hy : (N : ℝ) ^ 2 ≤ 3 * y) :
    0 < gridSum N y := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hy0 : 0 < y := by nlinarith [pow_pos hN0 2]
  refine sum_pos (fun j hj ↦ mul_pos ?_ (Real.exp_pos _)) ⟨0, mem_range.mpr (by omega)⟩
  have hc := cos_gridMom_le (mem_range.mp hj)
  set c := Real.cos (gridMom N j) with hcdef
  rw [Real.sin_sq, ← hcdef, sub_pos]
  rcases le_or_gt c 0 with h0 | h0
  · by_cases h1 : c = 0
    · rw [h1]; simpa using hy0
    · have h2 : c < 0 := lt_of_le_of_ne h0 h1
      have h3 : 0 ≤ 1 - c ^ 2 := by
        have := Real.sin_sq_add_cos_sq (gridMom N j)
        nlinarith [sq_nonneg (Real.sin (gridMom N j))]
      nlinarith [mul_nonneg hy0.le h3]
  · have h1 : 4 / (N : ℝ) ^ 2 ≤ 1 - c ^ 2 := by
      have h2 := four_div_sq_le_sin_sq hN
      rw [Real.sin_sq] at h2
      nlinarith
    have h3 : 4 / 3 ≤ y * (4 / (N : ℝ) ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    have h4 : c ≤ 1 := Real.cos_le_one _
    nlinarith [mul_le_mul_of_nonneg_left h1 hy0.le]

/-! ### The Fourier series -/

/-- The summand of the double series of `e^{α z} e^{α / z}`. -/
noncomputable def expTerm (α : ℝ) (p : ℕ × ℕ) : ℝ := α ^ (p.1 + p.2) / (p.1 ! * p.2 !)

/-- The exponential series and its first two moments. -/
theorem hasSum_exp_moments (u : ℂ) :
    HasSum (fun n : ℕ ↦ u ^ n / n !) (Complex.exp u) ∧
      HasSum (fun n : ℕ ↦ (n : ℂ) * (u ^ n / n !)) (u * Complex.exp u) ∧
      HasSum (fun n : ℕ ↦ (n : ℂ) ^ 2 * (u ^ n / n !)) ((u ^ 2 + u) * Complex.exp u) := by
  have h0 : HasSum (fun n : ℕ ↦ u ^ n / n !) (Complex.exp u) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have h1 : HasSum (fun n : ℕ ↦ (n : ℂ) * (u ^ n / n !)) (u * Complex.exp u) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine (h0.mul_left u).congr_fun fun n ↦ ?_
    rw [Nat.factorial_succ]
    have : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp
    ring
  refine ⟨h0, h1, ?_⟩
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero]
  have h2 := (h1.add h0).mul_left u
  rw [show u * (u * Complex.exp u + Complex.exp u) = (u ^ 2 + u) * Complex.exp u by ring] at h2
  refine h2.congr_fun fun n ↦ ?_
  rw [Nat.factorial_succ]
  have : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  push_cast
  field_simp
  ring

theorem HasSum.mul_complex {f g : ℕ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm (summable_norm_iff.mpr hf.summable)
    (summable_norm_iff.mpr hg.summable))

/-- The second derivative of `e^{y cos q}` in `q` as a double series, with `y = 2 α`. -/
theorem hasSum_second_derivative (α q : ℝ) :
    HasSum (fun p : ℕ × ℕ ↦ ((((p.1 : ℝ) - p.2) ^ 2 * expTerm α p : ℝ) : ℂ) *
        Complex.exp (((((p.1 : ℤ) - p.2 : ℤ) : ℝ) : ℂ) * q * Complex.I))
      (((2 * α * Real.cos q - (2 * α) ^ 2 * Real.sin q ^ 2) *
        Real.exp (2 * α * Real.cos q) : ℝ) : ℂ) := by
  set u : ℂ := α * Complex.exp (q * Complex.I) with hu
  set v : ℂ := α * Complex.exp (-(q * Complex.I)) with hv
  obtain ⟨u0, u1, u2⟩ := hasSum_exp_moments u
  obtain ⟨v0, v1, v2⟩ := hasSum_exp_moments v
  have h := ((HasSum.mul_complex u2 v0).sub ((HasSum.mul_complex u1 v1).mul_left 2)).add
    (HasSum.mul_complex u0 v2)
  have hadd : u + v = 2 * α * Complex.cos q := by
    rw [Complex.cos, hu, hv, neg_mul]; ring
  have hsub : u - v = 2 * α * Complex.sin q * Complex.I := by
    rw [Complex.sin, hu, hv, neg_mul]
    linear_combination (-α * (Complex.exp (-(q * Complex.I)) - Complex.exp (q * Complex.I))) *
      Complex.I_sq
  have hval : (u ^ 2 + u) * Complex.exp u * Complex.exp v -
      2 * (u * Complex.exp u * (v * Complex.exp v)) +
        Complex.exp u * ((v ^ 2 + v) * Complex.exp v) =
      (((2 * α * Real.cos q - (2 * α) ^ 2 * Real.sin q ^ 2) *
        Real.exp (2 * α * Real.cos q) : ℝ) : ℂ) := by
    calc _ = ((u - v) ^ 2 + (u + v)) * Complex.exp (u + v) := by rw [Complex.exp_add]; ring
      _ = _ := by
        rw [hsub, hadd]
        push_cast
        linear_combination (4 * (α : ℂ) ^ 2 * Complex.sin q ^ 2 *
          Complex.exp (2 * α * Complex.cos q)) * Complex.I_sq
  rw [hval] at h
  refine h.congr_fun fun p ↦ ?_
  have hw : u ^ p.1 * v ^ p.2 = (α : ℂ) ^ (p.1 + p.2) *
      Complex.exp (((((p.1 : ℤ) - p.2 : ℤ) : ℝ) : ℂ) * q * Complex.I) := by
    rw [hu, hv, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, pow_add,
      mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h1 : ((p.1 !: ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((p.2 !: ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [expTerm]
  push_cast at hw ⊢
  rw [mul_assoc, div_mul_eq_mul_div, ← hw]
  field_simp
  ring

/-- The sum over the grid of the plane wave with the integer frequency `k`. -/
theorem sum_exp_gridMom {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ j ∈ range N, Complex.exp (((k : ℝ) : ℂ) * gridMom N j * Complex.I) =
      if (N : ℤ) ∣ k then N * (-1 : ℂ) ^ (k / N).natAbs else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hterm (j : ℕ) : Complex.exp (((k : ℝ) : ℂ) * gridMom N j * Complex.I) =
      Complex.exp (Real.pi * k / N * Complex.I) *
        Complex.exp (2 * Real.pi * k / N * Complex.I) ^ j := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [gridMom]
    push_cast
    field_simp
    ring
  simp only [hterm, ← mul_sum]
  split_ifs with hk
  · obtain ⟨c, rfl⟩ := hk
    have h1 : Complex.exp (2 * Real.pi * ((N * c : ℤ) : ℂ) / N * Complex.I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨c, by push_cast; field_simp⟩
    have h2 : Complex.exp (Real.pi * ((N * c : ℤ) : ℂ) / N * Complex.I) = (-1) ^ c.natAbs := by
      have h3 : (Real.pi * ((N * c : ℤ) : ℂ) / N * Complex.I) = c * (Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [h3, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rcases Int.natAbs_eq c with hc | hc
      · conv_lhs => rw [hc]
        rw [zpow_natCast]
      · conv_lhs => rw [hc]
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        norm_num
    rw [h1, h2, Int.mul_ediv_cancel_left _ (by exact_mod_cast hN.ne')]
    simp [mul_comm]
  · have h1 : Complex.exp (2 * Real.pi * k / N * Complex.I) ≠ 1 := by
      rw [Ne, Complex.exp_eq_one_iff]
      rintro ⟨n, hn⟩
      refine hk ⟨n, ?_⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : (k : ℂ) = N * n := by
        have h3 : (2 * Real.pi * Complex.I) * (k : ℂ) = (2 * Real.pi * Complex.I) * (N * n) := by
          field_simp at hn ⊢
          linear_combination hn
        exact mul_left_cancel₀ (by simp [hpi]) h3
      exact_mod_cast h2
    have h2 : Complex.exp (2 * Real.pi * k / N * Complex.I) ^ N = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨k, by field_simp⟩
    rw [geom_sum_eq h1, h2, sub_self, zero_div, mul_zero]

/-- Pairs of natural numbers in terms of their difference and their minimum. -/
def diffMinEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun x := (x.2 + x.1.toNat, x.2 + (-x.1).toNat)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv := by rintro ⟨k, r⟩; ext <;> simp <;> omega
  right_inv := by rintro ⟨a, b⟩; ext <;> simp only [] <;> omega

theorem expTerm_diffMinEquiv (α : ℝ) (k : ℤ) (r : ℕ) :
    expTerm α (diffMinEquiv (k, r)) = besselTerm k.natAbs α r := by
  simp only [expTerm, besselTerm, diffMinEquiv, Equiv.coe_fn_mk]
  rcases le_total 0 k with h | h
  · rw [show (-k).toNat = 0 by omega, show k.toNat = k.natAbs by omega, add_zero,
      show r + k.natAbs + r = 2 * r + k.natAbs by ring, mul_comm (r ! : ℝ)]
  · rw [show k.toNat = 0 by omega, show (-k).toNat = k.natAbs by omega, add_zero,
      show r + (r + k.natAbs) = 2 * r + k.natAbs by ring]

/-- **The sum over the grid as an alternating series.** -/
theorem hasSum_gridSum {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α) :
    HasSum (fun m : ℕ ↦ (-1) ^ m * (((m : ℝ) + 1) ^ 2 * bessel ((m + 1) * N) α))
      (α * gridSum N (2 * α) / N ^ 3) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let w : ℤ → ℝ := fun k ↦ if (N : ℤ) ∣ k then N * (-1) ^ (k / N).natAbs else 0
  -- the sum over the grid of the Fourier series
  have h1 : HasSum (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) - p.2) ^ 2 * expTerm α p * w ((p.1 : ℤ) - p.2))
      (-(2 * α * gridSum N (2 * α))) := by
    have h := hasSum_sum fun j (_ : j ∈ range N) ↦ hasSum_second_derivative α (gridMom N j)
    rw [← Complex.hasSum_ofReal]
    convert h using 1
    · funext p
      rw [← mul_sum, sum_exp_gridMom hN]
      simp only [w]
      split_ifs <;> push_cast <;> ring
    · rw [← Complex.ofReal_sum, gridSum, mul_sum, ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun j _ ↦ by ring
  -- sum over the minimum
  have h2 : HasSum (fun k : ℤ ↦ (k : ℝ) ^ 2 * bessel k.natAbs α * w k)
      (-(2 * α * gridSum N (2 * α))) := by
    rw [← diffMinEquiv.hasSum_iff] at h1
    refine h1.prod_fiberwise fun k ↦ ?_
    have h := ((summable_besselTerm hα.le k.natAbs).hasSum.mul_left ((k : ℝ) ^ 2)).mul_right (w k)
    refine h.congr_fun fun r ↦ ?_
    have hk : (((diffMinEquiv (k, r)).1 : ℤ) - (diffMinEquiv (k, r)).2) = k :=
      congrArg Prod.fst (diffMinEquiv.symm_apply_apply (k, r))
    have hk' : (((diffMinEquiv (k, r)).1 : ℝ) - (diffMinEquiv (k, r)).2) = k := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hk
    simp only [Function.comp_apply]
    rw [hk, hk', expTerm_diffMinEquiv]
  -- only the multiples of `N` contribute
  let f : ℤ → ℝ := fun c ↦ N ^ 3 * ((c : ℝ) ^ 2 * bessel (c.natAbs * N) α * (-1) ^ c.natAbs)
  have h3 : HasSum f (-(2 * α * gridSum N (2 * α))) := by
    have hinj : Function.Injective fun c : ℤ ↦ (N : ℤ) * c :=
      fun a b h ↦ mul_left_cancel₀ (by exact_mod_cast hN.ne') h
    rw [← hinj.hasSum_iff] at h2
    · refine h2.congr_fun fun c ↦ ?_
      simp only [Function.comp_apply, w, dvd_mul_right, ite_true, f]
      rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hN.ne'), Int.natAbs_mul, Int.natAbs_natCast,
        mul_comm N]
      push_cast
      ring
    · intro k hk
      have : ¬ (N : ℤ) ∣ k := fun ⟨c, hc⟩ ↦ hk ⟨c, hc.symm⟩
      simp [w, this]
  -- fold the integers
  have h4 := h3.nat_add_neg
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, add_zero, ← hasSum_nat_add_iff' 1] at h4
  simp only [range_one, sum_singleton, Nat.cast_zero, neg_zero, hf0, add_zero, sub_zero] at h4
  have h5 := h4.mul_left (-(1 / (2 * (N : ℝ) ^ 3)))
  convert h5 using 1
  · funext m
    simp only [f, Int.natAbs_neg, Int.natAbs_natCast]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  · field_simp

/-- Small `y`: the terms of the alternating series decrease strictly. -/
theorem gridSum_pos_of_small {N : ℕ} (hN : 2 ≤ N) {y : ℝ} (hy0 : 0 < y)
    (hy : 3 * y < (N : ℝ) ^ 2) : 0 < gridSum N y := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨α, rfl⟩ : ∃ α, y = 2 * α := ⟨y / 2, by ring⟩
  have hα : 0 < α := by linarith
  set G : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ 2 * bessel ((m + 1) * N) α with hG
  have hratio (m : ℕ) : G (m + 1) < G m := by
    have h1 := bessel_add_mul_le hα ((m + 1) * N) N
    have h2 := bessel_pos hα ((m + 1) * N + N)
    have h3 : (3 : ℝ) < N * (((m + 1 : ℕ) * N : ℕ) / (2 * α)) := by
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg (N : ℝ))]
    have h4 : 4 * bessel ((m + 1) * N + N) α < bessel ((m + 1) * N) α := by
      refine lt_of_lt_of_le ?_ h1
      exact mul_lt_mul_of_pos_right (by linarith) h2
    have h5 : (m + 1 + 1) * N = (m + 1) * N + N := by ring
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [hG]
    rw [h5]
    push_cast
    calc ((m : ℝ) + 1 + 1) ^ 2 * bessel ((m + 1) * N + N) α
        ≤ ((m : ℝ) + 1) ^ 2 * (4 * bessel ((m + 1) * N + N) α) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith) h2.le
      _ < ((m : ℝ) + 1) ^ 2 * bessel ((m + 1) * N) α :=
          mul_lt_mul_of_pos_left h4 (by positivity)
  have hanti : Antitone G := antitone_nat_of_succ_le fun m ↦ (hratio m).le
  have hsum := hasSum_gridSum (by omega : 0 < N) hα
  have hle := hanti.alternating_series_le_tendsto hsum.tendsto_sum_nat 1
  have hpos : 0 < α * gridSum N (2 * α) / N ^ 3 := by
    refine lt_of_lt_of_le ?_ hle
    have h7 : ∑ i ∈ range (2 * 1), (-1) ^ i * G i = G 0 - G 1 := by
      simp [sum_range_succ, sub_eq_add_neg]
    rw [h7]
    exact sub_pos.mpr (hratio 0)
  have h6 : 0 < α * gridSum N (2 * α) := by
    rwa [div_pos_iff_of_pos_right (by positivity)] at hpos
  exact pos_of_mul_pos_right h6 hα.le

/-- **The sum over the half-shifted grid is positive** for `N ≥ 2` and `y > 0`. -/
theorem gridSum_pos {N : ℕ} (hN : 2 ≤ N) {y : ℝ} (hy : 0 < y) : 0 < gridSum N y := by
  rcases le_or_gt ((N : ℝ) ^ 2) (3 * y) with h | h
  · exact gridSum_pos_of_large hN h
  · exact gridSum_pos_of_small hN hy h

end LGT.Torelon
