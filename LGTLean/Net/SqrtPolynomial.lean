/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# A polynomial approximation of the square root with its derivative

For every `M ≥ 0` and `δ > 0` there is a real polynomial `p` with `√t ≤ p(t) ≤ √t + δ` and
`4 t p'(t)² ≤ 1 + δ` on `[0, M]` (`ManyBody.exists_polynomial_sqrt`). For a function `F` with values
in `[-√M, √M]` the function `p(F²)` is thus close to `|F|`, and its derivatives are at most those of
`F`, up to a factor `1 + δ`. The use of `√(|ψ|² + ε²)` for this purpose is the standard proof of the
diamagnetic inequality; the polynomial stays in an algebra of functions that contains `|ψ|²`.

No statement here mentions gauge theory; the file belongs in Mathlib or QICLean.
-/

open Polynomial Set

namespace ManyBody

/-- A polynomial with a given derivative. -/
theorem exists_derivative_eq (r : ℝ[X]) : ∃ p : ℝ[X], derivative p = r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', by simp⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel]
    congr 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

/-- **A polynomial approximation of the square root with its derivative**: `√t ≤ p(t) ≤ √t + δ` and
`4 t p'(t)² ≤ 1 + δ` for `0 ≤ t ≤ M`. -/
theorem exists_polynomial_sqrt {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ p : ℝ[X], ∀ t ∈ Icc 0 M, √t ≤ p.eval t ∧ p.eval t ≤ √t + δ ∧
      4 * t * (derivative p).eval t ^ 2 ≤ 1 + δ := by
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  -- the error of the derivative
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η > 0, 2 * (η * M) ≤ ε ∧ (1 + 2 * √M * η) ^ 2 ≤ 1 + δ := by
    have h1 : Filter.Tendsto (fun η : ℝ ↦ 2 * (η * M)) (nhds 0) (nhds (2 * (0 * M))) :=
      (by fun_prop : Continuous fun η : ℝ ↦ 2 * (η * M)).tendsto 0
    have h2 : Filter.Tendsto (fun η : ℝ ↦ (1 + 2 * √M * η) ^ 2) (nhds 0)
        (nhds ((1 + 2 * √M * 0) ^ 2)) :=
      (by fun_prop : Continuous fun η : ℝ ↦ (1 + 2 * √M * η) ^ 2).tendsto 0
    have h3 := (h1.eventually_lt_const (u := ε) (by simpa using hε0)).and
      (h2.eventually_lt_const (u := 1 + δ) (by simpa using hδ))
    obtain ⟨s, hs, h4⟩ := Metric.eventually_nhds_iff.1 h3
    have h5 := h4 (y := s / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith)
    exact ⟨s / 2, by positivity, h5.1.le, h5.2.le⟩
  have hpos : ∀ t ∈ Icc 0 M, 0 < √(t + ε ^ 2) := fun t ht ↦
    Real.sqrt_pos.2 (by have := ht.1; positivity)
  have hcont : ContinuousOn (fun t ↦ 1 / (2 * √(t + ε ^ 2))) (Icc 0 M) :=
    continuousOn_const.div (continuousOn_const.mul (Continuous.continuousOn (by fun_prop)))
      fun t ht ↦ (mul_pos two_pos (hpos t ht)).ne'
  obtain ⟨r, hr⟩ := exists_polynomial_near_of_continuousOn 0 M _ hcont η hη0
  obtain ⟨p₀, hp₀⟩ := exists_derivative_eq r
  set c := √(0 + ε ^ 2) - p₀.eval 0 with hc
  -- the error of the polynomial
  have herr : ∀ t ∈ Icc 0 M, |p₀.eval t + c - √(t + ε ^ 2)| ≤ η * M := fun t ht ↦ by
    have h1 : ∀ x ∈ Icc 0 M, HasDerivWithinAt (fun x ↦ p₀.eval x + c - √(x + ε ^ 2))
        (r.eval x - 1 / (2 * √(x + ε ^ 2))) (Icc 0 M) x := fun x hx ↦ by
      have h2 : HasDerivAt (fun x ↦ √(x + ε ^ 2)) (1 / (2 * √(x + ε ^ 2))) x :=
        ((hasDerivAt_id x).add_const (ε ^ 2)).sqrt (Real.sqrt_pos.1 (hpos x hx)).ne'
      have h3 := ((p₀.hasDerivAt x).add_const c).sub h2
      rw [hp₀] at h3
      exact h3.hasDerivWithinAt
    have h4 := (convex_Icc 0 M).norm_image_sub_le_of_norm_hasDerivWithin_le (C := η) h1
      (fun x hx ↦ (hr x hx).le) (left_mem_Icc.2 hM) ht
    have h5 : p₀.eval 0 + c - √(0 + ε ^ 2) = 0 := by rw [hc]; ring
    rw [h5, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left ht.2 hη0.le)
  refine ⟨p₀ + C (c + η * M), fun t ht ↦ ?_⟩
  have h1 := abs_le.1 (herr t ht)
  have h2 : √t ≤ √(t + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h3 : √(t + ε ^ 2) ≤ √t + ε := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ht.1, Real.sqrt_nonneg t]
  simp only [eval_add, eval_C, derivative_add, derivative_C, add_zero, hp₀]
  refine ⟨by linarith, by linarith, ?_⟩
  -- the derivative
  have h4 := hr t ht
  have h5 : √t * |r.eval t| ≤ 1 / 2 + √M * η := by
    have h6 : |r.eval t| ≤ 1 / (2 * √(t + ε ^ 2)) + η := by
      have h7 := hpos t ht
      have h8 : |1 / (2 * √(t + ε ^ 2))| = 1 / (2 * √(t + ε ^ 2)) := abs_of_pos (by positivity)
      have := abs_sub_abs_le_abs_sub (r.eval t) (1 / (2 * √(t + ε ^ 2)))
      linarith
    calc √t * |r.eval t| ≤ √t * (1 / (2 * √(t + ε ^ 2)) + η) := by gcongr
      _ = √t / √(t + ε ^ 2) / 2 + √t * η := by
        have := (hpos t ht).ne'
        field_simp
      _ ≤ 1 / 2 + √M * η := by
        have h9 : √t / √(t + ε ^ 2) ≤ 1 := (div_le_one (hpos t ht)).2 h2
        have h10 := Real.sqrt_le_sqrt ht.2
        gcongr
  calc 4 * t * r.eval t ^ 2 = (2 * (√t * |r.eval t|)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt ht.1, sq_abs]; ring
    _ ≤ (2 * (1 / 2 + √M * η)) ^ 2 := by gcongr
    _ = (1 + 2 * √M * η) ^ 2 := by ring
    _ ≤ 1 + δ := hη2

end ManyBody
