/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CircleGinibre

/-!
# Draft
-/

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

namespace LGT

/-! ### Limits of the heat kernel for small times -/

section Limit

variable {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

theorem circleHeat_inv {s : ℝ} (hs : 0 < s) (z : Circle) : circleHeat s z⁻¹ = circleHeat s z := by
  have h1 : (fun n : ℤ ↦ Real.exp (-(s * (n : ℝ) ^ 2)) * ((z⁻¹ ^ n : Circle) : ℂ).re) =
      fun n : ℤ ↦ Real.exp (-(s * (n : ℝ) ^ 2)) * ((z ^ n : Circle) : ℂ).re := by
    funext n
    rw [inv_zpow, Circle.coe_inv_eq_conj, Complex.conj_re]
  have h2 := hasSum_circleHeat_re hs z⁻¹
  rw [h1] at h2
  exact h2.unique (hasSum_circleHeat_re hs z)

theorem exists_abs_circleHeat_le {s : ℝ} (hs : 0 < s) :
    ∃ C, 0 ≤ C ∧ ∀ z, |circleHeat s z| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_circleHeat hs).continuousOn
  exact ⟨C, (norm_nonneg _).trans (hC 1 (Set.mem_univ _)), fun z ↦ hC z (Set.mem_univ _)⟩

theorem circleHeat_one_pos {s : ℝ} (hs : 0 < s) : 0 < circleHeat s 1 := by
  have h := hasSum_circleHeat_re hs 1
  simp only [one_zpow, Circle.coe_one, Complex.one_re, mul_one] at h
  rw [← h.tsum_eq]
  exact (summable_exp_int_sq hs).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem integral_circleHeat {s : ℝ} (hs : 0 < s) : ∫ u, circleHeat s u ∂ν = 1 := by
  have h1 := integral_circleHeat_mul_zpow (μ := ν) hs 1 0
  simp only [zpow_zero, mul_one, one_mul, circleHeat_inv hs] at h1
  rw [integral_complex_ofReal] at h1
  have h2 : ((∫ u, circleHeat s u ∂ν : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := h1.trans (by simp)
  exact Complex.ofReal_inj.1 h2

/-- **The semigroup property.** -/
theorem integral_circleHeat_mul_circleHeat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (z : Circle) :
    ∫ u, circleHeat s (z * u⁻¹) * circleHeat t u ∂ν = circleHeat (s + t) z := by
  have hc : Continuous fun u : Circle ↦ (circleHeat t u : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_circleHeat ht)
  have h1 := hasSum_integral_circleHeat (μ := ν) hs hc z
  have h2 : ∀ n : ℤ, ∫ u : Circle, (circleHeat t u : ℂ) * (u : ℂ) ^ (-n) ∂ν =
      (Real.exp (-(t * (n : ℝ) ^ 2)) : ℂ) := fun n ↦ by
    have h3 := integral_circleHeat_mul_zpow (μ := ν) ht 1 (-n)
    simp only [one_mul, circleHeat_inv ht, Circle.coe_one, one_zpow, mul_one] at h3
    rw [h3]
    push_cast
    ring_nf
  have h4 : ∫ u, (circleHeat s (z * u⁻¹) : ℂ) * (circleHeat t u : ℂ) ∂ν = circleHeat (s + t) z := by
    refine h1.unique (hasSum_of_eq (fun n ↦ ?_) (hasSum_circleHeat (add_pos hs ht) z))
    rw [h2, mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  simp only [← Complex.ofReal_mul] at h4
  rw [integral_complex_ofReal, Complex.ofReal_inj] at h4
  exact h4

/-- **The heat kernel for small times** concentrates at one. -/
theorem tendsto_integral_circleHeat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) (z : Circle) :
    Tendsto (fun n ↦ ∫ u, circleHeat s (z * u⁻¹) * (circleHeat t u * circleHeat (ε n) u) ∂ν) atTop
      (𝓝 (circleHeat s z * circleHeat t 1)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_circleHeat_le ht
  have hexp : ∀ r : ℝ, Tendsto (fun n ↦ Real.exp (-(ε n * r))) atTop (𝓝 1) := fun r ↦ by
    have h1 : Tendsto (fun n ↦ -(ε n * r)) atTop (𝓝 0) := by simpa using (hε0.mul_const r).neg
    simpa using (Real.continuous_exp.tendsto 0).comp h1
  -- the coefficients
  set B : ℕ → ℤ → ℂ := fun n k ↦
    ∫ u : Circle, ((circleHeat t u : ℂ) * (circleHeat (ε n) u : ℂ)) * (u : ℂ) ^ (-k) ∂ν with hB
  have hBs : ∀ n k, HasSum (fun m : ℤ ↦ (Real.exp (-(t * (m : ℝ) ^ 2)) : ℂ) *
      (Real.exp (-(ε n * ((k + m : ℤ) : ℝ) ^ 2)) : ℂ)) (B n k) := fun n k ↦ by
    have hc : Continuous fun u : Circle ↦ (circleHeat (ε n) u : ℂ) * (u : ℂ) ^ (-k) :=
      (Complex.continuous_ofReal.comp (continuous_circleHeat (hε n))).mul (continuous_circle_zpow _)
    have h1 := hasSum_integral_circleHeat (μ := ν) ht hc 1
    simp only [one_mul, circleHeat_inv ht, Circle.coe_one, one_zpow, mul_one] at h1
    have h2 : ∀ m : ℤ, ∫ u : Circle, (circleHeat (ε n) u : ℂ) * (u : ℂ) ^ (-k) * (u : ℂ) ^ (-m) ∂ν =
        (Real.exp (-(ε n * ((k + m : ℤ) : ℝ) ^ 2)) : ℂ) := fun m ↦ by
      have h3 := integral_circleHeat_mul_zpow (μ := ν) (hε n) 1 (-(k + m))
      simp only [one_mul, circleHeat_inv (hε n), Circle.coe_one, one_zpow, mul_one] at h3
      rw [show (((-(k + m) : ℤ) : ℝ)) ^ 2 = ((k + m : ℤ) : ℝ) ^ 2 by push_cast; ring] at h3
      rw [← h3]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero u), neg_add]
    have h4 : B n k = ∫ u : Circle, (circleHeat t u : ℂ) *
        ((circleHeat (ε n) u : ℂ) * (u : ℂ) ^ (-k)) ∂ν := by
      rw [hB]
      exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [mul_assoc])
    rw [h4]
    exact hasSum_of_eq (fun m ↦ by rw [h2]) h1
  have hBlim : ∀ k, Tendsto (fun n ↦ B n k) atTop (𝓝 (circleHeat t 1 : ℂ)) := fun k ↦ by
    have h1 : (circleHeat t 1 : ℂ) = ∑' m : ℤ, (Real.exp (-(t * (m : ℝ) ^ 2)) : ℂ) := by
      rw [ofReal_circleHeat ht]
      simp
    simp only [← (hBs _ k).tsum_eq]
    rw [h1]
    refine tendsto_tsum_of_dominated_convergence (summable_exp_int_sq ht) (fun m ↦ ?_)
      (.of_forall fun n m ↦ ?_)
    · have h2 := ((Complex.continuous_ofReal.tendsto 1).comp
        (hexp (((k + m : ℤ) : ℝ) ^ 2))).const_mul (Real.exp (-(t * (m : ℝ) ^ 2)) : ℂ)
      simpa using h2
    · rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
      have := hε n
      exact neg_nonpos.2 (by positivity)
  have hBb : ∀ n k, ‖B n k‖ ≤ ∑' m : ℤ, Real.exp (-(t * (m : ℝ) ^ 2)) := fun n k ↦ by
    rw [← (hBs n k).tsum_eq]
    refine tsum_of_norm_bounded (summable_exp_int_sq ht).hasSum fun m ↦ ?_
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
    have := hε n
    exact neg_nonpos.2 (by positivity)
  -- the integral
  have hsum : ∀ n, HasSum (fun k : ℤ ↦ (Real.exp (-(s * (k : ℝ) ^ 2)) : ℂ) * (z : ℂ) ^ k * B n k)
      ((∫ u, circleHeat s (z * u⁻¹) * (circleHeat t u * circleHeat (ε n) u) ∂ν : ℝ) : ℂ) :=
    fun n ↦ by
      have hc : Continuous fun u : Circle ↦ (circleHeat t u : ℂ) * (circleHeat (ε n) u : ℂ) :=
        (Complex.continuous_ofReal.comp (continuous_circleHeat ht)).mul
          (Complex.continuous_ofReal.comp (continuous_circleHeat (hε n)))
      have h1 := hasSum_integral_circleHeat (μ := ν) hs hc z
      rw [← integral_complex_ofReal]
      simp only [Complex.ofReal_mul]
      exact h1
  have h1 : Tendsto (fun n ↦ ((∫ u, circleHeat s (z * u⁻¹) *
      (circleHeat t u * circleHeat (ε n) u) ∂ν : ℝ) : ℂ)) atTop
        (𝓝 ((circleHeat s z * circleHeat t 1 : ℝ) : ℂ)) := by
    simp only [← (hsum _).tsum_eq]
    rw [Complex.ofReal_mul, ofReal_circleHeat hs, ← tsum_mul_right]
    refine tendsto_tsum_of_dominated_convergence ((summable_exp_int_sq hs).mul_right
      (∑' m : ℤ, Real.exp (-(t * (m : ℝ) ^ 2)))) (fun k ↦ (hBlim k).const_mul _)
      (.of_forall fun n k ↦ ?_)
    rw [norm_mul, norm_mul, norm_circle_zpow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hBb n k) (Real.exp_pos _).le
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  simpa only [Function.comp_def, Complex.ofReal_re] using h2

end Limit

end LGT

end
