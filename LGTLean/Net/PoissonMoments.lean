/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PoissonSummation

/-!
# First and second moments in the Poisson summation of Gaussian sums

The two sums of `LGTLean.Net.PoissonSummation` are differentiated in the shift `z`. With the
constant `c` of the summation formula, `y_m = A⁻¹(z + m)`, `w(n) = exp(-π n·An + 2πi n·z)` and
`d(m) = exp(-π (z + m)·A⁻¹(z + m))`,

* `Σ_n (n·u) w(n) = i c Σ_m (u·y_m) d(m)` (`ManyBody.GaussianSum.IsGaussian.tsum_first_moment`);
* `Σ_n (n·u)(n·v) w(n) = c ((u·A⁻¹v / 2π) Σ_m d(m) - Σ_m (u·y_m)(v·y_m) d(m))`
  (`ManyBody.GaussianSum.IsGaussian.tsum_second_moment`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Complex Matrix
open scoped Real

noncomputable section

namespace ManyBody

namespace GaussianSum

/-- The derivative at zero of a sum of exponentials whose coefficients decay fast. -/
theorem hasDerivAt_tsum_exp {κ : Type*} {a b : κ → ℂ} {r : κ → ℝ} (hb : ∀ k, ‖b k‖ ≤ r k)
    (hs : ∀ C : ℝ, Summable fun k ↦ ‖a k‖ * Real.exp (C * r k)) :
    HasDerivAt (fun t : ℂ ↦ ∑' k, a k * cexp (t * b k)) (∑' k, a k * b k) 0 := by
  have h := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (g := fun k t ↦ a k * cexp (t * b k))
    (g' := fun k t ↦ a k * (cexp (t * b k) * b k)) (y₀ := 0) (y := 0) (hs 2) Metric.isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun k t _ ↦ ((hasDerivAt_mul_const (b k)).cexp).const_mul (a k)) (fun k t ht ↦ ?_)
    (Metric.mem_ball_self one_pos) ?_ (Metric.mem_ball_self one_pos)
  · simpa using h
  · rw [norm_mul, norm_mul, norm_exp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : (t * b k).re ≤ r k := (re_le_norm _).trans <| by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp ht).le).trans (hb k)
    calc Real.exp (t * b k).re * ‖b k‖ ≤ Real.exp (r k) * Real.exp (r k) :=
          mul_le_mul (Real.exp_le_exp.mpr h1)
            ((hb k).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * r k) := by rw [← Real.exp_add, two_mul]
  · simpa using Summable.of_norm (f := a) (by simpa using hs 0)

variable {ι : Type*} [Fintype ι]

theorem wave_add_smul (A : Matrix ι ι ℂ) (z u : ι → ℂ) (t : ℂ) (n : ι → ℤ) :
    wave A (z + t • u) n = wave A z n * cexp (t * (2 * π * I * (intVec n ⬝ᵥ u))) := by
  rw [wave, wave, ← Complex.exp_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1
  ring

/-- Coefficients of linear growth do not affect the convergence. -/
theorem summable_mul_exp {f a : (ι → ℤ) → ℂ} {K : ℝ}
    (hf : ∀ C : ℝ, Summable fun n ↦ ‖f n‖ * Real.exp (C * size n))
    (ha : ∀ n, ‖a n‖ ≤ K * (1 + size n)) (C : ℝ) :
    Summable fun n ↦ ‖a n * f n‖ * Real.exp (C * (K * (1 + size n))) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hf ((1 + C) * K)).mul_left (Real.exp ((1 + C) * K)))
  have h1 : ‖a n‖ ≤ Real.exp (K * (1 + size n)) :=
    (ha n).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc ‖a n * f n‖ * Real.exp (C * (K * (1 + size n)))
      ≤ Real.exp (K * (1 + size n)) * ‖f n‖ * Real.exp (C * (K * (1 + size n))) := by
        rw [norm_mul]; gcongr
    _ = Real.exp ((1 + C) * K) * (‖f n‖ * Real.exp ((1 + C) * K * size n)) := by
        have h2 : Real.exp (K * (1 + size n)) * Real.exp (C * (K * (1 + size n))) =
            Real.exp ((1 + C) * K) * Real.exp ((1 + C) * K * size n) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
        linear_combination ‖f n‖ * h2

theorem exists_norm_dotProduct_le (z u : ι → ℂ) :
    ∃ K, 0 ≤ K ∧ ∀ n : ι → ℤ, ‖(z + intVec n) ⬝ᵥ u‖ ≤ K * (1 + size n) := by
  refine ⟨‖z ⬝ᵥ u‖ + ∑ i, ‖u i‖, by positivity, fun n ↦ ?_⟩
  rw [add_dotProduct]
  have h1 := norm_dotProduct_le n u
  have h2 := size_nonneg n
  have h3 : 0 ≤ ∑ i, ‖u i‖ := by positivity
  nlinarith [norm_add_le (z ⬝ᵥ u) (intVec n ⬝ᵥ u), mul_nonneg (norm_nonneg (z ⬝ᵥ u)) h2]

theorem summable_linear {f : (ι → ℤ) → ℂ}
    (hf : ∀ C : ℝ, Summable fun n ↦ ‖f n‖ * Real.exp (C * size n)) (z u : ι → ℂ) :
    Summable fun n ↦ ((z + intVec n) ⬝ᵥ u) * f n := by
  obtain ⟨K, -, hK1⟩ := exists_norm_dotProduct_le z u
  exact Summable.of_norm (by simpa using summable_mul_exp hf hK1 0)

/-- The derivative of a sum with an exponential and a coefficient of linear growth. -/
theorem hasDerivAt_linear {f : (ι → ℤ) → ℂ}
    (hf : ∀ C : ℝ, Summable fun n ↦ ‖f n‖ * Real.exp (C * size n)) (z u v : ι → ℂ)
    (s₀ s₁ s₂ : ℂ) :
    HasDerivAt (fun t : ℂ ↦ ∑' n, (s₀ + s₁ * ((z + intVec n) ⬝ᵥ u)) * f n *
        cexp (t * (s₂ * ((z + intVec n) ⬝ᵥ v))))
      (∑' n, (s₀ + s₁ * ((z + intVec n) ⬝ᵥ u)) * f n * (s₂ * ((z + intVec n) ⬝ᵥ v))) 0 := by
  obtain ⟨K, hK, hK1⟩ := exists_norm_dotProduct_le z u
  obtain ⟨M, hM, hM1⟩ := exists_norm_dotProduct_le z v
  have hn : ∀ n : ι → ℤ, 0 ≤ size n := size_nonneg
  refine hasDerivAt_tsum_exp (r := fun n ↦ (‖s₀‖ + ‖s₁‖ * K + ‖s₂‖ * M) * (1 + size n))
    (fun n ↦ ?_) (summable_mul_exp hf fun n ↦ ?_)
  · have h := mul_le_mul_of_nonneg_left (hM1 n) (norm_nonneg s₂)
    have h1 : 0 ≤ (‖s₀‖ + ‖s₁‖ * K) * (1 + size n) :=
      mul_nonneg (by positivity) (by linarith [hn n])
    rw [norm_mul]
    linarith
  · have h := mul_le_mul_of_nonneg_left (hK1 n) (norm_nonneg s₁)
    have h1 : 0 ≤ ‖s₂‖ * M * (1 + size n) := mul_nonneg (by positivity) (by linarith [hn n])
    rw [← norm_mul] at h
    linarith [norm_add_le s₀ (s₁ * ((z + intVec n) ⬝ᵥ u)), mul_nonneg (norm_nonneg s₀) (hn n)]

variable [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsGaussian A) {c : ℂ}
  (hc : ∀ z, ∑' n, wave A z n = c * ∑' m, dual A z m)

include hA

theorem dual_add_smul (z u : ι → ℂ) (t : ℂ) (m : ι → ℤ) :
    dual A (z + t • u) m = dual A z m *
      cexp (t * (-2 * π * ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ u))) *
        cexp (-π * t ^ 2 * (u ⬝ᵥ A⁻¹ *ᵥ u)) := by
  rw [dual, dual, ← Complex.exp_add, ← Complex.exp_add, add_right_comm]
  generalize z + intVec m = y
  rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    add_dotProduct, smul_dotProduct, dotProduct_mulVec_comm hA.inv.symm u y]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- The derivative of the dual sums, with a coefficient of linear growth. -/
theorem hasDerivAt_dual (z u v : ι → ℂ) (s₀ s₁ : ℂ) :
    HasDerivAt (fun t : ℂ ↦ ∑' m, (s₀ + s₁ * ((z + intVec m) ⬝ᵥ u)) * dual A (z + t • v) m)
      (∑' m, (s₀ + s₁ * ((z + intVec m) ⬝ᵥ u)) * dual A z m *
        (-2 * π * ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ v))) 0 := by
  have h1 := hasDerivAt_linear (hA.summable_dual_mul_exp z) z u (A⁻¹ *ᵥ v) s₀ s₁ (-2 * π)
  have h2 : HasDerivAt (fun t : ℂ ↦ cexp (-π * t ^ 2 * (v ⬝ᵥ A⁻¹ *ᵥ v))) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℂ)).const_mul (-π : ℂ)).mul_const
      (v ⬝ᵥ A⁻¹ *ᵥ v)).cexp
  have h3 := h1.mul h2
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, Complex.exp_zero, mul_one] at h3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.mul_apply, dual_add_smul hA, ← mul_assoc, ← tsum_mul_right]

omit [DecidableEq ι] in
/-- The derivative of the sums over the flux, with a coefficient of linear growth. -/
theorem hasDerivAt_wave (z u v : ι → ℂ) (s₀ s₁ : ℂ) :
    HasDerivAt (fun t : ℂ ↦ ∑' n, (s₀ + s₁ * (intVec n ⬝ᵥ u)) * wave A (z + t • v) n)
      (∑' n, (s₀ + s₁ * (intVec n ⬝ᵥ u)) * wave A z n * (2 * π * I * (intVec n ⬝ᵥ v))) 0 := by
  simpa only [zero_add, wave_add_smul, mul_assoc] using
    hasDerivAt_linear (hA.summable_wave_mul_exp z) 0 u v s₀ s₁ (2 * π * I)

include hc

/-- **The first moment.** -/
theorem IsGaussian.tsum_first_moment (z u : ι → ℂ) :
    ∑' n, (intVec n ⬝ᵥ u) * wave A z n =
      I * c * ∑' m, ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ u) * dual A z m := by
  have h1 := hasDerivAt_wave hA z 0 u 1 0
  have h2 := (hasDerivAt_dual hA z 0 u 1 0).const_mul c
  simp only [zero_mul, add_zero, one_mul, hc] at h1 h2
  have h3 := h1.unique h2
  rw [tsum_congr fun n ↦ show wave A z n * (2 * π * I * (intVec n ⬝ᵥ u)) =
      2 * π * I * ((intVec n ⬝ᵥ u) * wave A z n) by ring,
    tsum_congr fun m ↦ show dual A z m * (-2 * π * ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ u)) =
      -2 * π * (((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ u) * dual A z m) by ring,
    tsum_mul_left, tsum_mul_left] at h3
  refine mul_left_cancel₀ two_pi_I_ne_zero (h3.trans ?_)
  linear_combination (-2 * π * c * ∑' m, ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ u) * dual A z m) * I_sq

/-- **The second moment.** -/
theorem IsGaussian.tsum_second_moment (z u v : ι → ℂ) :
    ∑' n, (intVec n ⬝ᵥ u) * (intVec n ⬝ᵥ v) * wave A z n =
      c * (u ⬝ᵥ A⁻¹ *ᵥ v / (2 * π) * ∑' m, dual A z m -
        ∑' m, ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ u) * ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ v) * dual A z m) := by
  have h1 := hasDerivAt_wave hA z u v 0 1
  have h2 := hasDerivAt_dual hA z (A⁻¹ *ᵥ u) v 0 1
  have h3 := hasDerivAt_dual hA z 0 v 1 0
  simp only [zero_mul, add_zero, one_mul, zero_add, hA.tsum_first_moment hc] at h1 h2 h3
  have h4 := (h2.add (((hasDerivAt_id (0 : ℂ)).mul_const (v ⬝ᵥ A⁻¹ *ᵥ u)).mul h3)).const_mul (I * c)
  have h5 := h1.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_))
  · simp only [id_eq, zero_mul, add_zero, zero_smul] at h5
    have e1 : ∑' n, (intVec n ⬝ᵥ u) * wave A z n * (2 * π * I * (intVec n ⬝ᵥ v)) =
        2 * π * I * ∑' n, (intVec n ⬝ᵥ u) * (intVec n ⬝ᵥ v) * wave A z n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by ring
    have e2 : ∑' m, ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ u) * dual A z m *
        (-2 * π * ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ v)) = -2 * π * ∑' m, ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ u) *
          ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ v) * dual A z m := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by ring
    rw [e1, e2, dotProduct_mulVec_comm hA.inv.symm v u] at h5
    refine mul_left_cancel₀ two_pi_I_ne_zero (h5.trans ?_)
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  · have hs := summable_linear (hA.summable_dual_mul_exp (z + t • v)) z (A⁻¹ *ᵥ u)
    simp only [Pi.add_apply, Pi.mul_apply, id_eq]
    have e : ∀ m, ((z + t • v + intVec m) ⬝ᵥ A⁻¹ *ᵥ u) * dual A (z + t • v) m =
        ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ u) * dual A (z + t • v) m +
          t * (v ⬝ᵥ A⁻¹ *ᵥ u) * dual A (z + t • v) m := fun m ↦ by
      rw [add_right_comm, add_dotProduct _ (t • v), smul_dotProduct, smul_eq_mul]
      ring
    rw [tsum_congr e, hs.tsum_add ((hA.summable_dual _).mul_left _), tsum_mul_left]

end GaussianSum

end ManyBody

end
