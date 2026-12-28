/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.PathBound

/-!
# Scales for a path on a two-dimensional torus

For a linear size between `n^12` and `(n+1)^12`, use a time cutoff
`n^2` and a support radius proportional to `n^2`. The cost of the
propagation of the enlarged terms is then of order `n^6` in the
exponent. A buffer of `n^8` enlarged supports suffices. The mesh
`1/n^60` makes the total quadratic error vanish. No sharpness is
intended. This file is the scalar part of the estimate in PathBound.
-/

open Filter Topology SpectralFilter

noncomputable section

namespace LGT

theorem tendsto_nat_pow_mul_exp_neg (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-(b * n))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_natCast, neg_mul] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) b hb).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tendsto_nat_const_div_pow (a : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ ↦ a / (n : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop)

variable {s C B v A K : ℝ}

private theorem tendsto_spatial_remainder (hA : 2 * Real.exp 1 * v + 1 ≤ A) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 76 *
      Real.exp (2 * Real.exp 1 * v * n ^ 2 - A * n ^ 2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nat_pow_mul_exp_neg 76 zero_lt_one) ?_ ?_
  · exact .of_forall fun _ ↦ by positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg (n : ℝ))]

private theorem kernelExponent_one_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ kernelExponent 1 = x := by
  rw [show kernelExponent 1 = 1 / 2 by norm_num [kernelExponent],
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hx]

/-- The sum of the transfer errors goes to zero at these scales. -/
theorem tendsto_total_stepError (hs : 0 < s) (hA : 2 * Real.exp 1 * v + 1 ≤ A)
    (C B : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 60 * stepError 1 s (C * n ^ 24) B
      (B / n ^ 60) v (A * n ^ 2) (n ^ 2)) atTop (𝓝 0) := by
  let f := filterL1 1 s
  let g := filterLocalityConst 1 s 2 1
  let c := filterLocalityRate 1 s 1 1
  have hc : 0 < c := filterLocalityRate_pos le_rfl hs zero_lt_one zero_lt_one
  have h₁ := tendsto_nat_const_div_pow ((f + f ^ 2) * C ^ 2 * B ^ 2) (k := 8) (by decide)
  have h₂ := (tendsto_spatial_remainder hA).const_mul (2 * f * C ^ 3 * B ^ 2)
  have h₃ := (tendsto_nat_pow_mul_exp_neg 60 hc).const_mul (2 * g)
  have h := (h₁.add h₂).add h₃
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  dsimp only [stepError, transportError, transportTail, localEvolutionError, f, g, c]
  rw [kernelExponent_one_sq hn'.le]
  field_simp
  ring

private theorem tendsto_propagation (D : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 24 * Real.exp (D * n ^ 6 - n ^ 8)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nat_pow_mul_exp_neg 24 zero_lt_one) ?_ ?_
  · exact .of_forall fun _ ↦ by positivity
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (D + 1))]
    with n hn hD
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ : D + 1 ≤ (n : ℝ) ^ 2 := le_trans hD (by nlinarith)
  have h₂ : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by decide)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n : ℝ) ^ 6 by positivity)]

/-- Propagation and vector transport together have vanishing total error. -/
theorem tendsto_total_pathError (hs : 0 < s) (hA : 2 * Real.exp 1 * v + 1 ≤ A)
    (C B K : ℝ) :
    Tendsto (fun n : ℕ ↦ pathError 1 s (C * n ^ 24) B
      (B / n ^ 60) v (A * n ^ 2) (n ^ 2) (K * n ^ 4) (n ^ 60) (n ^ 8)) atTop (𝓝 0) := by
  have h₁ := (tendsto_propagation (2 * K * filterL1 1 s * B * Real.exp 2)).const_mul (2 * C)
  have h₂ := (tendsto_total_stepError hs hA C B).const_mul 4
  have h := h₁.add h₂
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  dsimp only [pathError]
  have he : 2 * (K * (n : ℝ) ^ 4 * (filterL1 1 s * (B / n ^ 60 * n ^ 2)) *
      Real.exp 2) * n ^ 60 = 2 * K * filterL1 1 s * B * Real.exp 2 * n ^ 6 := by
    field_simp
  rw [he]
  ring

/-- All four smallness requirements for the discrete construction, with
constants independent of the particular interactions. -/
theorem eventually_transport_scales (hs : 0 < s) (hA : 2 * Real.exp 1 * v + 1 ≤ A)
    (C B K : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let Q := C * (n : ℝ) ^ 24
      let m := B / (n : ℝ) ^ 60
      Q * m ≤ s ∧ Q * m * n ^ 2 ≤ 1 ∧
      (n : ℝ) ^ 60 * stepError 1 s Q B m v (A * n ^ 2) (n ^ 2) < 1 ∧
      pathError 1 s Q B m v (A * n ^ 2) (n ^ 2) (K * n ^ 4) (n ^ 60) (n ^ 8) ≤ 1 / 2 := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_nat_const_div_pow (C * B) (k := 36) (by decide)).eventually
      (gt_mem_nhds hs),
    (tendsto_nat_const_div_pow (C * B) (k := 34) (by decide)).eventually
      (gt_mem_nhds zero_lt_one),
    (tendsto_total_stepError hs hA C B).eventually (gt_mem_nhds zero_lt_one),
    (tendsto_total_pathError hs hA C B K).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with n hn h₁ h₂ h₃ h₄
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact ⟨le_trans (le_of_eq (by field_simp)) (le_of_lt h₁),
    le_trans (le_of_eq (by field_simp)) (le_of_lt h₂), h₃, le_of_lt h₄⟩

end LGT
