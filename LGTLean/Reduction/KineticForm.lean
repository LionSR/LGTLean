/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.AnalyticBand
import LGTLean.Net.QuadraticTaylor

/-!
# The quadratic form of a band edge at zero momentum

Let `E` be the lowest level of a family `M` of matrices with a quadratic band edge
(`IsQuadraticBand M E w η`, `LGTLean/Reduction/QuadraticBand.lean`), and let
`E(k) = E(0) + B(k, k) + O(|k|⁴)` with a bilinear form `B` (`HasQuadraticExpansion E B`). With
`waveSlope D = 2 - 2/D`, this file proves

    |B(v, v) - w (2 - 2/D) |v|²| ≤ η w (2 - 2/D) |v|².

The bounds in `IsQuadraticBand` contain `Δ(k) = ∑_μ (2 - 2 cos k_μ)` and a term of fourth order; one
divides them at `k = t v` by `t²` and lets `t → 0`.

## Main results

* `LGT.laplaceWave_scaled_limit`: `Δ(t v) / t² → |v|²`.
* `LGT.IsQuadraticBand.kinetic_bound`: the bound on `B`.
-/

open Matrix Finset Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
  {M N : (Fin D → ℂ) → Matrix I I ℂ} {E : (Fin D → ℝ) → ℝ} {w η : ℝ}

private theorem sinc_laplace (x : ℝ) :
    2 - 2 * Real.cos x = (x * Real.sinc (x / 2)) ^ 2 := by
  by_cases h : x = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero (by positivity : x / 2 ≠ 0),
    show x * (Real.sin (x / 2) / (x / 2)) = 2 * Real.sin (x / 2) by field_simp,
    show Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 by
      rw [← Real.cos_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]]
  linarith [Real.sin_sq_add_cos_sq (x / 2)]

/-- The symbol `Δ(k) = ∑_μ (2 - 2 cos k_μ)` of the lattice Laplacian satisfies
`Δ(t v) / t² → ∑_i v_i²` as `t → 0`. -/
theorem laplaceWave_scaled_limit (v : Fin D → ℝ) :
    Tendsto (fun t : ℝ ↦ laplaceWave (t • v) / t ^ 2) (𝓝[≠] 0) (𝓝 (∑ i, (v i) ^ 2)) := by
  let f (t : ℝ) := ∑ i, (v i * Real.sinc (t * v i / 2)) ^ 2
  have hf : Continuous f := by
    unfold f
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have h : Continuous fun t : ℝ ↦ t * v i / 2 := by fun_prop
    exact (continuous_const.mul (Real.continuous_sinc.comp h)).pow 2
  have h0 : f 0 = ∑ i, (v i) ^ 2 := by simp [f]
  rw [← h0]
  refine ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [eq_div_iff (pow_ne_zero 2 ht'), laplaceWave]
  unfold f
  rw [sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [sinc_laplace, Pi.smul_apply, smul_eq_mul]; ring

namespace IsQuadraticBand

/-- The lowest level takes the same value at two momenta at which the matrices have the same
characteristic polynomial. -/
theorem congr_energy (h : IsQuadraticBand M E w η) {x y : Fin D → ℝ}
    (hxy : (M fun i ↦ x i).charpoly = (M fun i ↦ y i).charpoly) : E x = E y := by
  have h1 := spectrum_eq_of_charpoly_eq hxy
  apply le_antisymm
  · exact h.least x _ (h1.symm ▸ h.mem y)
  · exact h.least y _ (h1 ▸ h.mem x)

/-- **Relative bound on the kinetic form.** The quadratic form `B` of the expansion of `E` at zero
differs from `w (2 - 2/D) |v|²` by at most the relative error `η`, for every direction `v`. -/
theorem kinetic_bound (h : IsQuadraticBand M E w η)
    {B : (Fin D → ℝ) [×2] → L[ℝ] ℝ} (hB : HasQuadraticExpansion E B) (v : Fin D → ℝ) :
    |B (fun _ ↦ v) - w * waveSlope D * ∑ i, (v i) ^ 2| ≤
      η * (w * waveSlope D * ∑ i, (v i) ^ 2) := by
  have hL := laplaceWave_scaled_limit v
  have h1 := (hL.const_mul (waveSlope D)).const_mul w
  have h2 := le_of_tendsto_of_tendsto' (h1.const_mul (1 - η)) (hB.tendsto v) fun t ↦ by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.lower (t • v)) (sq_nonneg t)
  have h0 : Tendsto (fun t : ℝ ↦ laplaceWave (t • v)) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hL.mul (ht.pow 2) |>.congr' (f₂ := fun t ↦ laplaceWave (t • v)) (by
      filter_upwards [self_mem_nhdsWithin] with t ht'
      exact div_mul_cancel₀ _ (pow_ne_zero 2 (show t ≠ 0 from ht')))
  have h3 := (hL.const_mul (waveSlope D)).add ((hL.mul h0).div_const (2 * D))
  have h4 := le_of_tendsto_of_tendsto' (hB.tendsto v) ((h3.const_mul w).const_mul (1 + η))
    fun t ↦ by
      refine (div_le_div_of_nonneg_right (h.upper_quadratic (t • v)) (sq_nonneg t)).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
  simp only [mul_zero, zero_div, add_zero] at h4
  rw [abs_le]
  constructor <;> linarith

end IsQuadraticBand

end LGT

end
