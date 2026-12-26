/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilterTail
import LGTLean.Reduction.HeightGrowth
import LGTLean.Reduction.SiteEnergyEntropy

/-!
# The heights after a filtered evolution

Let `y(t)` be vectors with `‖y(t)‖ ≤ 2` and `‖e^{s min(f_e, K)} y(t)‖ ≤ C e^{v |t|}` for all `K`,
for example `y(t) = e^{itH} e^{-itH'} χ` for a normalized `χ` with exponential tails of the height
(`LGT.LocalCutoff.norm_exp_height_propagator_le`). Let `f` be the filter of QICLean. Then the height
of the site `e` in `x = ∫ f(t) y(t) dt` has a tail that decays faster than every power:

`‖1_{f_e > M} x‖ ≤ C' e^{-c' (M + 1)^α}`

(`LGT.LocalCutoff.norm_cut_height_integral_le`). For small `|t|` this is the growth of the heights,
and for large `|t|` the decay of the filter.

If in addition `‖x‖ ≤ d`, then `‖1_{f_e > M} x‖² ≤ d C' e^{-c' (M + 1)^α}`
(`LGT.LocalCutoff.norm_sq_cut_height_integral_le`), so that the moments of the height are small if
`x` is.

A bound of the tails is a bound of the mean of every energy `u ≤ c₀ (1 + f)^a` of the site
(`LGT.LocalCutoff.potentialEnergy_le_of_tails`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody MeasureTheory SpectralFilter LGT.FluxTail
open scoped lp ENNReal

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ : Type*} {f : κ → ℕ} {e : 𝔼} {s : ℝ}

/-- **Markov's inequality for the exponential weight.** -/
theorem norm_cut_height_le_heightWeight (hs : 0 ≤ s) (M : ℕ) (x : ConfigL2 𝔼 κ) :
    ‖cut {k : 𝔼 → κ | M < f (k e)} x‖ ≤ Real.exp (-(s * (M + 1 : ℕ))) *
      ‖mulOp (heightWeight f e s (M + 1)) _ (abs_heightWeight_le f e hs (M + 1)) x‖ :=
  norm_le_mul_of_forall_norm_le (Real.exp_pos _).le fun k ↦ by
    by_cases hk : M < f (k e)
    · rw [cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | M < f (k e)} from hk)]
      change _ ≤ _ * ‖(heightWeight f e s (M + 1) k : ℂ) * x k‖
      rw [heightWeight, min_eq_right (Nat.succ_le_of_lt hk), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_mul]
    · rw [cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | M < f (k e)} from hk), norm_zero]
      positivity

/-- **The tail of the height after a filtered evolution.** -/
theorem norm_cut_height_integral_le {p : ℕ} (hp : 1 ≤ p) {w : ℝ} (hw : 0 < w) (hs : 0 < s)
    {y : ℝ → ConfigL2 𝔼 κ} (hy : Continuous y) (hy2 : ∀ t, ‖y t‖ ≤ 2) {C v : ℝ} (hC : 0 ≤ C)
    (hv : 0 < v) (hyw : ∀ K t, ‖mulOp (heightWeight f e s K) _
      (abs_heightWeight_le f e hs.le K) (y t)‖ ≤ C * Real.exp (v * |t|)) (M : ℕ) :
    ‖cut {k : 𝔼 → κ | M < f (k e)} (∫ t, (spectralKernel p w t : ℂ) • y t)‖ ≤
      filterLocalityConst p w C s *
        Real.exp (-(filterLocalityRate p w v s * ((M + 1 : ℕ) : ℝ) ^ kernelExponent p)) := by
  have hk := integrable_spectralKernel hp hw
  have hint : Integrable fun t ↦ (spectralKernel p w t : ℂ) • y t := by
    refine (hk.norm.mul_const 2).mono' ?_ (.of_forall fun t ↦ ?_)
    · exact ((Complex.continuous_ofReal.comp (continuous_spectralKernel hp hw)).smul
        hy).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hy2 t) (norm_nonneg _)
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  refine (norm_integral_le_of_norm_le
    (integrable_abs_spectralKernel_mul_min hp hw hC v s ((M + 1 : ℕ) : ℝ))
    (.of_forall fun t ↦ ?_)).trans
      (integral_abs_spectralKernel_mul_le hp hw hC hv hs (Nat.cast_nonneg _))
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (le_min ((norm_cut_apply_le _ _).trans (hy2 t)) ?_)
    (abs_nonneg _)
  calc _ ≤ Real.exp (-(s * (M + 1 : ℕ))) * (C * Real.exp (v * |t|)) :=
        (norm_cut_height_le_heightWeight hs.le M _).trans
          (mul_le_mul_of_nonneg_left (hyw _ t) (Real.exp_pos _).le)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- **Interpolation**: if the filtered vector is small, so are its tails. -/
theorem norm_sq_cut_height_integral_le {p : ℕ} (hp : 1 ≤ p) {w : ℝ} (hw : 0 < w) (hs : 0 < s)
    {y : ℝ → ConfigL2 𝔼 κ} (hy : Continuous y) (hy2 : ∀ t, ‖y t‖ ≤ 2) {C v : ℝ} (hC : 0 ≤ C)
    (hv : 0 < v) (hyw : ∀ K t, ‖mulOp (heightWeight f e s K) _
      (abs_heightWeight_le f e hs.le K) (y t)‖ ≤ C * Real.exp (v * |t|)) {d : ℝ}
    (hd : ‖∫ t, (spectralKernel p w t : ℂ) • y t‖ ≤ d) (M : ℕ) :
    ‖cut {k : 𝔼 → κ | M < f (k e)} (∫ t, (spectralKernel p w t : ℂ) • y t)‖ ^ 2 ≤
      d * (filterLocalityConst p w C s *
        Real.exp (-(filterLocalityRate p w v s * ((M + 1 : ℕ) : ℝ) ^ kernelExponent p))) := by
  rw [sq]
  exact mul_le_mul ((norm_cut_apply_le _ _).trans hd)
    (norm_cut_height_integral_le hp hw hs hy hy2 hC hv hyw M) (norm_nonneg _)
    ((norm_nonneg _).trans hd)

/-- **The mean energy of a site from the tails of its height**: if `u ≤ c₀ (1 + f)^a` and
`‖1_{f_e > M} x‖² ≤ T_M`, then `⟨x, u_e x⟩ ≤ c₀ (‖x‖² + ∑_M (2 + M)^a T_M)`. -/
theorem potentialEnergy_le_of_tails {u : κ → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {a : ℕ}
    (hu : ∀ l, u l ≤ c₀ * (1 + f l) ^ a) {x : ConfigL2 𝔼 κ} {T : ℕ → ℝ}
    (hT : ∀ M, ‖cut {k : 𝔼 → κ | M < f (k e)} x‖ ^ 2 ≤ T M) :
    potentialEnergy (fun k : 𝔼 → κ ↦ u (k e)) x ≤ ENNReal.ofReal c₀ *
      (ENNReal.ofReal (‖x‖ ^ 2) + ∑' M : ℕ, ENNReal.ofReal ((2 + M) ^ a * T M)) := by
  have hsq : ∀ y : ConfigL2 𝔼 κ, ENNReal.ofReal (‖y‖ ^ 2) = ∑' k, ENNReal.ofReal (‖y k‖ ^ 2) :=
    fun y ↦ by
      rw [← tsum_norm_sq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (FluxTail.summable_norm_sq y)]
  -- the weight is a sum over the levels
  have hpt : ∀ k : 𝔼 → κ, ENNReal.ofReal (u (k e)) * ENNReal.ofReal (‖x k‖ ^ 2) ≤
      ENNReal.ofReal c₀ * (ENNReal.ofReal (‖x k‖ ^ 2) + ∑' M : ℕ, ENNReal.ofReal ((2 + M) ^ a) *
        ENNReal.ofReal (‖cut {k : 𝔼 → κ | M < f (k e)} x k‖ ^ 2)) := fun k ↦ by
    have h1 : ENNReal.ofReal ((1 + f (k e)) ^ a) * ENNReal.ofReal (‖x k‖ ^ 2) ≤
        ENNReal.ofReal (‖x k‖ ^ 2) + ∑' M : ℕ, ENNReal.ofReal ((2 + M) ^ a) *
          ENNReal.ofReal (‖cut {k : 𝔼 → κ | M < f (k e)} x k‖ ^ 2) := by
      rcases hf : f (k e) with _ | m
      · simp
      · refine le_trans ?_ (le_trans (le_tsum _ m) le_add_self)
        rw [cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | m < f (k e)} by
          change m < f (k e)
          omega)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
        push_cast
        ring
    calc _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal ((1 + f (k e)) ^ a) *
          ENNReal.ofReal (‖x k‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul hc₀]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hu _)) _
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_right h1 _
  simp only [potentialEnergy, ENNReal.ofReal_mul' (sq_nonneg _)]
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_add, ← hsq, tsum_comm]
  refine mul_le_mul_right (add_le_add le_rfl (tsum_le_tsum fun M ↦ ?_)) _
  rw [ENNReal.tsum_mul_left, ← hsq, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hT M) (by positivity))

end LocalCutoff

end LGT

end
