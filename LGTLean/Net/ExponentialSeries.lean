/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Analyticity of sums of exponentials of linear forms

Let `E` be a complex normed space, `L i : E → ℂ` continuous linear forms and `s i ∈ ℂ`, for `i` in
any index set. If at a point `x` the exponential moment `∑ i, |e^{L i x} s i| e^{r ‖L i‖}` is finite
for some `r > 0`, then `y ↦ ∑ i, e^{L i y} s i` is analytic at `x` as a function of all variables
jointly.

The function is a sum of power series in `y - x`, and the hypothesis says that the norms of their
multilinear coefficients, weighted with `r^n`, are summable over `i` and `n`. The coefficients can
then be added, and the sum is again a convergent power series.

## Main results

* `ManyBody.analyticAt_of_summable_series`: a sum of power series with summable coefficients.
* `ManyBody.analyticAt_tsum_exp_linear`: a sum of exponentials of linear forms.
-/

open NormedSpace ContinuousMultilinearMap Finset

noncomputable section

namespace ManyBody

open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}

private def evaluation (n : ℕ) (y : E) : (E [×n] → L[ℂ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f fun _ ↦ y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (‖y‖ ^ n) (fun f ↦ by
      simpa [mul_comm] using f.le_opNorm (fun _ ↦ y))

/-- Let `p i` be formal power series with `∑ i, ∑ n, ‖p i n‖ r^n < ∞` for some `r > 0`, and let
`f (x + y) = ∑ i, ∑ n, p i n (y, …, y)` for `‖y‖ < r`. Then `f` is analytic at `x`. -/
theorem analyticAt_of_summable_series (f : E → ℂ) (x : E)
    (p : ι → FormalMultilinearSeries ℂ E ℂ) {r : ℝ≥0} (hr : 0 < r)
    (hs : Summable fun a : ι × ℕ ↦ ‖p a.1 a.2‖ * (r : ℝ) ^ a.2)
    (hf : ∀ y, ‖y‖ < r → f (x + y) = ∑' i, ∑' n : ℕ, p i n (fun _ ↦ y)) :
    AnalyticAt ℂ f x := by
  let P : FormalMultilinearSeries ℂ E ℂ := fun n ↦ ∑' i, p i n
  have h (n : ℕ) : Summable (fun i ↦ ‖p i n‖) := by
    refine ((hs.prod_symm.prod_factor n).mul_right ((r : ℝ) ^ n)⁻¹).congr fun i ↦ ?_
    exact mul_inv_cancel_right₀ (by positivity) _
  refine ⟨P, (r : ℝ≥0∞), P.le_radius_of_summable ?_, by positivity, ?_⟩
  · refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs.prod_symm.prod
    exact (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (h n)) (by positivity)).trans_eq
      ((h n).tsum_mul_right _).symm
  · intro y hy
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
    have h1 : Summable (Function.uncurry fun i n ↦ p i n fun _ ↦ y) := by
      refine Summable.of_norm_bounded hs (fun ⟨i, n⟩ ↦ ?_)
      change ‖p i n (fun _ ↦ y)‖ ≤ ‖p i n‖ * (r : ℝ) ^ n
      simpa only [prod_const, card_univ, Fintype.card_fin] using
        (p i n).le_opNorm_mul_prod_of_le (m := fun _ ↦ y) (b := fun _ ↦ (r : ℝ))
          (fun _ ↦ hy.le)
    have h2 (n : ℕ) : P n (fun _ ↦ y) = ∑' i, p i n (fun _ ↦ y) :=
      (evaluation n y).map_tsum (h n).of_norm
    simp_rw [hf y hy, h2]
    exact h1.tsum_comm ▸ h1.prod_symm.prod.hasSum

/-- **Laplace transforms of discrete measures.** If `∑ i, |e^{L i x} s i| e^{r ‖L i‖} < ∞` for some
`r > 0`, then `y ↦ ∑ i, e^{L i y} s i` is analytic at `x`. -/
theorem analyticAt_tsum_exp_linear (L : ι → E →L[ℂ] ℂ) (s : ι → ℂ) (x : E)
    {r : ℝ} (hr : 0 < r)
    (h : Summable fun i ↦ ‖Complex.exp (L i x) * s i‖ * Real.exp (r * ‖L i‖)) :
    AnalyticAt ℂ (fun y ↦ ∑' i, Complex.exp (L i y) * s i) x := by
  let b (i) := Complex.exp (L i x) * s i
  let p (i) : FormalMultilinearSeries ℂ E ℂ := fun n ↦
    b i • (expSeries ℂ ℂ).compContinuousLinearMap (L i) n
  have hp (i) (n : ℕ) : ‖p i n‖ * r ^ n ≤ ‖b i‖ * ((r * ‖L i‖) ^ n / n.factorial) := by
    simp only [p, norm_smul]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((expSeries ℂ ℂ).norm_compContinuousLinearMap_le _ _) (norm_nonneg _)) (by positivity))
      (le_of_eq ?_)
    rw [expSeries, norm_smul, norm_mkPiAlgebraFin, norm_inv, Complex.norm_natCast]
    ring
  refine analyticAt_of_summable_series _ _ p (r := ⟨r, hr.le⟩) hr ?_ (fun y _ ↦ ?_)
  · let g (a : ι × ℕ) := ‖b a.1‖ * ((r * ‖L a.1‖) ^ a.2 / a.2.factorial)
    have hg (i : ι) : HasSum (fun n ↦ g (i, n)) (‖b i‖ * Real.exp (r * ‖L i‖)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (expSeries_div_hasSum_exp (r * ‖L i‖)).mul_left ‖b i‖
    refine Summable.of_nonneg_of_le (f := g)
      (fun a ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (fun a ↦ hp a.1 a.2)
      ((summable_prod_of_nonneg (fun a ↦ by unfold g; positivity)).mpr ⟨fun i ↦ (hg i).summable,
        h.congr fun i ↦ (hg i).tsum_eq.symm⟩)
  · refine tsum_congr fun i ↦ ?_
    have he : HasSum (fun n ↦ p i n (fun _ ↦ y)) (b i * Complex.exp (L i y)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact (expSeries_hasSum_exp (𝕂 := ℂ) (L i y)).mul_left (b i)
    rw [he.tsum_eq, map_add, Complex.exp_add]
    unfold b
    ring

end ManyBody

end
