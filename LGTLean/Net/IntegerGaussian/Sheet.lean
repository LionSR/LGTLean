/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Observation

/-!
# The ratio of a displaced and a centred Gaussian sum with a positive multiplier

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite, and
`offset A f k = exp (-π (k-f)·A(k-f))` for `k ∈ ℤ^ι`. Let `w_k ≥ 0`, with `w_0 > 0`, be the
Fourier coefficients `∫ exp (2πi k·x) dμ(x)` of a finite measure `μ` on the torus `(ℝ/ℤ)^ι`. Some
of the `w_k` may vanish. We prove for every real vector `f`

`(∑_k offset A f k · w_k) / (∑_k offset A 0 k · w_k) ≤ affinity (wrapped A⁻¹) (2f)`.

The right side does not depend on `w`. Here `wrapped B` is the density of the real Gaussian with
covariance `B/(2π)` taken modulo `ℤ^ι`, and `affinity p y = ∫ p(x)^{1/2} p(x + y)^{1/2} dx`. The
proof integrates the bound `ManyBody.IntegerGaussian.mode_affinity` for a single character against
`μ`.

The affinity is bounded in terms of the common mass of the two densities:

`affinity (wrapped A) y² ≤ 2 ∫ min (wrapped A (x)) (wrapped A (x + y)) dx`.

For the Gaussian sums with a single Fourier character in compact electrodynamics see
arXiv:2006.10038v2, lines 229–233 and 275–278. Here the sum runs over the full integer lattice,
and the bound on the ratio requires nonnegative coefficients.

## Main results

* `ManyBody.IntegerGaussian.sheet_affinity`: the bound on the ratio.
* `ManyBody.IntegerGaussian.wrapped_affinity_sq`: the bound on the affinity.
-/

open MeasureTheory UnitAddTorus Matrix ManyBody.GaussianSum
open scoped Real ComplexConjugate

noncomputable section
namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

variable {w : (ι → ℤ) → ℝ} {μ : Measure (UnitAddTorus ι)} [IsFiniteMeasure μ]

/-- If `w_k = ∫ exp (2πi k·x) dμ(x)`, the series `∑_k offset A f k · w_k` converges to the
integral against `μ` of the Fourier series with coefficients `offset A f k`. -/
theorem hasSum_multiplier (hA : A.PosDef) (f : ι → ℝ)
    (hw : ∀ k, (∫ x, mFourier k x ∂μ) = (w k : ℂ)) :
    HasSum (fun k ↦ ↑(offset A f k * w k))
      (∫ x, amplitude (fun k ↦ (offset A f k : ℂ)) x ∂μ) := by
  let F : (ι → ℤ) → UnitAddTorus ι → ℂ :=
    fun k x ↦ (offset A f k : ℂ) * mFourier k x
  have hF (k) : Integrable (F k) μ := by
    exact (continuous_const.mul (mFourier k).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (k) : (∫ x, ‖F k x‖ ∂μ) = μ.real Set.univ * offset A f k := by
    simp only [F, norm_mul, char_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (offset_pos _ _ _), integral_const, smul_eq_mul]
  have hs : Summable fun k ↦ ∫ x, ‖F k x‖ ∂μ := by
    simp_rw [he]
    exact (summable_offset hA _).mul_left _
  have ht := hasSum_integral_of_summable_integral_norm hF hs
  simp only [F, integral_const_mul, hw, ← Complex.ofReal_mul] at ht
  simp_rw [amplitude_apply (Complex.summable_ofReal.mpr (summable_offset hA f))]
  exact ht

/-- The integral against `μ` of the Fourier series with coefficients `offset A f k` is
`∑_k offset A f k · w_k`. -/
theorem integral_multiplier (hA : A.PosDef) (f : ι → ℝ)
    (hw : ∀ k, (∫ x, mFourier k x ∂μ) = (w k : ℂ)) :
    (∫ x, amplitude (fun k ↦ (offset A f k : ℂ)) x ∂μ) =
      ↑(∑' k, offset A f k * w k) := by
  rw [Complex.ofReal_tsum]
  exact (hasSum_multiplier hA f hw).tsum_eq.symm

/-- Let `w_k ≥ 0` be the Fourier coefficients of a finite measure on the torus, with `w_0 > 0`.
For every real displacement `f`,
`(∑_k offset A f k · w_k) / (∑_k wt A k · w_k) ≤ affinity (wrapped A⁻¹) (2f)`. -/
theorem sheet_affinity [DecidableEq ι] (hA : A.PosDef) (f : ι → ℝ)
    (hw : ∀ k, (∫ x, mFourier k x ∂μ) = (w k : ℂ))
    (hw₀ : 0 < w 0) (hw₁ : ∀ k, 0 ≤ w k) :
    (∑' k, offset A f k * w k) / (∑' k, wt A k * w k) ≤
       affinity (wrapped A⁻¹) (reduce f + reduce f) := by
  let b := affinity (wrapped A⁻¹) (reduce f + reduce f)
  let a := fun g : ι → ℝ ↦ amplitude (fun k ↦ (offset A g k : ℂ))
  have hs : Summable (fun k ↦ wt A k * w k) := by
    have h := (hasSum_multiplier hA 0 hw).summable
    simpa only [offset_zero, Complex.summable_ofReal] using h
  have hp := hs.tsum_pos (fun k ↦ mul_nonneg (wt_pos A k).le (hw₁ k)) 0
    (mul_pos (wt_pos A 0) hw₀)
  have he (x : UnitAddTorus ι) : ‖a f x‖ ≤ (a 0 x).re * b := by
    obtain ⟨α, rfl⟩ := reduce_surjective x
    dsimp only [a]
    rw [amplitude_apply (Complex.summable_ofReal.mpr (summable_offset hA _)),
        offset_zero, amplitude_apply (Complex.summable_ofReal.mpr (summable_wt hA))]
    exact mode_affinity hA f α
  have hi (g) : Integrable (a g) μ :=
    (a g).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := (norm_integral_le_integral_norm (a f)).trans <|
    integral_mono (hi f).norm ((hi 0).re.mul_const b) he
  rw [integral_mul_const] at h
  have h₀ : (∫ x, (a 0 x).re ∂μ) = ∑' k, wt A k * w k := by
    have hu := integral_re (hi 0)
    simp only [RCLike.re_to_complex] at hu
    rw [hu, show (∫ x, a 0 x ∂μ) = _ from integral_multiplier hA 0 hw,
      Complex.ofReal_re, offset_zero]
  simp only [RCLike.re_to_complex] at h
  rw [h₀, show (∫ x, a f x ∂μ) = _ from integral_multiplier hA f hw,
    Complex.norm_real, Real.norm_eq_abs, mul_comm _ b] at h
  exact (div_le_iff₀ hp).mpr ((le_abs_self _).trans h)

/-- The density `wrapped A` has integral one over the torus. -/
theorem integral_wrapped (hA : A.PosDef) :
    (∫ x, wrapped A x ∂torusMeasure ι) = 1 := by
  have hc := pairing_amplitude_char (Complex.summable_ofReal.mpr (summable_wt hA)) 0
  have hw : wt A 0 = 1 := by
    rw [wt, show embed (0 : ι → ℤ) = 0 by ext i; simp [embed]]
    simp
  rw [pairing_apply, mFourier_zero, hw] at hc
  simpa only [wrapped_real hA, one_apply, map_one, mul_one, integral_complex_ofReal,
    Complex.ofReal_inj] using hc

private theorem min_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    t * (√a * √b) ≤ min a b + (t ^ 2 / 4) * (a + b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (2 * √a - t * √b), Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (sq_nonneg t) ha, congrArg (fun u ↦ t ^ 2 * u) (Real.sq_sqrt hb)]
  · rw [min_eq_right h]
    nlinarith [sq_nonneg (2 * √b - t * √a), Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (sq_nonneg t) hb, congrArg (fun u ↦ t ^ 2 * u) (Real.sq_sqrt ha)]

/-- The square of the affinity of `wrapped A` and its translate by `y` is at most twice the
integral of their minimum. -/
theorem wrapped_affinity_sq (hA : A.PosDef) (y : UnitAddTorus ι) :
    affinity (wrapped A) y ^ 2 ≤
      2 * ∫ x, min (wrapped A x) (wrapped A (x + y)) ∂torusMeasure ι := by
  let p := wrapped A
  let t := affinity p y
  have hp : Continuous p := wrapped_continuous A
  have hi {f : UnitAddTorus ι → ℝ} (hf : Continuous f) : Integrable f (torusMeasure ι) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (x : UnitAddTorus ι) : t * (√(p x) * √(p (x + y))) ≤
      min (p x) (p (x + y)) + t ^ 2 / 4 * (p x + p (x + y)) :=
    min_young (wrapped_pos hA _).le (wrapped_pos hA _).le _
  have h := integral_mono (hi (by fun_prop)) (hi (by fun_prop)) he
  have h₀ : (∫ x, p x ∂torusMeasure ι) = 1 := integral_wrapped hA
  rw [integral_const_mul, integral_add, integral_const_mul, integral_add,
    integral_add_right_eq_self, h₀] at h
  · change t * t ≤ _ at h
    change t ^ 2 ≤ 2 * ∫ x, min (p x) (p (x + y)) ∂torusMeasure ι
    linarith
  all_goals exact hi (by fun_prop)

end ManyBody.IntegerGaussian
