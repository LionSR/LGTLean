/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.AmplificationStatement
import LGTLean.States.AreaLawInterface
import LGTLean.States.CollarScales

/-!
# The time and the radius of the amplification, for data that grow with the scale

`LGT.AreaLawInterface.AmplificationAt` has three conditions on the running time `t` and the radius
`r`. In TNLean they are met by `t = (6/g) (I + n^{3/5} + K log n)` and a radius of order
`(t + K log n)^{1/α}`, with a constant that depends on the number of constraints at a site, and with
`α = p / (p + 1)`, `p = 10⁶`. If this number and the logarithm of the number of states of a site
are bounded by a power of `log n` only, so is the constant of the radius. **With `p = 2 · 10⁶` in
place of `10⁶` the logarithms are absorbed** and the radius is at most `n^ρ` with the exponent `ρ`
of TNLean (`LGT.AreaLawInterface.exists_time_radius`). The tail of the spectrum at a cut with `8 n`
edges is smaller than the power of `n` that is asked for
(`LGT.AreaLawInterface.eventually_tail_le`).

These are statements about numbers.

## Main results

* `LGT.AreaLawInterface.exists_time_radius` — **the time and the radius**.
* `LGT.AreaLawInterface.eventually_tail_le` — the tail at a cut.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 10.2, as formalized in TNLean. The manuscript was not consulted for this file; the
  number is that recorded in TNLean.
-/

open Filter TNLean.PEPS.AreaLaw LGT.BootstrapScales LGT.CollarScales
open scoped Topology

noncomputable section

namespace LGT

namespace AreaLawInterface

/-- The power `p = 2 · 10⁶` of the constraints that are used in the amplification. -/
def constraintPower : ℕ := 2000000

/-- The exponent `α = p / (p + 1)` of the tails of these constraints. -/
def constraintExponent : ℝ := SpectralFilter.kernelExponent constraintPower

theorem constraintExponent_eq : constraintExponent = 2000000 / 2000001 := by
  rw [constraintExponent, SpectralFilter.kernelExponent, constraintPower]
  norm_num

/-- The exponent of the radius for these constraints is smaller than that of TNLean. -/
theorem radiusExponent_gap : (1 - (Exponents.amplificationEpsilon : ℝ)) / constraintExponent <
    (Exponents.radiusExponent : ℝ) := by
  rw [constraintExponent_eq]
  norm_num [Exponents.radiusExponent, Exponents.alpha, Exponents.amplificationPower,
    Exponents.amplificationEpsilon]

/-- **The time and the radius of the amplification.** Let the numbers `μ_n`, `ν_n ≥ 0` be bounded by
a power of `log n`. For `n` large, for every `I` with `0 ≤ I ≤ C₀ n^{1-ε}` and every `S ≤ 10 n²`,
there are `t ≥ 0` and `r ≤ n^ρ` that satisfy the three conditions of
`LGT.AreaLawInterface.AmplificationAt` for `w = n^{3/5}` and the power `M`. -/
theorem exists_time_radius {g c A v₁ γ C₀ : ℝ} (hg : 0 < g) (hc : 0 < c) (hA : 0 ≤ A) (hv₁ : 0 ≤ v₁)
    (hγ : 0 < γ) (hC₀ : 0 ≤ C₀) {μ ν : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μ n) (hν0 : ∀ n, 0 ≤ ν n)
    (hμ : PolyLog atTop (fun n : ℕ ↦ n) μ) (hν : PolyLog atTop (fun n : ℕ ↦ n) ν) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ I : ℝ, 0 ≤ I →
      I ≤ C₀ * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) → ∀ S : ℕ, S ≤ 10 * n ^ 2 →
      ∃ (t : ℝ) (r : ℕ), 0 ≤ t ∧ (r : ℝ) ≤ (n : ℝ) ^ (Exponents.radiusExponent : ℝ) ∧
        let M₀ := Real.exp ((I + 3 * (n : ℝ) ^ ((3 : ℝ) / 5)) / 2)
        M₀ ^ 2 * Real.exp (-(g * t)) ≤ ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ ∧
        A * ν n * t * S * M₀ * Real.exp ((v₁ * μ n + 1) * t - γ * (r : ℝ) ^ constraintExponent) ≤
          ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ ∧
        A * μ n * t * S * (1 + (r : ℝ)) ^ 2 * M₀ *
          Real.exp (-(c / 2 * (r : ℝ) ^ constraintExponent)) ≤
            ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ := by
  have hα : 0 < constraintExponent := by rw [constraintExponent_eq]; norm_num
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  set K := 4 * (M + 2) with hK
  set c' := min (c / 2) γ with hc'
  have hc'0 : 0 < c' := lt_min (half_pos hc) hγ
  let v : ℕ → ℝ := fun n ↦ v₁ * μ n + 1
  have hv : PolyLog atTop (fun n : ℕ ↦ n) v := ((PolyLog.const hN v₁).mul hμ).add hN (.const hN 1)
  have hv0 (n) : 0 ≤ v n := by have := mul_nonneg hv₁ (hμ0 n); simp only [v]; linarith
  have hAμν : PolyLog atTop (fun n : ℕ ↦ n) fun n ↦ A * (ν n + μ n) :=
    (PolyLog.const hN A).mul (hν.add hN hμ)
  have hgap := sub_pos.2 radiusExponent_gap
  filter_upwards [goodRealizationThreshold_le hN hAμν 10 c' constraintExponent,
    (polyLog_amplificationRadiusCoefficient hN hv g c' C₀ (Exponents.amplificationEpsilon : ℝ)
      hα.le K).eventually_le_rpow hN hgap, eventually_ge_atTop 2]
    with n h1 h2 hn2 I hI0 hI S hS
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set w := (n : ℝ) ^ ((3 : ℝ) / 5)
  have hw : 0 ≤ w := by positivity
  have hAn : 0 ≤ A * (ν n + μ n) := mul_nonneg hA (add_nonneg (hν0 n) (hμ0 n))
  have hC' : 0 ≤ amplificationRadiusConstant g (v n) c' := by
    have := hv0 n
    unfold amplificationRadiusConstant
    positivity
  have ht0 : 0 ≤ amplificationTime g I w K n := by
    have := Real.log_natCast_nonneg n
    unfold amplificationTime
    positivity
  obtain ⟨b1, b2, b3⟩ := amplification_scale_bounds_of_threshold_le hg (hv0 n) hc'0 hAn
    (by norm_num : (0 : ℝ) ≤ 10) hα (by omega : 1 ≤ K) n h1 I w hI0 hw S (by exact_mod_cast hS)
  set t := amplificationTime g I w K n
  set r := amplificationRadius (amplificationRadiusConstant g (v n) c') constraintExponent t K n
  have hε3 : ((n : ℝ) ^ (3 * K))⁻¹ = ((n : ℝ) ^ K)⁻¹ ^ 3 := by
    rw [inv_pow, ← pow_mul, mul_comm 3 K]
  have hrα : 0 ≤ (r : ℝ) ^ constraintExponent := by positivity
  refine ⟨t, r, ht0, ?_, ?_, ?_, ?_⟩
  · -- the radius
    have h3 := amplificationRadius_le_coefficient_mul_rpow hg hC' hC₀ hα
      (by norm_num [Exponents.amplificationEpsilon])
      (by norm_num [Exponents.amplificationEpsilon]) K n (by omega) I hI0 hI
    calc (r : ℝ) ≤ _ := h3
      _ ≤ (n : ℝ) ^ ((Exponents.radiusExponent : ℝ) -
            (1 - (Exponents.amplificationEpsilon : ℝ)) / constraintExponent) *
          (n : ℝ) ^ ((1 - (Exponents.amplificationEpsilon : ℝ)) / constraintExponent) := by
          gcongr
          exact (le_abs_self _).trans h2
      _ = _ := by rw [← Real.rpow_add hn0, sub_add_cancel]
  · rw [hε3]
    refine b1.trans (pow_le_pow_of_le_one (by positivity) ?_ (by norm_num))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
  · rw [hε3]
    refine le_trans ?_ b2
    have h4 : A * ν n ≤ A * (ν n + μ n) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hμ0 n)) hA
    gcongr
    exact min_le_right _ _
  · rw [hε3]
    refine le_trans ?_ b3
    have h4 : A * μ n ≤ A * (ν n + μ n) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hν0 n)) hA
    gcongr
    exact min_le_left _ _

/-- **The tail at a cut** with at most `8 n` edges, for the width `n^{3/5}`, a ratio `ϑ` of the norm
of the terms and of the gap, and a bound `λ_n` of the logarithm of the number of states of a site
that is bounded by a power of `log n`, is at most `n^{-s}` for `n` large. -/
theorem eventually_tail_le {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {lam : ℕ → ℝ} (hlam0 : ∀ n, 0 ≤ lam n)
    (hlam : PolyLog atTop (fun n : ℕ ↦ n) lam) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, b ≤ 8 * n →
      2 * Real.exp (Real.exp 1 / 2) * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 5) /
        (32 * √((1 + ϑ) * (1 + 216 * b * (1 + 4 * lam n) ^ 2))))) ≤ ((n : ℝ) ^ s)⁻¹ := by
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  have hP : PolyLog atTop (fun n : ℕ ↦ n) fun n ↦ 1 + 1728 * (1 + 4 * lam n) ^ 2 :=
    (PolyLog.const hN 1).add hN ((PolyLog.const hN 1728).mul
      (((PolyLog.const hN 1).add hN ((PolyLog.const hN 4).mul hlam)).pow hN 2))
  filter_upwards [typicalFailureThreshold_le hN hP ϑ s, eventually_ge_atTop 1] with n hn hn1 b hb
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set Y := (1 + ϑ) * (1 + 1728 * (1 + 4 * lam n) ^ 2) with hY
  have hY0 : 0 < Y := by positivity
  have h1 := Real.mul_exp_neg_le_rpow_neg_of_ceil_stretchedExpThreshold_le
    (by positivity : 0 ≤ 2 * Real.exp (Real.exp 1 / 2))
    (by positivity : 0 < (32 * √Y)⁻¹) (by norm_num : (0 : ℝ) < 1 / 10) hn
  rw [Real.rpow_neg hn0.le, Real.rpow_natCast] at h1
  refine le_trans ?_ h1
  have h2 : (1 + ϑ) * (1 + 216 * b * (1 + 4 * lam n) ^ 2) ≤ Y * n := by
    have hb' : (b : ℝ) ≤ 8 * n := by exact_mod_cast hb
    have h3 : 1 + 216 * (b : ℝ) * (1 + 4 * lam n) ^ 2 ≤
        (1 + 1728 * (1 + 4 * lam n) ^ 2) * n := by
      nlinarith [mul_le_mul_of_nonneg_right hb' (sq_nonneg (1 + 4 * lam n))]
    calc _ ≤ (1 + ϑ) * ((1 + 1728 * (1 + 4 * lam n) ^ 2) * n) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by rw [hY]; ring
  have h4 : √((1 + ϑ) * (1 + 216 * b * (1 + 4 * lam n) ^ 2)) ≤ √Y * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hY0.le]
    exact Real.sqrt_le_sqrt h2
  have h5 : (0 : ℝ) < √((1 + ϑ) * (1 + 216 * b * (1 + 4 * lam n) ^ 2)) :=
    Real.sqrt_pos.2 (by positivity)
  have h6 : (32 * √Y)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) /
      (32 * √((1 + ϑ) * (1 + 216 * b * (1 + 4 * lam n) ^ 2))) := by
    rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc (n : ℝ) ^ ((1 : ℝ) / 10) * (32 * √((1 + ϑ) * (1 + 216 * b * (1 + 4 * lam n) ^ 2)))
        ≤ (n : ℝ) ^ ((1 : ℝ) / 10) * (32 * (√Y * (n : ℝ) ^ ((1 : ℝ) / 2))) := by gcongr
      _ = ((n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 2)) * (32 * √Y) := by ring
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  gcongr

end AreaLawInterface

end LGT
