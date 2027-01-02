/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.State
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A state with a gap is pure

Let `τ_t` be a strongly continuous one-parameter family of isometries of a C*-algebra that commute
with the star, and let `ω` be a state with a gap `m > 0` in the sense of `ManyBody.HasGap`.

* `ManyBody.HasGap.mem_extremePoints`: **then `ω` is pure: it is an extreme point of the set of all
  states.**
* `ManyBody.IsState.norm_apply_sq_le`: `|ω(D)|² ≤ ω(D* D)`.
* `ManyBody.exists_integrable_fourier`: a smooth function with compact support is the Fourier
  transform of an integrable function.

*Proof.* Let `ρ` be integrable with `∫ ρ = 1`, concentrated near zero, and with a Fourier transform
of compact support. Then `∫ ρ(t) τ_t(X) dt` is close to `X`. Write `ρ = f + g`, where the transform
of `f` vanishes on `[m, ∞)` and that of `g` on `(-∞, 0]`. In the representation of `ω` with the
vector `Ω`, `F = ∫ f(t) τ_t(X) dt` and `G = ∫ g(t) τ_t(X) dt` have
`F Ω = ω(X) Ω` and `G* Ω = 0`, because of the gap. So `|F - ω(X)|²` and `|G*|²` have the mean zero
in `ω`, and hence in every state `ω'` with `t ω' ≤ ω`, `t > 0`. Therefore
`ω'(F + G) = ω(X)`, and in the limit `ω'(X) = ω(X)`.

That a ground state is pure if the vector of the state is the only invariant one is standard. The
argument here does not use the representation of the state.
-/

open Filter Topology MeasureTheory FourierTransform
open scoped ComplexOrder ComplexConjugate

noncomputable section

namespace ManyBody

/-! ### Filters -/

/-- **A smooth function with compact support is the Fourier transform of an integrable
function.** -/
theorem exists_integrable_fourier {h : ℝ → ℂ} (hc : HasCompactSupport h)
    (hs : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∃ f : ℝ → ℂ, Integrable f ∧
      ∀ a : ℝ, ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = h a := by
  set φ : SchwartzMap ℝ ℂ := hc.toSchwartzMap hs with hφ
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun t ↦ ((2 * Real.pi)⁻¹ : ℝ) * (𝓕 φ) ((2 * Real.pi)⁻¹ * t),
    ((𝓕 φ).integrable.comp_mul_left' (inv_ne_zero hpi)).const_mul _, fun a ↦ ?_⟩
  have h1 : (𝓕⁻ (𝓕 φ)) a = h a := by
    rw [FourierTransform.fourierInv_fourier_eq]
    rfl
  have h2 := Measure.integral_comp_mul_left (fun s : ℝ ↦ (𝓕 φ) s *
    Complex.exp (((2 * Real.pi * s * a : ℝ) : ℂ) * Complex.I)) (2 * Real.pi)⁻¹
  rw [inv_inv, abs_of_pos (by positivity)] at h2
  rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have h3 : ∫ v : ℝ, Complex.exp (((2 * Real.pi * inner ℝ v a : ℝ) : ℂ) * Complex.I) • (𝓕 φ) v =
      ∫ s : ℝ, (𝓕 φ) s * Complex.exp (((2 * Real.pi * s * a : ℝ) : ℂ) * Complex.I) := by
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm, show 2 * Real.pi * (a * s) = 2 * Real.pi * s * a by ring]
  rw [h3]
  have h4 : ∫ s : ℝ, (𝓕 φ) s * Complex.exp (((2 * Real.pi * s * a : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi) • ∫ s : ℝ, (𝓕 φ) s *
        Complex.exp (((2 * Real.pi * s * a : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpi,
      Complex.ofReal_one, one_mul]
  rw [h4, ← h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  beta_reduce
  rw [mul_assoc, show 2 * Real.pi * ((2 * Real.pi)⁻¹ * t) * a = t * a by field_simp]

/-- **The two filters.** For `m > 0` there are integrable functions `ρ` and `f_n`, `g_n` with
`f_n(t) + g_n(t) = (n + 1) ρ((n + 1) t)`, `∫ ρ = 1`, such that the transform of `f_n` is one at zero
and vanishes on `[m, ∞)`, and that of `g_n` vanishes on `(-∞, 0]`. -/
theorem exists_filters {m : ℝ} (hm : 0 < m) :
    ∃ (ρ : ℝ → ℂ) (f g : ℕ → ℝ → ℂ), Integrable ρ ∧ ∫ t, ρ t = 1 ∧ (∀ n, Integrable (f n)) ∧
      (∀ n, Integrable (g n)) ∧ (∀ n t, f n t + g n t = ((n + 1 : ℝ) : ℂ) * ρ ((n + 1) * t)) ∧
      (∀ n, ∫ t, f n t = 1) ∧
      (∀ n a, m ≤ a → ∫ t, f n t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0) ∧
      ∀ n a, a ≤ 0 → ∫ t, g n t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0 := by
  set φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hφ
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [hφ])
  obtain ⟨ρ, hρ, hρt⟩ := exists_integrable_fourier (h := fun a ↦ ((φ a : ℝ) : ℂ))
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have h1 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n ↦ by positivity
  have h2 : ∀ n : ℕ, ∃ f : ℝ → ℂ, Integrable f ∧ ∀ a : ℝ,
      ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) =
        ((φ ((n + 1 : ℝ)⁻¹ * a) * Real.smoothTransition (1 - a / m) : ℝ) : ℂ) := fun n ↦ by
    refine exists_integrable_fourier (h := fun a ↦
      ((φ ((n + 1 : ℝ)⁻¹ * a) * Real.smoothTransition (1 - a / m) : ℝ) : ℂ)) ?_ ?_
    · refine HasCompactSupport.comp_left (g := fun x : ℝ ↦ (x : ℂ)) ?_ Complex.ofReal_zero
      exact (φ.hasCompactSupport.comp_homeomorph
        (Homeomorph.mulLeft₀ _ (inv_ne_zero (h1 n).ne'))).mul_right
    · refine Complex.ofRealCLM.contDiff.comp ((φ.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))))
  choose f hf hft using h2
  have hρn : ∀ n : ℕ, Integrable fun t ↦ ((n + 1 : ℝ) : ℂ) * ρ ((n + 1) * t) := fun n ↦
    (hρ.comp_mul_left' (h1 n).ne').const_mul _
  have hρnt : ∀ (n : ℕ) (a : ℝ), ∫ t, (((n + 1 : ℝ) : ℂ) * ρ ((n + 1) * t)) *
      Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) =
        ((φ ((n + 1 : ℝ)⁻¹ * a) : ℝ) : ℂ) := fun n a ↦ by
    have h3 := Measure.integral_comp_mul_left (fun s : ℝ ↦ ρ s *
      Complex.exp (((s * ((n + 1 : ℝ)⁻¹ * a) : ℝ) : ℂ) * Complex.I)) (n + 1 : ℝ)
    rw [hρt, abs_of_pos (inv_pos.2 (h1 n))] at h3
    have h4 : ∀ t : ℝ, (n + 1 : ℝ) * t * ((n + 1 : ℝ)⁻¹ * a) = t * a := fun t ↦ by
      have := (h1 n).ne'
      field_simp
    simp only [h4] at h3
    simp only [mul_assoc]
    rw [integral_const_mul, h3, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (h1 n).ne', Complex.ofReal_one, one_mul]
  have hexp : ∀ {k : ℝ → ℂ}, Integrable k → ∀ a : ℝ,
      Integrable fun t : ℝ ↦ k t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) := fun hk a ↦
    hk.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun t ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  refine ⟨ρ, f, fun n t ↦ ((n + 1 : ℝ) : ℂ) * ρ ((n + 1) * t) - f n t, hρ, ?_, hf,
    fun n ↦ (hρn n).sub (hf n), fun n t ↦ add_sub_cancel _ _, fun n ↦ ?_, fun n a ha ↦ ?_,
    fun n a ha ↦ ?_⟩
  · simpa [hφ0] using hρt 0
  · simpa [hφ0] using hft n 0
  · rw [hft, Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hm]; linarith),
      mul_zero, Complex.ofReal_zero]
  · simp only [sub_mul]
    rw [integral_sub (hexp (hρn n) a) (hexp (hf n) a), hρnt, hft,
      Real.smoothTransition.one_of_one_le
        (by linarith [div_nonpos_of_nonpos_of_nonneg ha hm.le]), mul_one, sub_self]

/-! ### States -/

variable {𝒬 : Type*} [NormedRing 𝒬] [NormedAlgebra ℂ 𝒬] [StarRing 𝒬] [StarModule ℂ 𝒬]
  {ω : 𝒬 →L[ℂ] ℂ}

/-- The value of a state on `(D + c)* (D + c)`. -/
theorem IsState.apply_star_add_mul (h : IsState ω) (D : 𝒬) (c : ℂ) :
    ω (star (D + c • 1) * (D + c • 1)) =
      ω (star D * D) + c * ω (star D) + conj c * ω D + conj c * c := by
  have h1 : star (D + c • 1) * (D + c • 1) =
      star D * D + c • star D + conj c • D + (conj c * c) • (1 : 𝒬) := by
    simp only [star_add, star_smul, star_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_add, smul_smul, starRingEnd_apply]
    rw [mul_comm c (star c)]
    abel
  rw [h1]
  simp only [map_add, map_smul, smul_eq_mul, h.map_one, mul_one]

/-- A state is hermitian. -/
theorem IsState.map_star (h : IsState ω) (D : 𝒬) : ω (star D) = conj (ω D) := by
  have h0 := (Complex.le_def.1 (h.nonneg D)).2
  have h1 := (Complex.le_def.1 (h.nonneg (D + (1 : ℂ) • 1))).2
  have h2 := (Complex.le_def.1 (h.nonneg (D + Complex.I • 1))).2
  rw [h.apply_star_add_mul] at h1 h2
  simp at h0 h1 h2
  apply Complex.ext
  · simp
    linarith
  · simp
    linarith

/-- **The square of the mean is at most the mean of the square.** -/
theorem IsState.norm_apply_sq_le (h : IsState ω) (D : 𝒬) :
    ‖ω D‖ ^ 2 ≤ (ω (star D * D)).re := by
  have h1 := (Complex.le_def.1 (h.nonneg (D + (-ω D) • 1))).1
  rw [h.apply_star_add_mul, h.map_star] at h1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp at h1
  linarith

/-! ### Purity -/

variable [NormedStarGroup 𝒬] [CompleteSpace 𝒬] {τ : ℝ → 𝒬 → 𝒬} {m : ℝ}

omit [StarRing 𝒬] [StarModule ℂ 𝒬] [NormedStarGroup 𝒬] in
/-- The mean of a product with a filtered operator. -/
theorem HasGap.apply_mul_integral (h : HasGap τ ω m) (hc : ∀ X, Continuous fun t ↦ τ t X)
    (hn : ∀ t X, ‖τ t X‖ ≤ ‖X‖) {f : ℝ → ℂ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, m ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0) (A X : 𝒬) :
    ω (A * ∫ t, f t • τ t X) = (∫ t, f t) * (ω A * ω X) := by
  have h1 : ∀ X, Integrable fun t ↦ f t • τ t X := fun X ↦
    hf.smul_bdd ‖X‖ (hc X).aestronglyMeasurable (.of_forall fun t ↦ hn t X)
  have h2 := h.integral_eq_zero A X hf hf0
  have h3 : ω (A * ∫ t, f t • τ t X) = ∫ t, f t * ω (A * τ t X) := by
    have h4 := (ω.comp (ContinuousLinearMap.mul ℂ 𝒬 A)).integral_comp_comm (h1 X)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', map_smul,
      smul_eq_mul] at h4
    exact h4.symm
  have h5 : Integrable fun t ↦ f t * ω (A * τ t X) := by
    refine hf.mul_bdd (c := ‖ω‖ * (‖A‖ * ‖X‖))
      (ω.continuous.comp (continuous_const.mul (hc X))).aestronglyMeasurable
      (.of_forall fun t ↦ (ω.le_opNorm _).trans ?_)
    gcongr
    exact (norm_mul_le _ _).trans (by gcongr; exact hn t X)
  simp only [mul_sub] at h2
  rw [integral_sub h5 (hf.mul_const _), integral_mul_const, sub_eq_zero] at h2
  rw [h3, h2]

/-- **A state with a gap is pure.** -/
theorem HasGap.mem_extremePoints (h : HasGap τ ω m) (hm : 0 < m) (hω : IsState ω)
    (h0 : ∀ X, τ 0 X = X) (hc : ∀ X, Continuous fun t ↦ τ t X) (hn : ∀ t X, ‖τ t X‖ ≤ ‖X‖)
    (hstar : ∀ t X, τ t (star X) = star (τ t X)) :
    ω ∈ Set.extremePoints ℝ {ρ : 𝒬 →L[ℂ] ℂ | IsState ρ} := by
  refine mem_extremePoints_iff_left.2 ⟨hω, fun ω₁ h₁ ω₂ h₂ hseg ↦ ?_⟩
  obtain ⟨t, s, ht, hs, -, hts⟩ := hseg
  have hle : ∀ D, ω (star D * D) = 0 → ω₁ D = 0 := fun D hD ↦ by
    have h3 := (Complex.le_def.1 (h₂.nonneg D)).1
    have h4 : t * (ω₁ (star D * D)).re + s * (ω₂ (star D * D)).re = 0 := by
      rw [← hts] at hD
      simpa using congrArg Complex.re hD
    have h5 := h₁.norm_apply_sq_le D
    have h6 := mul_nonneg hs.le h3
    have h7 : (ω₁ (star D * D)).re ≤ 0 := by
      by_contra h8
      linarith [mul_pos ht (not_le.1 h8)]
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (h5.trans h7) (sq_nonneg _)))
  obtain ⟨ρ, f, g, hρ, hρ1, hf, hg, hfg, hf1, hf0, hg0⟩ := exists_filters hm
  refine ContinuousLinearMap.ext fun X ↦ ?_
  have hi : ∀ {k : ℝ → ℂ}, Integrable k → ∀ X, Integrable fun t ↦ k t • τ t X := fun hk X ↦
    hk.smul_bdd ‖X‖ (hc X).aestronglyMeasurable (.of_forall fun t ↦ hn t X)
  -- the part with the energies below the gap
  have hF : ∀ n, ω₁ (∫ t, f n t • τ t X) = ω X := fun n ↦ by
    set F := ∫ t, f n t • τ t X
    have h3 := fun A ↦ h.apply_mul_integral hc hn (hf n) (hf0 n) A X
    simp only [hf1, one_mul] at h3
    have h4 : ω F = ω X := by simpa [hω.map_one] using h3 1
    have h5 := hle (F + (-ω X) • 1) (by
      rw [hω.apply_star_add_mul, h3, hω.map_star, h4]
      simp only [map_neg]
      ring)
    rw [map_add, map_smul, h₁.map_one, smul_eq_mul, mul_one] at h5
    linear_combination h5
  -- the part with positive energies
  have hG : ∀ n, ω₁ (∫ t, g n t • τ t X) = 0 := fun n ↦ by
    set G := ∫ t, g n t • τ t X with hGdef
    have h3 : star G = ∫ t, conj (g n t) • τ t (star X) := by
      have h4 := (starL' ℝ : 𝒬 ≃L[ℝ] 𝒬).toContinuousLinearMap.integral_comp_comm (hi (hg n) X)
      change _ = star G at h4
      rw [← h4]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      change star (g n t • τ t X) = _
      rw [star_smul, ← hstar]
      rfl
    have h4 : ∀ a : ℝ, 0 ≤ a →
        ∫ t, conj (g n t) * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0 := fun a ha ↦ by
      have h5 := congrArg conj (hg0 n (-a) (by linarith))
      rw [← integral_conj, map_zero] at h5
      rw [← h5]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      congr 2
      push_cast
      ring
    have h6 : ∫ t, conj (g n t) = 0 := by simpa using h4 0 le_rfl
    have h7 := h.apply_mul_integral hc hn (f := fun t ↦ conj (g n t))
      ((Complex.conjLIE.integrable_comp_iff).2 (hg n)) (fun a ha ↦ h4 a (hm.le.trans ha)) G (star X)
    rw [← h3, h6, zero_mul] at h7
    have h8 := hle (star G) (by rwa [star_star])
    rw [h₁.map_star, map_eq_zero] at h8
    exact h8
  -- their sum is near the operator
  have hsum : ∀ n : ℕ, (∫ t, f n t • τ t X) + ∫ t, g n t • τ t X =
      ∫ u, ρ u • τ ((n + 1 : ℝ)⁻¹ * u) X := fun n ↦ by
    have h1 : (0 : ℝ) < n + 1 := by positivity
    rw [← integral_add (hi (hf n) X) (hi (hg n) X)]
    have h3 := Measure.integral_comp_mul_left (fun u ↦ ρ u • τ ((n + 1 : ℝ)⁻¹ * u) X) (n + 1 : ℝ)
    rw [abs_of_pos (inv_pos.2 h1)] at h3
    simp only [inv_mul_cancel_left₀ h1.ne'] at h3
    have h4 : ∀ t, f n t • τ t X + g n t • τ t X =
        ((n + 1 : ℝ) : ℂ) • ρ ((n + 1) * t) • τ t X := fun t ↦ by rw [← add_smul, hfg, mul_smul]
    simp only [h4]
    rw [integral_smul, h3, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ h1.ne', Complex.ofReal_one, one_smul]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ u, ρ u • τ ((n + 1 : ℝ)⁻¹ * u) X) atTop (𝓝 X) := by
    have h3 := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun (n : ℕ) u ↦ ρ u • τ ((n + 1 : ℝ)⁻¹ * u) X) (f := fun u ↦ ρ u • X)
      (fun u ↦ ‖ρ u‖ * ‖X‖) (fun n ↦ hρ.aestronglyMeasurable.smul
        ((hc X).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (hρ.norm.mul_const _) (fun n ↦ ae_of_all _ fun u ↦ by
        rw [norm_smul]
        gcongr
        exact hn _ X) (ae_of_all _ fun u ↦ by
        refine Tendsto.const_smul ?_ _
        have h5 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * u) atTop (𝓝 0) := by
          have h6 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const u
          simpa using h6
        have h7 := ((hc X).tendsto 0).comp h5
        rwa [h0] at h7)
    rwa [integral_smul_const, hρ1, one_smul] at h3
  refine tendsto_nhds_unique ((ω₁.continuous.tendsto X).comp hlim)
    (tendsto_const_nhds.congr fun n ↦ ?_)
  rw [Function.comp_apply, ← hsum, map_add, hF, hG, add_zero]

end ManyBody

end
