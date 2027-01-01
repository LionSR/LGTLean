/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CircleGinibre
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Models of angles: the means are monotone in the couplings and in the times of heat kernels

Let `Γ` be a compact commutative group in which every element is a square, `w` an admissible weight
and `f` an admissible function of Ginibre's inequality (`LGTLean/Net/Ginibre.lean`).

* The mean of `f` increases if `w` is multiplied by `e^{δ cos χ(x)}`, `δ ≥ 0`, with a character `χ`
  (`LGT.integral_mul_le_of_cos`).
* The mean of `f` with a weight `w Π_i p_{s_i}(χ_i(x))` increases if the times `s_i > 0` of the heat
  kernels of the circle decrease (`LGT.integral_mul_le_of_heat`).

*Proof of the second item.* `p_{s+δ}(z) = ∫ p_s(z ū) p_δ(u) du`, so the weight with the time `s + δ`
is a mean over a new angle `u`. The factor `p_ε(u)` is admissible, so it increases the mean of `f`,
and for `ε → 0` it concentrates `u` at one, where the time is `s`
(`LGT.tendsto_integral_circleHeat`).

This file mentions no gauge theory; it belongs in QICLean.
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
    have h2 := (Real.continuous_exp.tendsto 0).comp h1
    rw [Real.exp_zero] at h2
    exact h2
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

/-! ### Models of angles -/

section Model

variable {Γ : Type*} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] {μ : Measure Γ} [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ] {I P : Type*} [Fintype I] [Fintype P]

omit [SecondCountableTopology Γ] [IsTopologicalGroup Γ] [CommGroup Γ] [BorelSpace Γ]
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ] in
theorem integrable_of_continuous [BorelSpace Γ] [IsFiniteMeasure μ] {f : Γ → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **The means increase with the couplings of cosines.** -/
theorem integral_mul_le_of_cos (hsq : ∀ z : Γ, ∃ w, w * w = z) {w f : Γ → ℝ} (hwc : Continuous w)
    (hw : IsGinibreWeight w) (hfc : Continuous f) (hf : IsGinibreFun f) (Y : P → Γ →* Circle)
    (hY : ∀ p, Continuous (Y p)) {δ : P → ℝ} (hδ : ∀ p, 0 ≤ δ p) :
    (∫ x, f x * w x ∂μ) * ∫ x, w x * ∏ p, Real.exp (δ p * (Y p x : ℂ).re) ∂μ ≤
      (∫ x, f x * (w x * ∏ p, Real.exp (δ p * (Y p x : ℂ).re)) ∂μ) * ∫ x, w x ∂μ := by
  have hgc : Continuous fun x : Γ ↦ ∏ p, Real.exp (δ p * (Y p x : ℂ).re) :=
    continuous_finsetProd _ fun p _ ↦ Real.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_re.comp (continuous_subtypeVal.comp (hY p))))
  have h := ginibre_inequality (μ := μ) hsq hwc hfc hgc hw hf
    (.prod _ fun p ↦ (isGinibreFun_exp_re (hδ p)).comp (Y p))
  have e1 : ∫ x, w x * ∏ p, Real.exp (δ p * (Y p x : ℂ).re) ∂μ =
      ∫ x, (∏ p, Real.exp (δ p * (Y p x : ℂ).re)) * w x ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  have e2 : ∫ x, f x * (w x * ∏ p, Real.exp (δ p * (Y p x : ℂ).re)) ∂μ =
      ∫ x, f x * (∏ p, Real.exp (δ p * (Y p x : ℂ).re)) * w x ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  rw [e1, e2]
  exact h

/-- **The means increase if the times of heat kernels decrease.** -/
theorem integral_mul_le_of_heat (hsq : ∀ z : Γ, ∃ w, w * w = z) {w f : Γ → ℝ}
    (hwc : Continuous w) (hw : IsGinibreWeight w) (hfc : Continuous f) (hf : IsGinibreFun f)
    (X : I → Γ →* Circle) (hX : ∀ i, Continuous (X i)) {s δ : I → ℝ} (hs : ∀ i, 0 < s i)
    (hδ : ∀ i, 0 < δ i) :
    (∫ x, f x * (w x * ∏ i, circleHeat (s i + δ i) (X i x)) ∂μ) *
        ∫ x, w x * ∏ i, circleHeat (s i) (X i x) ∂μ ≤
      (∫ x, f x * (w x * ∏ i, circleHeat (s i) (X i x)) ∂μ) *
        ∫ x, w x * ∏ i, circleHeat (s i + δ i) (X i x) ∂μ := by
  classical
  obtain ⟨ν, _, _⟩ : ∃ ν : Measure Circle, ν.IsHaarMeasure ∧ IsProbabilityMeasure ν := by
    refine ⟨Measure.haarMeasure ⊤, inferInstance, ⟨?_⟩⟩
    have h := Measure.haarMeasure_self (G := Circle) (K₀ := ⊤)
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h
  set π := Measure.pi fun _ : I ↦ ν with hπ
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n ↦ by rw [hε]; positivity
  have hεl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the extended model
  set W : Γ × (I → Circle) → ℝ := fun p ↦
    w p.1 * ∏ i, (circleHeat (s i) (X i p.1 * (p.2 i)⁻¹) * circleHeat (δ i) (p.2 i)) with hW
  set F : ℕ → Γ × (I → Circle) → ℝ := fun n p ↦ ∏ i, circleHeat (ε n) (p.2 i) with hF
  have hu : ∀ i, Continuous fun p : Γ × (I → Circle) ↦ p.2 i := fun i ↦
    (continuous_apply i).comp continuous_snd
  have hWc : Continuous W := (hwc.comp continuous_fst).mul (continuous_finsetProd _ fun i _ ↦
    ((continuous_circleHeat (hs i)).comp (((hX i).comp continuous_fst).mul (hu i).inv)).mul
      ((continuous_circleHeat (hδ i)).comp (hu i)))
  have hFc : ∀ n, Continuous (F n) := fun n ↦ continuous_finsetProd _ fun i _ ↦
    (continuous_circleHeat (hε0 n)).comp (hu i)
  set ev : I → Γ × (I → Circle) →* Circle := fun i ↦
    (Pi.evalMonoidHom (fun _ : I ↦ Circle) i).comp (MonoidHom.snd Γ (I → Circle)) with hev
  have hWg : IsGinibreWeight W := (hw.comp (MonoidHom.fst Γ (I → Circle))).mul
    (.prod _ fun i ↦ ((isGinibreWeight_circleHeat (hs i)).comp
      ((X i).comp (MonoidHom.fst Γ (I → Circle)) * (ev i)⁻¹)).mul
        ((isGinibreWeight_circleHeat (hδ i)).comp (ev i)))
  have hFg : ∀ n, IsGinibreFun (F n) := fun n ↦
    .prod _ fun i ↦ (isGinibreFun_circleHeat (hε0 n)).comp (ev i)
  have hcirc : ∀ z : Circle, ∃ w, w * w = z := fun z ↦ by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨Circle.exp (θ / 2), by rw [← Circle.exp_add, add_halves]⟩
  have hsq' : ∀ z : Γ × (I → Circle), ∃ w, w * w = z := by
    rintro ⟨a, u⟩
    obtain ⟨b, hb⟩ := hsq a
    choose v hv using fun i ↦ hcirc (u i)
    exact ⟨(b, v), Prod.ext hb (funext hv)⟩
  have hgin := fun n ↦ ginibre_inequality (μ := μ.prod π) hsq' hWc (hfc.comp continuous_fst)
    (hFc n) hWg (hf.comp (MonoidHom.fst Γ (I → Circle))) (hFg n)
  -- the integral over the new variables
  have hint : ∀ {G : Γ × (I → Circle) → ℝ}, Continuous G → ∀ φ : Γ → ℝ, Continuous φ →
      ∫ p, φ p.1 * G p ∂μ.prod π = ∫ x, φ x * ∫ u, G (x, u) ∂π ∂μ := fun {G} hG φ hφ ↦ by
    have hi : Integrable (fun p : Γ × (I → Circle) ↦ φ p.1 * G p) (μ.prod π) :=
      ((hφ.comp continuous_fst).mul hG).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_prod _ hi]
    exact integral_congr_ae (.of_forall fun x ↦ integral_const_mul (φ x) fun u ↦ G (x, u))
  have hW1 : ∀ x, ∫ u, W (x, u) ∂π = w x * ∏ i, circleHeat (s i + δ i) (X i x) := fun x ↦ by
    rw [hW]
    dsimp only
    rw [integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : I ↦ ν)
      fun i u ↦ circleHeat (s i) (X i x * u⁻¹) * circleHeat (δ i) u]
    simp only [integral_circleHeat_mul_circleHeat (hs _) (hδ _)]
  set A : ℕ → Γ → ℝ := fun n x ↦ ∏ i, ∫ u, circleHeat (s i) (X i x * u⁻¹) *
    (circleHeat (δ i) u * circleHeat (ε n) u) ∂ν with hA
  have hW2 : ∀ n x, ∫ u, F n (x, u) * W (x, u) ∂π = w x * A n x := fun n x ↦ by
    have h1 : ∀ u : I → Circle, F n (x, u) * W (x, u) = w x * ∏ i, (circleHeat (s i)
        (X i x * (u i)⁻¹) * (circleHeat (δ i) (u i) * circleHeat (ε n) (u i))) := fun u ↦ by
      rw [hF, hW]
      dsimp only
      rw [mul_left_comm, ← prod_mul_distrib]
      exact congrArg _ (prod_congr rfl fun i _ ↦ by ring)
    simp only [h1]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : I ↦ ν)
      fun i u ↦ circleHeat (s i) (X i x * u⁻¹) * (circleHeat (δ i) u * circleHeat (ε n) u)]
  -- the limit
  set q := ∏ i, circleHeat (δ i) 1 with hq
  have hq0 : 0 < q := prod_pos fun i _ ↦ circleHeat_one_pos (hδ i)
  have hAlim : ∀ x, Tendsto (fun n ↦ A n x) atTop
      (𝓝 ((∏ i, circleHeat (s i) (X i x)) * q)) := fun x ↦ by
    rw [hq, ← prod_mul_distrib]
    exact tendsto_finsetProd _ fun i _ ↦ tendsto_integral_circleHeat (hs i) (hδ i) hε0 hεl _
  choose C₁ hC₁0 hC₁ using fun i ↦ exists_abs_circleHeat_le (hs i)
  choose C₂ hC₂0 hC₂ using fun i ↦ exists_abs_circleHeat_le (hδ i)
  have hAb : ∀ n x, |A n x| ≤ ∏ i, C₁ i * C₂ i := fun n x ↦ by
    rw [hA, abs_prod]
    refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    have hci : Continuous fun u : Circle ↦ C₁ i * C₂ i * circleHeat (ε n) u :=
      continuous_const.mul (continuous_circleHeat (hε0 n))
    have h1 : ‖∫ u, circleHeat (s i) (X i x * u⁻¹) * (circleHeat (δ i) u * circleHeat (ε n) u) ∂ν‖ ≤
        ∫ u, C₁ i * C₂ i * circleHeat (ε n) u ∂ν :=
      norm_integral_le_of_norm_le (hci.integrable_of_hasCompactSupport (.of_compactSpace _))
        (.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (circleHeat_nonneg (hε0 n) u),
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hC₁ i _) (hC₂ i _) (abs_nonneg _)
            (hC₁0 i)) (circleHeat_nonneg (hε0 n) u))
    rw [integral_const_mul, integral_circleHeat (hε0 n), mul_one] at h1
    exact h1
  have hAm : ∀ n (φ : Γ → ℝ), Continuous φ → AEStronglyMeasurable (fun x ↦ φ x * (w x * A n x)) μ :=
    fun n φ hφ ↦ by
      have h1 : StronglyMeasurable fun x ↦ ∫ u, F n (x, u) * W (x, u) ∂π :=
        ((hFc n).mul hWc).stronglyMeasurable.integral_prod_right'
      simp only [hW2] at h1
      exact (hφ.stronglyMeasurable.mul h1).aestronglyMeasurable
  have hlim : ∀ φ : Γ → ℝ, Continuous φ → Tendsto (fun n ↦ ∫ x, φ x * (w x * A n x) ∂μ) atTop
      (𝓝 ((∫ x, φ x * (w x * ∏ i, circleHeat (s i) (X i x)) ∂μ) * q)) := fun φ hφ ↦ by
    have h1 : (∫ x, φ x * (w x * ∏ i, circleHeat (s i) (X i x)) ∂μ) * q =
        ∫ x, φ x * (w x * ((∏ i, circleHeat (s i) (X i x)) * q)) ∂μ := by
      rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    rw [h1]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |φ x| * (|w x| * ∏ i, C₁ i * C₂ i)) (fun n ↦ hAm n φ hφ) ?_
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ((hAlim x).const_mul _).const_mul _)
    · exact (hφ.abs.mul (hwc.abs.mul continuous_const)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAb n x) (abs_nonneg _))
        (abs_nonneg _)
  -- the inequality in the limit
  have h1 : ∀ n, (∫ x, f x * (w x * ∏ i, circleHeat (s i + δ i) (X i x)) ∂μ) *
      ∫ x, 1 * (w x * A n x) ∂μ ≤ (∫ x, f x * (w x * A n x) ∂μ) *
        ∫ x, w x * ∏ i, circleHeat (s i + δ i) (X i x) ∂μ := fun n ↦ by
    have h2 := hgin n
    have e1 := hint hWc f hfc
    have hFW : Continuous fun p ↦ F n p * W p := (hFc n).mul hWc
    have e2 := hint hFW (fun _ ↦ 1) continuous_const
    have e3 := hint hFW f hfc
    have e4 := hint hWc (fun _ ↦ 1) continuous_const
    simp only [hW1, hW2, one_mul] at e1 e2 e3 e4
    simp only [one_mul]
    rw [← e1, ← e2, ← e3, ← e4]
    simp only [mul_assoc] at h2 ⊢
    exact h2
  have h2 := le_of_tendsto_of_tendsto' ((hlim (fun _ ↦ 1) continuous_const).const_mul _)
    ((hlim f hfc).mul_const _) h1
  simp only [one_mul] at h2
  refine le_of_mul_le_mul_right ?_ hq0
  linarith

end Model

end LGT

end
