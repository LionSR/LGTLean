/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelDomination
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Traces of products of two operators with bounded kernels, and limits of traces

* **A trace as a double integral** (`LGT.hasSum_inner_mul_kernel`). Let `A` and `Z` have the bounded
  kernels `K₁` and `K₂` on a finite measure space. Then in every countable Hilbert basis
  `Σ_j ⟨w_j, A Z w_j⟩ = ∫∫ K₁(x, y) K₂(y, x) dx dy`, by Parseval's identity for fixed `y`. No value
  of a kernel on the diagonal is needed.
* **Limits** (`LGT.norm_tsum_le_of_regularized`). Let `W v_k = p_k v_k` with `p_k ≥ 0` summable, let
  the operators `R_n` converge to `W` strongly, and let `A_i`, with the eigenvalues
  `0 ≤ q_{ij} ≤ 1` summable over `j` in the basis `w_j`, converge to the identity strongly. If
  `|Σ_j q_{ij} ⟨w_j, R_n Y w_j⟩| ≤ c Re Σ_j q_{ij} ⟨w_j, R_n Y' w_j⟩` for all `i` and `n`, then
  `|Σ_k p_k ⟨v_k, Y v_k⟩| ≤ c Re Σ_k p_k ⟨v_k, Y' v_k⟩`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT

/-! ### A trace as a double integral -/

section Kernel

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ}

/-- **The trace of a product of operators with bounded kernels.** -/
theorem hasSum_inner_mul_kernel {A Z : 𝓗 →L[ℂ] 𝓗} {K₁ : X → X → ℝ} (hA : HasKernel J A K₁)
    {K₂ : X → X → ℂ} (hK₂ : Measurable (Function.uncurry K₂)) {C₂ : ℝ} (hC₂ : ∀ x y, ‖K₂ x y‖ ≤ C₂)
    (hZ : ∀ f, J (Z f) =ᵐ[ρ] fun y ↦ ∫ x, K₂ y x * J f x ∂ρ) {ι : Type*} [Countable ι]
    (w : HilbertBasis ι ℂ 𝓗) :
    HasSum (fun j ↦ ⟪w j, A (Z (w j))⟫_ℂ) (∫ y, ∫ x, (K₁ x y : ℂ) * K₂ y x ∂ρ ∂ρ) := by
  obtain ⟨C₁, hC₁⟩ := hA.bounded
  have hK₁ := hA.measurable
  -- the slices of the kernels
  have hs₁ : ∀ y, MemLp (fun x ↦ (K₁ x y : ℂ)) 2 ρ := fun y ↦
    MemLp.of_bound (Complex.measurable_ofReal.comp (hK₁.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable C₁ (.of_forall fun x ↦ by
        rw [Complex.norm_real]; exact hC₁ x y)
  have hs₂ : ∀ y, MemLp (fun x ↦ star (K₂ y x)) 2 ρ := fun y ↦
    MemLp.of_bound (continuous_star.measurable.comp (hK₂.comp (measurable_const.prodMk
      measurable_id))).aestronglyMeasurable C₂ (.of_forall fun x ↦ by
        rw [norm_star]; exact hC₂ y x)
  set k₁ : X → Lp ℂ 2 ρ := fun y ↦ (hs₁ y).toLp with hk₁
  set k₂ : X → Lp ℂ 2 ρ := fun y ↦ (hs₂ y).toLp with hk₂
  set a : ι → X → ℂ := fun j y ↦ ∫ x, K₂ y x * J (w j) x ∂ρ with ha
  set b : ι → X → ℂ := fun j y ↦ ∫ x, star (J (w j) x) * (K₁ x y : ℂ) ∂ρ with hb
  have ha' : ∀ j y, a j y = ⟪J.symm (k₂ y), w j⟫_ℂ := fun j y ↦ by
    rw [← J.inner_map_map, J.apply_symm_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hs₂ y).coeFn_toLp] with x hx
    rw [hk₂, hx, RCLike.inner_apply]
    simp [mul_comm]
  have hb' : ∀ j y, b j y = ⟪w j, J.symm (k₁ y)⟫_ℂ := fun j y ↦ by
    rw [← J.inner_map_map, J.apply_symm_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hs₁ y).coeFn_toLp] with x hx
    rw [hk₁, hx, RCLike.inner_apply, mul_comm]
    rfl
  have hint : ∀ j, Integrable (J (w j)) ρ := fun j ↦ integrable_coe _
  have hints : ∀ j, Integrable (fun x ↦ star (J (w j) x)) ρ := fun j ↦
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hint j)
  have ham : ∀ j, AEStronglyMeasurable (a j) ρ := fun j ↦ by
    have h1 : AEStronglyMeasurable (fun q : X × X ↦ K₂ q.1 q.2 * J (w j) q.2) (ρ.prod ρ) :=
      hK₂.aestronglyMeasurable.mul (hint j).aestronglyMeasurable.comp_snd
    exact h1.integral_prod_right'
  have hbm : ∀ j, AEStronglyMeasurable (b j) ρ := fun j ↦ by
    have h1 : AEStronglyMeasurable (fun q : X × X ↦ star (J (w j) q.2) * (K₁ q.2 q.1 : ℂ))
        (ρ.prod ρ) := (hints j).aestronglyMeasurable.comp_snd.mul
          (Complex.measurable_ofReal.comp (hK₁.comp
            (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
    exact h1.integral_prod_right'
  -- the terms
  have hterm : ∀ j, ⟪w j, A (Z (w j))⟫_ℂ = ∫ y, a j y * b j y ∂ρ := fun j ↦ by
    rw [← J.inner_map_map, L2.inner_def]
    have h1 : ∫ x, ⟪J (w j) x, J (A (Z (w j))) x⟫_ℂ ∂ρ =
        ∫ x, ∫ y, star (J (w j) x) * ((K₁ x y : ℂ) * J (Z (w j)) y) ∂ρ ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hA.apply (Z (w j))] with x hx
      rw [hx, RCLike.inner_apply, mul_comm, ← integral_const_mul]
      rfl
    have h2 : Integrable (Function.uncurry fun x y ↦
        star (J (w j) x) * ((K₁ x y : ℂ) * J (Z (w j)) y)) (ρ.prod ρ) := by
      have h3 : Integrable (fun q : X × X ↦ star (J (w j) q.1) * J (Z (w j)) q.2) (ρ.prod ρ) :=
        Integrable.mul_prod (hints j) (integrable_coe _)
      refine (integrable_bounded_mul (φ := fun q : X × X ↦ (K₁ q.1 q.2 : ℂ))
        (Complex.measurable_ofReal.comp hK₁) (C := C₁) (fun q ↦ by
          rw [Complex.norm_real]; exact hC₁ _ _) h3).congr (.of_forall fun q ↦ ?_)
      simp only [Function.uncurry]
      ring
    rw [h1, integral_integral_swap h2]
    refine integral_congr_ae ?_
    filter_upwards [hZ (w j)] with y hy
    calc _ = ∫ x, J (Z (w j)) y * (star (J (w j) x) * (K₁ x y : ℂ)) ∂ρ :=
          integral_congr_ae (.of_forall fun x ↦ by beta_reduce; ring)
      _ = J (Z (w j)) y * b j y :=
          integral_const_mul (J (Z (w j)) y) fun x ↦ star (J (w j) x) * (K₁ x y : ℂ)
      _ = a j y * b j y := by rw [hy]
  -- Parseval
  have hpars : ∀ y, HasSum (fun j ↦ a j y * b j y) (∫ x, (K₁ x y : ℂ) * K₂ y x ∂ρ) := fun y ↦ by
    have h1 := w.hasSum_inner_mul_inner (J.symm (k₂ y)) (J.symm (k₁ y))
    simp only [← ha', ← hb'] at h1
    have h4 : ⟪J.symm (k₂ y), J.symm (k₁ y)⟫_ℂ = ∫ x, (K₁ x y : ℂ) * K₂ y x ∂ρ := by
      rw [← J.inner_map_map, J.apply_symm_apply, J.apply_symm_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hs₁ y).coeFn_toLp, (hs₂ y).coeFn_toLp] with x h2 h3
      rw [hk₁, hk₂, h2, h3, RCLike.inner_apply]
      simp
    rwa [h4] at h1
  have hnorm : ∀ (u : 𝓗), HasSum (fun j ↦ ‖⟪w j, u⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) := fun u ↦ by
    have h1 := w.hasSum_inner_mul_inner u u
    have h2 := Complex.hasSum_re h1
    rw [inner_self_eq_norm_sq_to_K] at h2
    refine (h2.congr_fun fun j ↦ ?_).trans_eq ?_
    · rw [← inner_conj_symm u, mul_comm, Complex.mul_conj']
      norm_cast
    · norm_cast
  have hbd : ∀ (f : X → ℂ) (hf : MemLp f 2 ρ) {C : ℝ}, (∀ x, ‖f x‖ ≤ C) → 0 ≤ C →
      ‖hf.toLp‖ ^ 2 ≤ C ^ 2 * ρ.real Set.univ := fun f hf C hC hC0 ↦ by
    have h1 : ‖hf.toLp‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ρ := by
      have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) hf.toLp
      rw [← h2, L2.inner_def, ← integral_re]
      · refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx, inner_self_eq_norm_sq]
      · exact L2.integrable_inner _ _
    rw [h1]
    calc _ ≤ ∫ _x, C ^ 2 ∂ρ := by
          refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity) (integrable_const _)
            (.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have h1 : ∀ j, ⟪w j, A (Z (w j))⟫_ℂ = 0 := fun j ↦ by rw [hterm, integral_of_isEmpty]
    simp only [h1, integral_of_isEmpty]
    exact hasSum_zero
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ x₀ x₀)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ x₀ x₀)
  set S : ℝ := (C₁ ^ 2 + C₂ ^ 2) * ρ.real Set.univ with hS
  have hsq : ∀ y, Summable fun j ↦ ‖a j y‖ ^ 2 + ‖b j y‖ ^ 2 := fun y ↦ by
    simp only [ha', hb', norm_inner_symm (J.symm (k₂ y))]
    exact (hnorm _).summable.add (hnorm _).summable
  have hsqle : ∀ y, ∑' j, (‖a j y‖ ^ 2 + ‖b j y‖ ^ 2) ≤ S := fun y ↦ by
    simp only [ha', hb', norm_inner_symm (J.symm (k₂ y))]
    rw [((hnorm (J.symm (k₂ y))).add (hnorm (J.symm (k₁ y)))).tsum_eq,
      J.symm.norm_map, J.symm.norm_map, hS, add_mul, add_comm]
    exact add_le_add (hbd _ (hs₁ y) (fun x ↦ by rw [Complex.norm_real]; exact hC₁ x y) hC₁0)
      (hbd _ (hs₂ y) (fun x ↦ by rw [norm_star]; exact hC₂ y x) hC₂0)
  simp only [hterm]
  refine hasSum_integral_of_dominated_convergence (fun j y ↦ ‖a j y‖ ^ 2 + ‖b j y‖ ^ 2)
    (fun j ↦ (ham j).mul (hbm j)) (fun j ↦ .of_forall fun y ↦ ?_) (.of_forall hsq) ?_
    (.of_forall hpars)
  · rw [norm_mul]
    nlinarith [sq_nonneg (‖a j y‖ - ‖b j y‖), norm_nonneg (a j y), norm_nonneg (b j y)]
  · refine Integrable.of_bound (C := S) ?_ (.of_forall fun y ↦ ?_)
    · refine AEMeasurable.aestronglyMeasurable (AEMeasurable.tsum fun j ↦ ?_)
      exact ((ham j).norm.aemeasurable.pow_const 2).add ((hbm j).norm.aemeasurable.pow_const 2)
    · rw [Real.norm_of_nonneg (tsum_nonneg fun j ↦ by positivity)]
      exact hsqle y

end Kernel

/-! ### Limits of traces -/

section Limit

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {η ι : Type*}

omit [CompleteSpace 𝓗] in
theorem hasSum_inner_diagonal (v : HilbertBasis η ℂ 𝓗) {W : 𝓗 →L[ℂ] 𝓗} {p : η → ℝ}
    (hW : ∀ k, W (v k) = (p k : ℂ) • v k) (f f' : 𝓗) :
    HasSum (fun k ↦ (p k : ℂ) * (⟪f, v k⟫_ℂ * ⟪v k, f'⟫_ℂ)) ⟪f, W f'⟫_ℂ := by
  have h1 := ((v.hasSum_repr f').mapL W).mapL (innerSL ℂ f)
  refine (h1.congr_fun fun k ↦ ?_)
  rw [innerSL_apply_apply, map_smul, hW, inner_smul_right, inner_smul_right, v.repr_apply_apply]
  ring

omit [CompleteSpace 𝓗] in
theorem inner_diagonal_right (w : HilbertBasis ι ℂ 𝓗) {A : 𝓗 →L[ℂ] 𝓗} {q : ι → ℝ}
    (hA : ∀ j, A (w j) = (q j : ℂ) • w j) (j : ι) (f : 𝓗) :
    ⟪w j, A f⟫_ℂ = q j * ⟪w j, f⟫_ℂ := by
  classical
  refine (hasSum_inner_diagonal w hA (w j) f).unique ?_
  have h1 := hasSum_ite_eq j ((q j : ℂ) * ⟪w j, f⟫_ℂ)
  refine h1.congr_fun fun k ↦ ?_
  have h2 := orthonormal_iff_ite.1 w.orthonormal j k
  rw [h2]
  by_cases h : j = k
  · subst h
    simp
  · simp [h, Ne.symm h]

omit [CompleteSpace 𝓗] in
/-- The trace of `W Y A` in the two bases. -/
theorem tsum_inner_swap (v : HilbertBasis η ℂ 𝓗) (w : HilbertBasis ι ℂ 𝓗) {W A : 𝓗 →L[ℂ] 𝓗}
    {p : η → ℝ} {q : ι → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp : Summable p) (hq0 : ∀ j, 0 ≤ q j)
    (hq : Summable q) (hW : ∀ k, W (v k) = (p k : ℂ) • v k) (hA : ∀ j, A (w j) = (q j : ℂ) • w j)
    (Y : 𝓗 →L[ℂ] 𝓗) :
    ∑' j, (q j : ℂ) * ⟪w j, W (Y (w j))⟫_ℂ = ∑' k, (p k : ℂ) * ⟪v k, Y (A (v k))⟫_ℂ := by
  set F : ι → η → ℂ := fun j k ↦ (q j : ℂ) * ((p k : ℂ) * (⟪w j, v k⟫_ℂ * ⟪v k, Y (w j)⟫_ℂ)) with hF
  have h1 : ∀ j, HasSum (F j) ((q j : ℂ) * ⟪w j, W (Y (w j))⟫_ℂ) := fun j ↦
    (hasSum_inner_diagonal v hW (w j) (Y (w j))).mul_left _
  have h2 : ∀ k, HasSum (fun j ↦ F j k) ((p k : ℂ) * ⟪v k, Y (A (v k))⟫_ℂ) := fun k ↦ by
    have h3 := (((w.hasSum_repr (v k)).mapL A).mapL Y).mapL (innerSL ℂ (v k))
    refine (h3.mul_left (p k : ℂ)).congr_fun fun j ↦ ?_
    rw [innerSL_apply_apply, map_smul, hA, map_smul, map_smul, inner_smul_right, inner_smul_right,
      w.repr_apply_apply]
    ring
  have hs : Summable (Function.uncurry F) := by
    have h3 : Summable fun x : ι × η ↦ q x.1 * p x.2 := hq.mul_of_nonneg hp hq0 hp0
    refine Summable.of_norm_bounded (h3.mul_right ‖Y‖) fun x ↦ ?_
    obtain ⟨j, k⟩ := x
    have h4 : ‖⟪w j, v k⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by
      rw [w.orthonormal.1, v.orthonormal.1, one_mul])
    have h5 : ‖⟪v k, Y (w j)⟫_ℂ‖ ≤ ‖Y‖ := (norm_inner_le_norm _ _).trans (by
      rw [v.orthonormal.1, one_mul]
      exact (Y.le_opNorm _).trans_eq (by rw [w.orthonormal.1, mul_one]))
    simp only [Function.uncurry, hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 j),
      Real.norm_of_nonneg (hp0 k)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hp0 k)) (hq0 j)
    calc _ ≤ 1 * ‖Y‖ := mul_le_mul h4 h5 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ = ∑' j, ∑' k, F j k := tsum_congr fun j ↦ (h1 j).tsum_eq.symm
    _ = ∑' k, ∑' j, F j k := (Summable.tsum_comm hs).symm
    _ = _ := tsum_congr fun k ↦ (h2 k).tsum_eq

/-- Strongly convergent sequences of operators in a trace with summable weights. -/
theorem tendsto_tsum_inner (v : HilbertBasis η ℂ 𝓗) {p : η → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp : Summable p) {R : ℕ → 𝓗 →L[ℂ] 𝓗} {W : 𝓗 →L[ℂ] 𝓗}
    (hR : ∀ f, Tendsto (fun n ↦ R n f) atTop (𝓝 (W f))) (Y Y' : 𝓗 →L[ℂ] 𝓗) :
    Tendsto (fun n ↦ ∑' k, (p k : ℂ) * ⟪v k, Y (R n (Y' (v k)))⟫_ℂ) atTop
      (𝓝 (∑' k, (p k : ℂ) * ⟪v k, Y (W (Y' (v k)))⟫_ℂ)) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖R n‖ ≤ C := banach_steinhaus fun f ↦ by
    obtain ⟨C, hC⟩ := (hR f).norm.bddAbove_range
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ p k * (‖Y‖ * (C * ‖Y'‖)))
    (hp.mul_right _) (fun k ↦ ?_) (.of_forall fun n k ↦ ?_)
  · exact ((((innerSL ℂ (v k)).continuous.comp Y.continuous).tendsto _).comp
      (hR (Y' (v k)))).const_mul _
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 k)]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (hp0 k)
    rw [v.orthonormal.1, one_mul]
    refine (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h1 : ‖Y' (v k)‖ ≤ ‖Y'‖ := (Y'.le_opNorm _).trans_eq (by rw [v.orthonormal.1, mul_one])
    exact ((R n).le_opNorm _).trans (mul_le_mul (hC n) h1 (norm_nonneg _)
      ((norm_nonneg _).trans (hC n)))

/-- **An inequality between traces from regularized ones.** -/
theorem norm_tsum_le_of_regularized (v : HilbertBasis η ℂ 𝓗) (w : HilbertBasis ι ℂ 𝓗)
    {W : 𝓗 →L[ℂ] 𝓗} {p : η → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp : Summable p)
    (hW : ∀ k, W (v k) = (p k : ℂ) • v k) {R A : ℕ → 𝓗 →L[ℂ] 𝓗}
    (hR : ∀ f, Tendsto (fun n ↦ R n f) atTop (𝓝 (W f))) {q : ℕ → ι → ℝ} (hq0 : ∀ i j, 0 ≤ q i j)
    (hq : ∀ i, Summable (q i)) (hA : ∀ i j, A i (w j) = (q i j : ℂ) • w j)
    (hA1 : ∀ f, Tendsto (fun i ↦ A i f) atTop (𝓝 f)) {Y Y' : 𝓗 →L[ℂ] 𝓗} {c : ℝ}
    (h : ∀ i n, ‖∑' j, (q i j : ℂ) * ⟪w j, R n (Y (w j))⟫_ℂ‖ ≤
      c * (∑' j, (q i j : ℂ) * ⟪w j, R n (Y' (w j))⟫_ℂ).re) :
    ‖∑' k, (p k : ℂ) * ⟪v k, Y (v k)⟫_ℂ‖ ≤ c * (∑' k, (p k : ℂ) * ⟪v k, Y' (v k)⟫_ℂ).re := by
  -- the number of steps
  have h1 : ∀ (i : ℕ) (Y : 𝓗 →L[ℂ] 𝓗), Tendsto
      (fun n ↦ ∑' j, (q i j : ℂ) * ⟪w j, R n (Y (w j))⟫_ℂ) atTop
        (𝓝 (∑' k, (p k : ℂ) * ⟪v k, Y (A i (v k))⟫_ℂ)) := fun i Y ↦ by
    rw [← tsum_inner_swap v w hp0 hp (hq0 i) (hq i) hW (hA i) Y]
    exact tendsto_tsum_inner w (hq0 i) (hq i) hR (ContinuousLinearMap.id ℂ 𝓗) Y
  have h2 : ∀ i, ‖∑' k, (p k : ℂ) * ⟪v k, Y (A i (v k))⟫_ℂ‖ ≤
      c * (∑' k, (p k : ℂ) * ⟪v k, Y' (A i (v k))⟫_ℂ).re := fun i ↦
    le_of_tendsto_of_tendsto' (h1 i Y).norm
      (((Complex.continuous_re.tendsto _).comp (h1 i Y')).const_mul c) (h i)
  -- the regularization
  have h3 : ∀ Y : 𝓗 →L[ℂ] 𝓗, Tendsto (fun i ↦ ∑' k, (p k : ℂ) * ⟪v k, Y (A i (v k))⟫_ℂ) atTop
      (𝓝 (∑' k, (p k : ℂ) * ⟪v k, Y (v k)⟫_ℂ)) := fun Y ↦
    tendsto_tsum_inner v hp0 hp (W := ContinuousLinearMap.id ℂ 𝓗) hA1 Y
      (ContinuousLinearMap.id ℂ 𝓗)
  exact le_of_tendsto_of_tendsto' (h3 Y).norm
    (((Complex.continuous_re.tendsto _).comp (h3 Y')).const_mul c) h2

end Limit

end LGT

end
