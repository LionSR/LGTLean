/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DominatedFunctions
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Operators with bounded kernels, and averages over a group

Let a Hilbert space be identified with `L²(ρ)`, for a finite measure `ρ` on `X`.

* An operator `A` *has the kernel* `K`, a bounded measurable function, if
  `(A f)(x) = ∫ K(x, y) f(y) dy` (`LGT.HasKernel`). The composition with a multiplication operator
  between two such operators has the kernel `∫ K(x, w) b(w) K'(w, y) dw` (`LGT.HasKernel.mul`).
* Let transformations `y ↦ g · y`, `g ∈ 𝒢`, preserve `ρ`, let `(Θ_g f)(g · y) = f(y)` and
  `P_c = ∫ c(g) Θ_g dg`. Then `A P_c` has the kernel `∫ c(g) K(x, g · y) dg`
  (`LGT.HasKernel.apply_average`). If this is at most `ε ∫ K(x, g · y) dg` in absolute value, for
  all `x` and `y`, then `|f| ≤ f'` implies `|A P_c f| ≤ ε A P_1 f'`
  (`LGT.HasKernel.dominated_average`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ}

/-- **Operators with a bounded kernel**: `(A f)(x) = ∫ K(x, y) f(y) dy`. -/
structure HasKernel (J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ) (A : 𝓗 →L[ℂ] 𝓗) (K : X → X → ℝ) : Prop where
  measurable : Measurable (Function.uncurry K)
  bounded : ∃ C, ∀ x y, |K x y| ≤ C
  apply : ∀ f, J (A f) =ᵐ[ρ] fun x ↦ ∫ y, (K x y : ℂ) * J f y ∂ρ

/-- A bounded measurable function times an integrable one. -/
theorem integrable_bounded_mul {Y : Type*} [MeasurableSpace Y] {π : Measure Y} {φ F : Y → ℂ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, ‖φ y‖ ≤ C) (hF : Integrable F π) :
    Integrable (fun y ↦ φ y * F y) π :=
  hF.bdd_mul hφ.aestronglyMeasurable (.of_forall hC)

theorem integrable_coe (f : Lp ℂ 2 ρ) : Integrable f ρ := (Lp.memLp f).integrable one_le_two

/-- A bounded function multiplies the vectors with a bound on the norm. -/
theorem norm_le_of_mul {f f' : 𝓗} {m : X → ℝ} {C : ℝ} (hC : ∀ x, |m x| ≤ C)
    (h : J f' =ᵐ[ρ] fun x ↦ (m x : ℂ) * J f x) : ‖f'‖ ≤ C * ‖f‖ := by
  rw [← J.norm_map, ← J.norm_map f]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h] with x hx
  rw [hx, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

variable (J) in
/-- **Multiplication by a bounded measurable function.** -/
theorem exists_multiplication {m : X → ℝ} (hm : Measurable m) {C : ℝ} (hC : ∀ x, |m x| ≤ C) :
    ∃ B : 𝓗 →L[ℂ] 𝓗, ∀ f, J (B f) =ᵐ[ρ] fun x ↦ (m x : ℂ) * J f x := by
  have hmem : MemLp (fun x ↦ (m x : ℂ)) ⊤ ρ :=
    .of_bound (Complex.measurable_ofReal.comp hm).aestronglyMeasurable C
      (.of_forall fun x ↦ by rw [Complex.norm_real]; exact hC x)
  refine ⟨(J.symm : Lp ℂ 2 ρ →L[ℂ] 𝓗) ∘L
    (ContinuousLinearMap.mul ℂ ℂ).holderL ρ ⊤ 2 2 hmem.toLp ∘L (J : 𝓗 →L[ℂ] Lp ℂ 2 ρ),
      fun f ↦ ?_⟩
  change J (J.symm _) =ᵐ[ρ] _
  rw [J.apply_symm_apply]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) hmem.toLp (J f),
    hmem.coeFn_toLp] with x h1 h2
  rw [← h2]
  exact h1

namespace HasKernel

variable {A A' B : 𝓗 →L[ℂ] 𝓗} {K K' : X → X → ℝ} {b : X → ℝ}

/-- **The kernel of a product.** -/
theorem mul (h : HasKernel J A K) (h' : HasKernel J A' K') (hb : Measurable b) {C : ℝ}
    (hbC : ∀ x, |b x| ≤ C) (hB : ∀ f, J (B f) =ᵐ[ρ] fun x ↦ b x * J f x) :
    HasKernel J (A * B * A') fun x y ↦ ∫ w, K x w * (b w * K' w y) ∂ρ := by
  obtain ⟨C₁, hC₁⟩ := h.bounded
  obtain ⟨C₂, hC₂⟩ := h'.bounded
  have hm : Measurable fun q : (X × X) × X ↦ K q.1.1 q.2 * (b q.2 * K' q.2 q.1.2) :=
    (h.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hb.comp measurable_snd).mul
        (h'.measurable.comp (measurable_snd.prodMk measurable_fst.snd)))
  have hbd : ∀ x w y, |K x w * (b w * K' w y)| ≤ C₁ * (C * C₂) := fun x w y ↦ by
    rw [abs_mul, abs_mul]
    have h1 := hC₁ x w
    have h2 := hC₂ w y
    have h3 := hbC w
    have h4 : 0 ≤ C := (abs_nonneg _).trans h3
    have h5 : 0 ≤ C₂ := (abs_nonneg _).trans h2
    exact mul_le_mul h1 (mul_le_mul h3 h2 (abs_nonneg _) h4) (by positivity)
      ((abs_nonneg _).trans h1)
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,
    ⟨C₁ * (C * C₂) * ρ.real Set.univ, fun x y ↦ ?_⟩, fun f ↦ ?_⟩
  · rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (.of_forall fun w ↦ hbd x w y)
  have e1 := h.apply (B (A' f))
  have e2 := hB (A' f)
  have e3 := h'.apply f
  change J (A (B (A' f))) =ᵐ[ρ] _
  filter_upwards [e1] with x hx
  rw [hx]
  have e4 : ∫ w, (K x w : ℂ) * J (B (A' f)) w ∂ρ =
      ∫ w, ∫ y, ((K x w * (b w * K' w y) : ℝ) : ℂ) * J f y ∂ρ ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [e2, e3] with w h1 h2
    rw [h1, h2, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    push_cast
    ring
  rw [e4, integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun y ↦ ?_)
    beta_reduce
    rw [integral_mul_const, integral_complex_ofReal]
  · have h1 : Integrable (fun q : X × X ↦ (1 : ℂ) * J f q.2) (ρ.prod ρ) :=
      (integrable_const (1 : ℂ)).mul_prod (integrable_coe (J f))
    simp only [one_mul] at h1
    exact integrable_bounded_mul (C := C₁ * (C * C₂)) (Complex.measurable_ofReal.comp
      (hm.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)))
      (fun q ↦ by rw [Complex.norm_real]; exact hbd _ _ _) h1

/-- An operator has a kernel if it acts by the kernel on vectors with a dense span. -/
theorem of_span {ι : Type*} {e : ι → 𝓗} (hK : Measurable (Function.uncurry K))
    (hC : ∃ C, ∀ x y, |K x y| ≤ C) (hd : ∀ f, f ∈ closure (Submodule.span ℂ (Set.range e) : Set 𝓗))
    (h : ∀ i, J (A (e i)) =ᵐ[ρ] fun x ↦ ∫ y, (K x y : ℂ) * J (e i) y ∂ρ) : HasKernel J A K := by
  refine ⟨hK, hC, fun f ↦ ?_⟩
  obtain ⟨C, hC⟩ := hC
  have hKx : ∀ x, Measurable fun y ↦ (K x y : ℂ) := fun x ↦
    Complex.measurable_ofReal.comp (hK.comp (measurable_const.prodMk measurable_id))
  have hKC : ∀ x y, ‖(K x y : ℂ)‖ ≤ C := fun x y ↦ by
    rw [Complex.norm_real]
    exact hC x y
  have hint : ∀ x (f : 𝓗), Integrable (fun y ↦ (K x y : ℂ) * J f y) ρ := fun x f ↦
    integrable_bounded_mul (hKx x) (hKC x) (integrable_coe _)
  have hinn : ∀ x, ∃ w : 𝓗, ∀ f, ∫ y, (K x y : ℂ) * J f y ∂ρ = ⟪w, f⟫_ℂ := fun x ↦ by
    have hmem : MemLp (fun y ↦ (K x y : ℂ)) 2 ρ :=
      .of_bound (hKx x).aestronglyMeasurable C (.of_forall (hKC x))
    refine ⟨J.symm hmem.toLp, fun f ↦ ?_⟩
    rw [← J.inner_map_map, J.apply_symm_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, mul_comm]
    change _ = _ * star (K x y : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal]
  -- finite combinations
  have h1 : ∀ f ∈ Submodule.span ℂ (Set.range e),
      J (A f) =ᵐ[ρ] fun x ↦ ∫ y, (K x y : ℂ) * J f y ∂ρ := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      exact h i
    | zero =>
      rw [map_zero, map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 ρ] with x hx
      obtain ⟨w, hw⟩ := hinn x
      have h2 := hw 0
      rw [map_zero, inner_zero_right] at h2
      rw [hx, h2]
      rfl
    | add f f' _ _ h2 h3 =>
      rw [map_add, map_add]
      filter_upwards [h2, h3, Lp.coeFn_add (J (A f)) (J (A f'))] with x h4 h5 h6
      obtain ⟨w, hw⟩ := hinn x
      rw [h6, Pi.add_apply, h4, h5, hw, hw, hw, inner_add_right]
    | smul r f _ h2 =>
      rw [map_smul, map_smul]
      filter_upwards [h2, Lp.coeFn_smul r (J (A f))] with x h4 h6
      obtain ⟨w, hw⟩ := hinn x
      rw [h6, Pi.smul_apply, h4, hw, hw, inner_smul_right, smul_eq_mul]
  -- limits
  obtain ⟨F, hF, hFf⟩ := mem_closure_iff_seq_limit.1 (hd f)
  have h2 := tendstoInMeasure_of_tendsto_Lp
    (((J.continuous.comp A.continuous).tendsto f).comp hFf)
  obtain ⟨ns, hns, h3⟩ := h2.exists_seq_tendsto_ae
  have h4 : ∀ᵐ x ∂ρ, ∀ n, J (A (F n)) x = ∫ y, (K x y : ℂ) * J (F n) y ∂ρ :=
    ae_all_iff.2 fun n ↦ h1 _ (hF n)
  filter_upwards [h3, h4] with x h5 h6
  obtain ⟨w, hw⟩ := hinn x
  rw [hw]
  refine tendsto_nhds_unique h5 ?_
  have h7 := ((innerSL ℂ w).continuous.tendsto f).comp (hFf.comp hns.tendsto_atTop)
  refine h7.congr fun n ↦ ?_
  change ⟪w, F (ns n)⟫_ℂ = J (A (F (ns n))) x
  rw [h6, hw]

section Average

variable {𝒢 : Type*} [MeasurableSpace 𝒢] {ν : Measure 𝒢} [IsProbabilityMeasure ν]
  {act : 𝒢 → X → X} {Θ : 𝒢 → 𝓗 →L[ℂ] 𝓗} {c : 𝒢 → ℂ} {P P₀ : 𝓗 →L[ℂ] 𝓗}

/-- **The kernel of an operator times an average**: `∫ c(g) K(x, g · y) dg`. -/
theorem apply_average (h : HasKernel J A K) (hact : Measurable (Function.uncurry act))
    (hρ : ∀ g, MeasurePreserving (act g) ρ ρ)
    (hΘ : ∀ g f, (fun y ↦ J (Θ g f) (act g y)) =ᵐ[ρ] J f) (hc : Measurable c)
    (hc1 : ∀ g, ‖c g‖ ≤ 1) (hP : ∀ e f, ⟪e, P f⟫_ℂ = ∫ g, c g * ⟪e, Θ g f⟫_ℂ ∂ν) (f : 𝓗) :
    J ((A * P) f) =ᵐ[ρ] fun x ↦ ∫ y, (∫ g, c g * K x (act g y) ∂ν) * J f y ∂ρ := by
  obtain ⟨C, hC⟩ := h.bounded
  change J (A (P f)) =ᵐ[ρ] _
  filter_upwards [h.apply (P f)] with x hx
  rw [hx]
  have hKx : Measurable (K x) := h.measurable.comp (measurable_const.prodMk measurable_id)
  have hmem : MemLp (fun y ↦ (K x y : ℂ)) 2 ρ :=
    .of_bound (Complex.measurable_ofReal.comp hKx).aestronglyMeasurable C
      (.of_forall fun y ↦ by rw [Complex.norm_real]; exact hC x y)
  have h1 : ∀ e : 𝓗, ∫ y, (K x y : ℂ) * J e y ∂ρ = ⟪J.symm hmem.toLp, e⟫_ℂ := fun e ↦ by
    rw [← J.inner_map_map, J.apply_symm_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, mul_comm]
    change _ = _ * star (K x y : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [h1, hP]
  have h2 : ∀ g, c g * ⟪J.symm hmem.toLp, Θ g f⟫_ℂ =
      ∫ y, c g * K x (act g y) * J f y ∂ρ := fun g ↦ by
    rw [← h1, ← integral_const_mul]
    have h3 : ∫ y, c g * ((K x y : ℂ) * J (Θ g f) y) ∂ρ =
        ∫ y, c g * ((K x (act g y) : ℂ) * J (Θ g f) (act g y)) ∂ρ := by
      have h4 : AEStronglyMeasurable (fun y ↦ c g * ((K x y : ℂ) * J (Θ g f) y))
          (ρ.map (act g)) := by
        rw [(hρ g).map_eq]
        exact ((Complex.measurable_ofReal.comp hKx).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)).const_mul _
      have h5 := integral_map (hρ g).measurable.aemeasurable h4
      rwa [(hρ g).map_eq] at h5
    rw [h3]
    refine integral_congr_ae ?_
    filter_upwards [hΘ g f] with y hy
    rw [hy, mul_assoc]
  simp only [h2]
  rw [integral_integral_swap]
  · exact integral_congr_ae (.of_forall fun y ↦ integral_mul_const _ _)
  · have h3 : Integrable (fun q : 𝒢 × X ↦ (1 : ℂ) * J f q.2) (ν.prod ρ) :=
      (integrable_const (1 : ℂ)).mul_prod (integrable_coe (J f))
    simp only [one_mul] at h3
    refine integrable_bounded_mul (C := C) ((hc.comp measurable_fst).mul
      (Complex.measurable_ofReal.comp (hKx.comp hact))) (fun q ↦ ?_) h3
    rw [norm_mul]
    refine (mul_le_mul (hc1 _) (?_ : _ ≤ C) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    change ‖(K x (act q.1 q.2) : ℂ)‖ ≤ C
    rw [Complex.norm_real]
    exact hC _ _

/-- **Domination of averages by a pointwise estimate of the kernels.** -/
theorem dominated_average (h : HasKernel J A K) (hK : ∀ x y, 0 ≤ K x y)
    (hact : Measurable (Function.uncurry act)) (hρ : ∀ g, MeasurePreserving (act g) ρ ρ)
    (hΘ : ∀ g f, (fun y ↦ J (Θ g f) (act g y)) =ᵐ[ρ] J f) (hc : Measurable c)
    (hc1 : ∀ g, ‖c g‖ ≤ 1) (hP : ∀ e f, ⟪e, P f⟫_ℂ = ∫ g, c g * ⟪e, Θ g f⟫_ℂ ∂ν)
    (hP₀ : ∀ e f, ⟪e, P₀ f⟫_ℂ = ∫ g, ⟪e, Θ g f⟫_ℂ ∂ν) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ∀ x y, ‖∫ g, c g * K x (act g y) ∂ν‖ ≤ ε * ∫ g, K x (act g y) ∂ν) {f f' : 𝓗}
    (hf : Dominated J f f') : Dominated J ((A * P) f) (((ε : ℂ) • (A * P₀)) f') := by
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨hf1, hf2⟩ := dominated_iff.1 hf
  have hf2 := mem_posCone_iff.1 hf2
  set M : X → X → ℝ := fun x y ↦ ∫ g, K x (act g y) ∂ν with hM
  have hM0 : ∀ x y, 0 ≤ M x y := fun x y ↦ integral_nonneg fun g ↦ hK _ _
  have hMm : ∀ x, Measurable (M x) := fun x ↦ by
    have h1 : Measurable fun q : X × 𝒢 ↦ K x (act q.2 q.1) :=
      h.measurable.comp (measurable_const.prodMk (hact.comp measurable_swap))
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hMC : ∀ x y, |M x y| ≤ C := fun x y ↦ by
    have h1 := norm_integral_le_of_norm_le_const (μ := ν) (f := fun g ↦ K x (act g y)) (C := C)
      (.of_forall fun g ↦ hC _ _)
    rwa [probReal_univ, mul_one] at h1
  have e1 := h.apply_average hact hρ hΘ hc hc1 hP f
  have e2 := h.apply_average (c := fun _ ↦ 1) hact hρ hΘ measurable_const (fun _ ↦ by simp)
    (fun e f ↦ by simpa only [one_mul] using hP₀ e f) f'
  -- the dominating function is real
  have e3 : ∀ x, ∫ y, (∫ g, (1 : ℂ) * K x (act g y) ∂ν) * J f' y ∂ρ =
      ((∫ y, M x y * (J f' y).re ∂ρ : ℝ) : ℂ) := fun x ↦ by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hf2] with y hy
    simp only [one_mul]
    have h1 : J f' y = ((J f' y).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.1 hy).2.symm
    rw [integral_complex_ofReal, Complex.ofReal_mul, ← h1]
  have e4 : J (((ε : ℂ) • (A * P₀)) f') =ᵐ[ρ] fun x ↦
      ((ε * ∫ y, M x y * (J f' y).re ∂ρ : ℝ) : ℂ) := by
    change J ((ε : ℂ) • (A * P₀) f') =ᵐ[ρ] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (ε : ℂ) (J ((A * P₀) f')), e2] with x h1 h2
    rw [h1, Pi.smul_apply, h2, e3, smul_eq_mul]
    push_cast
    rfl
  have hint : ∀ x, Integrable (fun y ↦ M x y * (J f' y).re) ρ := fun x ↦
    (integrable_coe (J f')).re.bdd_mul (hMm x).aestronglyMeasurable (.of_forall (hMC x))
  refine dominated_iff.2 ⟨?_, mem_posCone_iff.2 ?_⟩
  · filter_upwards [e1, e4] with x h1 h2
    rw [h1, h2, Complex.ofReal_re, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hint x).const_mul ε) ?_
    filter_upwards [hf1] with y hy
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul (hle x y) hy (norm_nonneg _) (mul_nonneg hε (hM0 x y))
  · filter_upwards [e4] with x h1
    rw [h1]
    refine Complex.zero_le_real.2 (mul_nonneg hε (integral_nonneg_of_ae ?_))
    filter_upwards [hf2] with y hy
    exact mul_nonneg (hM0 x y) (Complex.nonneg_iff.1 hy).1

end Average

end HasKernel

end LGT

end
