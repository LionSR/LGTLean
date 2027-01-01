/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelReflection

/-!
# The partition function of a spin model of a positive kernel

For the weight `W(g) = Π_{(x, y)} K(g_x, g_y)` of a kernel with `∫ K(x, y) dμ(y) = 1`
(`LGT.IsLinkKernel`), `K ≤ M`:

* the product over the links of a forest has the integral one (`LGT.IsLinkKernel.integral_forest`);
* if `K ≤ η M` on the links of a set `B`, the integral of `W` over these configurations is at most
  `M^a η^b`, with the numbers `a` of the links outside a forest and `b` of those that are also in
  `B` (`LGT.IsLinkKernel.integral_bad_le`);
* if `K ≥ k` on a set of measure `v`, then `∫ W ≥ v^{|V|} k^{|E|}`
  (`LGT.IsLinkKernel.le_integral_kernelWeight`).

The file mentions no gauge theory and belongs in QICLean.
-/

open MeasureTheory Finset Function

noncomputable section

namespace LGT

variable {X V E : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K κ : X → X → ℝ} [Fintype V] [DecidableEq V]

/-- **One variable is integrated first.** -/
theorem integral_update (y : V) {f : (V → X) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ g, |f g| ≤ C) :
    ∫ g, f g ∂Measure.pi (fun _ : V ↦ μ) =
      ∫ g, ∫ t, f (update g y t) ∂μ ∂Measure.pi fun _ : V ↦ μ := by
  obtain ⟨C, hC⟩ := hfb
  set π := Measure.pi fun _ : V ↦ μ with hπ
  have hm : Measurable fun p : (V → X) × X ↦ update p.1 y p.2 := by
    refine Measurable.of_eval fun x ↦ ?_
    by_cases hx : x = y
    · subst hx
      simpa using measurable_snd
    · simp only [update_of_ne hx]
      exact (measurable_pi_apply x).comp measurable_fst
  have hmp : MeasurePreserving (fun p : (V → X) × X ↦ update p.1 y p.2) (π.prod μ) π := by
    refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have h1 : (fun p : (V → X) × X ↦ update p.1 y p.2) ⁻¹' Set.univ.pi s =
        (Set.univ.pi (update s y Set.univ)) ×ˢ s y := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun x ↦ ?_, by simpa using h y⟩
        by_cases hx : x = y
        · subst hx
          simp
        · have := h x
          rw [update_of_ne hx] at this ⊢
          exact this
      · rintro ⟨h1, h2⟩ x
        by_cases hx : x = y
        · subst hx
          simpa using h2
        · have := h1 x
          rw [update_of_ne hx] at this ⊢
          exact this
    rw [h1, Measure.prod_prod, Measure.pi_pi, ← mul_prod_erase univ _ (mem_univ y),
      ← mul_prod_erase univ (fun x ↦ μ (s x)) (mem_univ y), update_self, measure_univ, one_mul,
      mul_comm]
    congr 1
    exact prod_congr rfl fun x hx ↦ by rw [update_of_ne (ne_of_mem_erase hx)]
  have h1 := hmp.map_eq
  have hint : Integrable (fun p : (V → X) × X ↦ f (update p.1 y p.2)) (π.prod μ) :=
    Integrable.of_bound (hf.comp hm).aestronglyMeasurable C (.of_forall fun p ↦ hC _)
  calc ∫ g, f g ∂π = ∫ g, f g ∂(π.prod μ).map fun p : (V → X) × X ↦ update p.1 y p.2 := by rw [h1]
    _ = ∫ p, f (update p.1 y p.2) ∂π.prod μ :=
        integral_map hm.aemeasurable hf.aestronglyMeasurable
    _ = _ := integral_prod _ hint

namespace IsLinkKernel

variable (hK : IsLinkKernel μ K κ)

include hK

theorem exists_bound : ∃ C, 1 ≤ C ∧ ∀ x y, K x y ≤ C := by
  obtain ⟨C, hC⟩ := hK.bounded
  refine ⟨max (C * C) 1, le_max_right _ _, fun x y ↦ ?_⟩
  refine le_trans ?_ (le_max_left _ _)
  rw [hK.factor]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C * C) (.of_forall fun u ↦ ?_)).trans (by simp)
  rw [norm_mul]
  exact mul_le_mul (hC _ _) (hC _ _) (norm_nonneg _) ((abs_nonneg _).trans (hC x u))

omit [DecidableEq V] in
theorem measurable_prod_kernel (src dst : E → V) (T : Finset E) :
    Measurable fun g : V → X ↦ ∏ e ∈ T, K (g (src e)) (g (dst e)) :=
  Finset.measurable_prod _ fun e _ ↦ measurable_comp_eval hK.measurable_kernel _ _

omit [Fintype V] [DecidableEq V] in
theorem exists_abs_prod_le (src dst : E → V) (T : Finset E) :
    ∃ C, ∀ g : V → X, |∏ e ∈ T, K (g (src e)) (g (dst e))| ≤ C := by
  obtain ⟨C, hC1, hC⟩ := hK.exists_bound
  refine ⟨C ^ #T, fun g ↦ ?_⟩
  rw [abs_of_nonneg (prod_nonneg fun _ _ ↦ hK.nonneg _ _)]
  exact (prod_le_prod₀ (fun _ _ ↦ hK.nonneg _ _) fun _ _ ↦ hC _ _).trans_eq (by simp)

/-- **The links of a forest integrate to one**: every link goes from a vertex of lower to a vertex
of higher rank, and no two links end at the same vertex. -/
theorem integral_forest [DecidableEq E] {src dst : E → V} {rk : V → ℕ} {T : Finset E}
    (h1 : ∀ e ∈ T, rk (src e) < rk (dst e)) (h2 : Set.InjOn dst T) :
    ∫ g, ∏ e ∈ T, K (g (src e)) (g (dst e)) ∂Measure.pi (fun _ : V ↦ μ) = 1 := by
  induction T using Finset.induction_on_max_value (fun e ↦ rk (dst e)) with
  | empty => simp
  | insert a s ha hmax ih =>
    have h3 : ∀ e ∈ s, src e ≠ dst a := fun e he h ↦ by
      have h4 := h1 e (mem_insert_of_mem he)
      rw [h] at h4
      exact absurd (hmax e he) (not_le.2 h4)
    have h4 : ∀ e ∈ s, dst e ≠ dst a := fun e he h ↦ by
      have h5 := h2 (mem_coe.2 (mem_insert_of_mem he)) (mem_coe.2 (mem_insert_self _ _)) h
      exact ha (h5 ▸ he)
    have h5 : src a ≠ dst a := fun h ↦ by
      have h6 := h1 a (mem_insert_self _ _)
      rw [h] at h6
      exact lt_irrefl _ h6
    rw [integral_update (dst a) (hK.measurable_prod_kernel src dst _)
      (hK.exists_abs_prod_le src dst _), ← ih (fun e he ↦ h1 e (mem_insert_of_mem he))
        (h2.mono (coe_subset.2 (subset_insert _ _)))]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    have h6 : ∀ t, ∏ e ∈ insert a s, K (update g (dst a) t (src e)) (update g (dst a) t (dst e)) =
        K (g (src a)) t * ∏ e ∈ s, K (g (src e)) (g (dst e)) := fun t ↦ by
      rw [prod_insert ha, update_self, update_of_ne h5]
      congr 1
      exact prod_congr rfl fun e he ↦ by rw [update_of_ne (h3 e he), update_of_ne (h4 e he)]
    simp only [h6]
    rw [integral_mul_const, hK.integral_eq_one, one_mul]

/-- **Bad links.** The integral of the weight over the configurations with `K ≤ η M` on the links of
`B`, for a forest `T`. -/
theorem integral_bad_le [Fintype E] [DecidableEq E] {src dst : E → V} {rk : V → ℕ} {T : Finset E}
    (h1 : ∀ e ∈ T, rk (src e) < rk (dst e)) (h2 : Set.InjOn dst T) {M η : ℝ} (hM : 0 ≤ M)
    (hKM : ∀ x y, K x y ≤ M) (hη : 0 ≤ η) {B : Finset E} {f : (V → X) → ℝ} (hf : Measurable f)
    (hf0 : ∀ g, 0 ≤ f g) (hf1 : ∀ g, f g ≤ 1)
    (hB : ∀ g, f g ≠ 0 → ∀ e ∈ B, K (g (src e)) (g (dst e)) ≤ η * M) :
    ∫ g, f g * kernelWeight K src dst g ∂Measure.pi (fun _ : V ↦ μ) ≤
      M ^ #(univ \ T) * η ^ #(B \ T) := by
  set A := M ^ #(univ \ T) * η ^ #(B \ T) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ g, f g * kernelWeight K src dst g ≤
      A * ∏ e ∈ T, K (g (src e)) (g (dst e)) := fun g ↦ by
    have hP : 0 ≤ ∏ e ∈ T, K (g (src e)) (g (dst e)) := prod_nonneg fun _ _ ↦ hK.nonneg _ _
    by_cases hg : f g = 0
    · rw [hg, zero_mul]
      exact mul_nonneg hA0 hP
    refine (mul_le_of_le_one_left (hK.kernelWeight_nonneg _ _ g) (hf1 g)).trans ?_
    rw [kernelWeight, ← prod_sdiff (subset_univ T)]
    refine mul_le_mul_of_nonneg_right ?_ hP
    calc ∏ e ∈ univ \ T, K (g (src e)) (g (dst e)) ≤
          ∏ e ∈ univ \ T, M * (if e ∈ B then η else 1) := by
          refine prod_le_prod₀ (fun _ _ ↦ hK.nonneg _ _) fun e _ ↦ ?_
          split_ifs with he
          · exact (hB g hg e he).trans_eq (mul_comm _ _)
          · exact (hKM _ _).trans_eq (mul_one _).symm
      _ = A := by
          rw [prod_mul_distrib, prod_const, ← prod_filter, prod_const]
          congr 3
          ext e
          simp [and_comm]
  have hTb := hK.exists_abs_prod_le (V := V) src dst T
  have hWb := hK.exists_abs_prod_le (V := V) src dst univ
  obtain ⟨C, hC⟩ := hTb
  obtain ⟨C', hC'⟩ := hWb
  have hi1 : Integrable (fun g ↦ A * ∏ e ∈ T, K (g (src e)) (g (dst e)))
      (Measure.pi fun _ : V ↦ μ) :=
    (Integrable.of_bound (hK.measurable_prod_kernel src dst T).aestronglyMeasurable C
      (.of_forall fun g ↦ hC g)).const_mul A
  have hi2 : Integrable (fun g ↦ f g * kernelWeight K src dst g) (Measure.pi fun _ : V ↦ μ) := by
    refine Integrable.of_bound
      (hf.mul (hK.measurable_kernelWeight src dst)).aestronglyMeasurable C' (.of_forall fun g ↦ ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hC' g)
    rw [Real.norm_of_nonneg (hf0 g)]
    exact hf1 g
  calc _ ≤ ∫ g, A * ∏ e ∈ T, K (g (src e)) (g (dst e)) ∂Measure.pi (fun _ : V ↦ μ) :=
        integral_mono hi2 hi1 hpt
    _ = A := by rw [integral_const_mul, hK.integral_forest h1 h2, mul_one]

/-- **The partition function from below.** -/
theorem le_integral_kernelWeight [Fintype E] {src dst : E → V} {S : Set X} (hS : MeasurableSet S)
    {v k : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ μ.real S) (hk0 : 0 ≤ k) (hk : ∀ x ∈ S, ∀ y ∈ S, k ≤ K x y) :
    v ^ Fintype.card V * k ^ Fintype.card E ≤
      ∫ g, kernelWeight K src dst g ∂Measure.pi fun _ : V ↦ μ := by
  classical
  have hSm : MeasurableSet (Set.univ.pi fun _ : V ↦ S) := MeasurableSet.univ_pi fun _ ↦ hS
  obtain ⟨C, hC⟩ := hK.exists_abs_prod_le (V := V) src dst univ
  have hW : Integrable (kernelWeight K src dst) (Measure.pi fun _ : V ↦ μ) :=
    Integrable.of_bound (hK.measurable_kernelWeight src dst).aestronglyMeasurable C
      (.of_forall fun g ↦ hC g)
  have h1 : ∫ g, (Set.univ.pi fun _ : V ↦ S).indicator (fun _ ↦ k ^ Fintype.card E) g
      ∂Measure.pi (fun _ : V ↦ μ) = μ.real S ^ Fintype.card V * k ^ Fintype.card E := by
    rw [integral_indicator_const _ hSm, smul_eq_mul, Measure.real, Measure.pi_pi, prod_const,
      ENNReal.toReal_pow, card_univ]
    rfl
  calc _ ≤ μ.real S ^ Fintype.card V * k ^ Fintype.card E := by gcongr
    _ = _ := h1.symm
    _ ≤ _ := by
        refine integral_mono ((integrable_const _).indicator hSm) hW fun g ↦ ?_
        by_cases hg : g ∈ Set.univ.pi fun _ : V ↦ S
        · rw [Set.indicator_of_mem hg, kernelWeight, ← card_univ, ← prod_const]
          exact prod_le_prod₀ (fun _ _ ↦ hk0) fun e _ ↦
            hk _ (hg _ (Set.mem_univ _)) _ (hg _ (Set.mem_univ _))
        · rw [Set.indicator_of_notMem hg]
          exact hK.kernelWeight_nonneg _ _ g

end IsLinkKernel

end LGT
