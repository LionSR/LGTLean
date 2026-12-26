/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MagneticConfinement
import LGTLean.Models.YangMills.ChargeSector
import LGTLean.Reduction.DominatedSlices
import LGTLean.Reduction.PathKernels
import LGTLean.Reduction.PathPolymers
import LGTLean.Reduction.StrongProductFormula

/-!
# Placeholder
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions Filter Topology
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c₀ : ℝ}

/-- The basis states have a dense span. -/
theorem ketL2_mem_closure {A : Type*} (f : ℓ²(A, ℂ)) :
    f ∈ closure (Submodule.span ℂ (Set.range fun k ↦ (ketL2 k : ℓ²(A, ℂ))) : Set ℓ²(A, ℂ)) :=
  mem_closure_of_tendsto (hasSum_smul_ketL2 f) (.of_forall fun F ↦ Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-! ### The heat kernel of a link -/

section Heat

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)
  (hinj : Function.Injective D)

include hT hinj

/-- The heat density is not negative, for any colour basis. -/
theorem IsLinkBasis.heatDensity_nonneg' {s : ℝ} (hs : 0 < s) (u : G) :
    0 ≤ heatDensity b hb.finite s u := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  exact heatDensity_nonneg hb.haarInner_eq
    (fun k ↦ by rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k) hT' hb.finite
    (hb.ev_nonneg_of_isColourBasis hT) (fun s hs ↦ summable_exp_ev hb hT hs) hTh hinj hs u

theorem IsLinkBasis.integral_heatDensity_mul_translate {s : ℝ} (hs : 0 < s) (f : Space D) (u : G) :
    ∫ v, (heatDensity b hb.finite s (u⁻¹ * v) : ℂ) * f.val v ∂μ =
      (diagonalEnd b (fun k ↦ (Real.exp (-(s * ev k)) : ℂ)) f).val u := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
  have hs1 : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) :=
    fun s hs ↦ summable_exp_ev hb hT hs
  rw [← integral_limitKernel_mul hb.haarInner_eq hcas hT' hb.finite (exp_weight_nonneg s)
    (hs1 s hs) f u]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  beta_reduce
  rw [kernel_eq hb.haarInner_eq hcas hT' hb.finite (hb.ev_nonneg_of_isColourBasis hT) hs1 hTh hinj
    hs, ← heatDensity_inv hb.haarInner_eq hcas hT' hb.finite hs1 hs (u⁻¹ * v), _root_.mul_inv_rev,
    inv_inv]

/-- The semigroup property, for the kernel of two points. -/
theorem IsLinkBasis.heatDensity_add_translate {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : G) :
    heatDensity b hb.finite (s + t) (x⁻¹ * y) =
      ∫ z, heatDensity b hb.finite s (x⁻¹ * z) * heatDensity b hb.finite t (z⁻¹ * y) ∂μ := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  rw [heatDensity_add hb.haarInner_eq
    (fun k ↦ by rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k) hT' hb.finite
    (hb.ev_nonneg_of_isColourBasis hT) (fun s hs ↦ summable_exp_ev hb hT hs) hTh hinj hs ht,
    ← integral_mul_left_eq_self _ x⁻¹]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  beta_reduce
  congr 2
  group

/-- **The heat density is close to one for long times**: `|p_s - 1| ≤ M e^{-s c₀}`, `s ≥ 1`. -/
theorem IsLinkBasis.exists_abs_heatDensity_sub_one_le :
    ∃ M : ℝ, 0 < M ∧ ∀ s, 1 ≤ s → ∀ u,
      |heatDensity b hb.finite s u - 1| ≤ M * Real.exp (-(s * c₀)) := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
  have hs1 : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) :=
    fun s hs ↦ summable_exp_ev hb hT hs
  obtain ⟨M, hM, h⟩ := exists_sum_excited_le hb hT
  refine ⟨M, hM, fun s hs u ↦ ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have hs2 : 0 < s / 2 := by positivity
  set p := heatDensity b hb.finite (s / 2) with hp
  have hpc : Continuous p := continuous_heatDensity hb.haarInner_eq hcas hT' hb.finite hs1 hs2
  have hint : ∀ {f : G → ℝ}, Continuous f → Integrable f μ := fun hf ↦
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp1 : ∫ y, p y ∂μ = 1 := integral_heatDensity hb.haarInner_eq hcas hT' hb.finite
    (hb.ev_nonneg_of_isColourBasis hT) hs1 hTh hinj hs2
  have hinv : ∀ y, p y⁻¹ = p y := heatDensity_inv hb.haarInner_eq hcas hT' hb.finite hs1 hs2
  have hflip : ∀ v y, p (y⁻¹ * v) = p (v⁻¹ * y) := fun v y ↦ by
    rw [← hinv, _root_.mul_inv_rev, inv_inv]
  have htr : ∀ v, ∫ y, p (y⁻¹ * v) ∂μ = 1 := fun v ↦ by
    simp only [hflip v]
    rw [integral_mul_left_eq_self p v⁻¹, hp1]
  -- the square of the density without its mean
  have key : ∀ v, heatDensity b hb.finite s v - 1 = ∫ y, (p y - 1) * (p (y⁻¹ * v) - 1) ∂μ :=
    fun v ↦ by
      have h1 := heatDensity_add hb.haarInner_eq hcas hT' hb.finite
        (hb.ev_nonneg_of_isColourBasis hT) hs1 hTh hinj hs2 hs2 v
      rw [add_halves] at h1
      have c1 : Continuous fun y ↦ p (y⁻¹ * v) := hpc.comp (continuous_inv.mul continuous_const)
      have h2 : ∀ y, (p y - 1) * (p (y⁻¹ * v) - 1) =
          (p y * p (y⁻¹ * v) - p y) - (p (y⁻¹ * v) - 1) := fun y ↦ by ring
      simp only [h2]
      have c2 : Continuous fun y ↦ p y * p (y⁻¹ * v) := hpc.mul c1
      have i1 : Integrable (fun y ↦ p y * p (y⁻¹ * v) - p y) μ := hint (c2.sub hpc)
      have i2 : Integrable (fun y ↦ p (y⁻¹ * v) - 1) μ := hint (c1.sub continuous_const)
      rw [integral_sub i1 i2, integral_sub (hint c2) (hint hpc),
        integral_sub (hint c1) (integrable_const _), hp1, htr, ← h1]
      simp
  have hsq : ∀ v, ∫ y, (p (y⁻¹ * v) - 1) ^ 2 ∂μ = heatDensity b hb.finite s 1 - 1 := fun v ↦ by
    simp only [hflip v]
    rw [key, integral_mul_left_eq_self (fun y ↦ (p y - 1) ^ 2) v⁻¹]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    beta_reduce
    rw [mul_one, hinv, sq]
  have hle : |heatDensity b hb.finite s u - 1| ≤ heatDensity b hb.finite s 1 - 1 := by
    have c1 : ∀ v, Continuous fun y ↦ p (y⁻¹ * v) := fun v ↦
      hpc.comp (continuous_inv.mul continuous_const)
    have h1 : ∀ y, ‖(p y - 1) * (p (y⁻¹ * u) - 1)‖ ≤
        ((p (y⁻¹ * 1) - 1) ^ 2 + (p (y⁻¹ * u) - 1) ^ 2) / 2 := fun y ↦ by
      rw [mul_one, hinv, Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|p y - 1| - |p (y⁻¹ * u) - 1|), sq_abs (p y - 1),
        sq_abs (p (y⁻¹ * u) - 1)]
    have i1 : ∀ v, Integrable (fun y ↦ (p (y⁻¹ * v) - 1) ^ 2) μ := fun v ↦
      hint (((c1 v).sub continuous_const).pow 2)
    rw [key u, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (((i1 1).add (i1 u)).div_const 2)
      (.of_forall h1)).trans_eq ?_
    rw [integral_div]
    change (∫ y, ((p (y⁻¹ * 1) - 1) ^ 2 + (p (y⁻¹ * u) - 1) ^ 2) ∂μ) / 2 = _
    rw [integral_add (i1 1) (i1 u), hsq, hsq]
    ring
  refine hle.trans ?_
  rw [heatDensity_one hb.haarInner_eq hcas hT' hb.finite hs1 hs0, sub_le_iff_le_add]
  refine (hs1 s hs0).tsum_le_of_sum_le fun F ↦ ?_
  have h2 := h s hs (F.erase o) (Finset.notMem_erase o F)
  have h3 : ∑ k ∈ F, Real.exp (-(s * ev k)) ≤
      Real.exp (-(s * ev o)) + ∑ k ∈ F.erase o, Real.exp (-(s * ev k)) := by
    by_cases ho : o ∈ F
    · exact (Finset.add_sum_erase F _ ho).ge
    · rw [Finset.erase_eq_of_notMem ho]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [hb.ev_vacuum, mul_zero, neg_zero, Real.exp_zero] at h3
  linarith

/-- **The kernel of `e^{-Σ_e s_e E_e²}`** is the product of the heat kernels of the links. -/
theorem IsLinkBasis.hasKernel_heat {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) {s : E → ℝ} (hs : ∀ e, 0 < s e)
    {A : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hA : ∀ f k, A f k = Real.exp (-∑ e, s e * ev (k e)) * f k) :
    HasKernel J A fun x y ↦ ∏ e, heatDensity b hb.finite (s e) ((x e)⁻¹ * y e) := by
  classical
  have := secondCountableTopology hD hinj
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
  have hs1 : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) :=
    fun s hs ↦ summable_exp_ev hb hT hs
  have hpc : ∀ e, Continuous (heatDensity b hb.finite (s e)) := fun e ↦
    continuous_heatDensity hb.haarInner_eq hcas hT' hb.finite hs1 (hs e)
  have hp0 := fun e ↦ hb.heatDensity_nonneg' hT hinj (hs e)
  refine .of_span (e := fun k ↦ (ketL2 k : ConfigL2 E κ))
    (Finset.measurable_prod _ fun e _ ↦ (hpc e).measurable.comp
      (((measurable_pi_apply e).comp measurable_fst).inv.mul
        ((measurable_pi_apply e).comp measurable_snd)))
    ⟨∏ e, heatDensity b hb.finite (s e) 1, fun x y ↦ ?_⟩ ketL2_mem_closure fun k ↦ ?_
  · rw [abs_of_nonneg (Finset.prod_nonneg fun e _ ↦ hp0 e _)]
    exact Finset.prod_le_prod₀ (fun e _ ↦ hp0 e _) fun e _ ↦
      heatDensity_le_one hb.haarInner_eq hcas hT' hb.finite hs1 (hs e) _
  · have hwave : J (ketL2 k) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ ∏ e, (b (k e)).val (u e) := by
      rw [← toL2_basis_eq_ketL2 (b := configBasis b V E), hJ]
      filter_upwards [coeFn_waveLp (μ := μ) hD (configBasis b V E k)] with u h1
      rw [h1, wave_configBasis]
    have hAk : A (ketL2 k) = (Real.exp (-∑ e, s e * ev (k e)) : ℂ) • ketL2 k := by
      refine lp.ext (funext fun l ↦ ?_)
      rw [hA]
      change _ = (Real.exp (-∑ e, s e * ev (k e)) : ℂ) * ketL2 k l
      by_cases h : l = k
      · rw [h]
      · rw [ketL2_apply, ite_eq_right h, mul_zero, mul_zero]
    rw [hAk, map_smul]
    filter_upwards [hwave, Lp.coeFn_smul (Real.exp (-∑ e, s e * ev (k e)) : ℂ) (J (ketL2 k))]
      with x h1 h2
    rw [h2, Pi.smul_apply, h1, smul_eq_mul]
    have h3 : ∫ y, ((∏ e, heatDensity b hb.finite (s e) ((x e)⁻¹ * y e) : ℝ) : ℂ) * J (ketL2 k) y
        ∂Measure.pi (fun _ : E ↦ μ) = ∫ y, ∏ e, ((heatDensity b hb.finite (s e)
          ((x e)⁻¹ * y e) : ℂ) * (b (k e)).val (y e)) ∂Measure.pi (fun _ : E ↦ μ) := by
      refine integral_congr_ae ?_
      filter_upwards [hwave] with y h4
      rw [h4, Finset.prod_mul_distrib]
      push_cast
      rfl
    rw [h3, integral_fintype_prod_eq_prod (𝕜 := ℂ) (f := fun e v ↦
      (heatDensity b hb.finite (s e) ((x e)⁻¹ * v) : ℂ) * (b (k e)).val v)]
    have h4 : ∀ e, ∫ v, (heatDensity b hb.finite (s e) ((x e)⁻¹ * v) : ℂ) * (b (k e)).val v ∂μ =
        (Real.exp (-(s e * ev (k e))) : ℂ) * (b (k e)).val (x e) := fun e ↦ by
      rw [hb.integral_heatDensity_mul_translate hT hinj (hs e), diagonalEnd_basis]
      rfl
    simp only [h4]
    rw [Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    push_cast
    rfl

end Heat

end YangMills

end LGT

end
