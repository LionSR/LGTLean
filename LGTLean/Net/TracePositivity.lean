/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The trace of an operator that is positive on the indicator functions

Let `ρ` be a finite measure and let `A = ∑_k w_k |ψ_k⟩⟨χ_k|` be an operator on `L²(ρ)` with
`∑_k |w_k| < ∞` and bounded families of vectors `ψ_k`, `χ_k`. If `⟨1_S, A 1_S⟩ ≥ 0` for every
measurable set `S`, then `Tr A = ∑_k w_k ⟨χ_k, ψ_k⟩ ≥ 0`
(`LGT.tsum_inner_nonneg_of_indicator`).

*Proof.* For a partition of the space into finitely many sets `S_i` let `P` be the projection onto
the functions that are constant on the sets. `Tr (P A) = ∑_i ⟨1_i, A 1_i⟩ / ρ(S_i) ≥ 0`. For any
finite number of the vectors `ψ_k` there is a partition with `P ψ_k` close to `ψ_k`, since the
simple functions are dense, and the other terms are small.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexOrder

noncomputable section

universe v

namespace LGT

/-! ### Finite orthonormal families -/

section Projection

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The projection onto the span of finitely many orthonormal vectors moves `φ` by at most twice the
distance to the span. -/
theorem norm_sub_sum_inner_le {e : ι → H} (he : Orthonormal ℂ e) (F : Finset ι) (φ : H)
    (c : ι → ℂ) :
    ‖φ - ∑ i ∈ F, ⟪e i, φ⟫_ℂ • e i‖ ≤ 2 * ‖φ - ∑ i ∈ F, c i • e i‖ := by
  classical
  set s := ∑ i ∈ F, c i • e i with hs
  have h1 : ∀ x : H, ‖∑ i ∈ F, ⟪e i, x⟫_ℂ • e i‖ ≤ ‖x‖ := fun x ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h2 := he.sum_inner_products_le (x := x) (s := F)
    refine le_trans ?_ h2
    have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i ∈ F, ⟪e i, x⟫_ℂ • e i)
    rw [he.inner_sum] at h3
    have h4 : ∀ i, (starRingEnd ℂ) ⟪e i, x⟫_ℂ * ⟪e i, x⟫_ℂ = ((‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
      fun i ↦ by rw [Complex.conj_mul']; push_cast; rfl
    simp only [h4] at h3
    refine le_of_eq (Complex.ofReal_injective ?_)
    rw [← Complex.ofReal_sum] at h3
    push_cast at h3 ⊢
    exact h3.symm
  have h2 : ∑ i ∈ F, ⟪e i, s⟫_ℂ • e i = s := by
    rw [hs]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [he.inner_right_sum _ hi]
  have h3 : φ - ∑ i ∈ F, ⟪e i, φ⟫_ℂ • e i = (φ - s) - ∑ i ∈ F, ⟪e i, φ - s⟫_ℂ • e i := by
    simp only [inner_sub_right, sub_smul, Finset.sum_sub_distrib, h2]
    abel
  rw [h3, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add_right (h1 _) _)

end Projection

section Trace

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]

/-- The indicator function of a measurable set in `L²`. -/
def indicatorL2 (ρ : Measure X) [IsFiniteMeasure ρ] {S : Set X} (hS : MeasurableSet S) :
    Lp ℂ 2 ρ := indicatorConstLp 2 hS (measure_ne_top ρ S) 1

theorem inner_indicatorL2_indicatorL2 {S S' : Set X} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') :
    ⟪indicatorL2 ρ hS, indicatorL2 ρ hS'⟫_ℂ = ((ρ.real (S ∩ S') : ℝ) : ℂ) := by
  rw [indicatorL2, indicatorL2, L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  rfl

/-! ### The cone of the functions that are not negative -/

section Cone

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- **The vectors whose functions are not negative**, for an identification `J` of a Hilbert space
with `L²(ρ)`. The condition is tested on the indicator functions. -/
def posCone (J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ) : Set 𝓗 :=
  {φ | ∀ (S : Set X) (hS : MeasurableSet S), 0 ≤ ⟪indicatorL2 ρ hS, J φ⟫_ℂ}

variable {J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ}

theorem isClosed_posCone : IsClosed (posCone J) := by
  simp only [posCone, Set.ofPred_forall]
  refine isClosed_iInter fun S ↦ isClosed_iInter fun hS ↦ ?_
  have h1 : Continuous fun φ : 𝓗 ↦ ⟪indicatorL2 ρ hS, J φ⟫_ℂ :=
    continuous_const.inner J.continuous
  exact isClosed_Ici.preimage h1

theorem add_mem_posCone {x y : 𝓗} (hx : x ∈ posCone J) (hy : y ∈ posCone J) :
    x + y ∈ posCone J := fun S hS ↦ by
  rw [map_add, inner_add_right]
  exact add_nonneg (hx S hS) (hy S hS)

theorem smul_mem_posCone {r : ℝ} (hr : 0 ≤ r) {x : 𝓗} (hx : x ∈ posCone J) :
    (r : ℂ) • x ∈ posCone J := fun S hS ↦ by
  rw [map_smul, inner_smul_right]
  exact mul_nonneg (by exact_mod_cast hr) (hx S hS)

theorem inner_indicatorL2 {S : Set X} (hS : MeasurableSet S) (f : Lp ℂ 2 ρ) :
    ⟪indicatorL2 ρ hS, f⟫_ℂ = ∫ u in S, f u ∂ρ :=
  L2.inner_indicatorConstLp_one hS _ _

/-- The vectors of the cone are those with a function that is not negative almost everywhere. -/
theorem mem_posCone_iff {φ : 𝓗} : φ ∈ posCone J ↔ ∀ᵐ u ∂ρ, 0 ≤ J φ u := by
  have hint : Integrable (J φ) ρ := (Lp.memLp (J φ)).integrable one_le_two
  constructor
  · intro h
    have h1 : ∀ᵐ u ∂ρ, 0 ≤ (J φ u).re := by
      refine ae_nonneg_of_forall_setIntegral_nonneg hint.re fun S hS _ ↦ ?_
      have h2 := h S hS
      rw [inner_indicatorL2] at h2
      have h3 := (Complex.le_def.1 h2).1
      rw [Complex.zero_re] at h3
      exact h3.trans_eq (integral_re hint.integrableOn).symm
    have h2 : (fun u ↦ (J φ u).im) =ᵐ[ρ] 0 := by
      refine hint.im.ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ ↦ ?_
      have h2 := h S hS
      rw [inner_indicatorL2] at h2
      have h3 := (Complex.le_def.1 h2).2
      rw [Complex.zero_im] at h3
      exact (integral_im hint.integrableOn).trans h3.symm
    filter_upwards [h1, h2] with u h3 h4
    exact Complex.le_def.2 ⟨h3, h4.symm⟩
  · intro h S hS
    rw [inner_indicatorL2]
    exact integral_nonneg_of_ae (ae_restrict_of_ae h)

/-- The indicator functions are in the cone. -/
theorem symm_indicatorL2_mem_posCone {S : Set X} (hS : MeasurableSet S) :
    J.symm (indicatorL2 ρ hS) ∈ posCone J := fun S' hS' ↦ by
  rw [J.apply_symm_apply, inner_indicatorL2_indicatorL2]
  exact_mod_cast measureReal_nonneg

end Cone

/-- **Finitely many vectors are close to functions that are constant on the sets of one partition**:
there are finitely many multiples of indicator functions that are orthonormal, such that the
projection onto their span moves all of the vectors by at most `ε`. -/
theorem exists_partition {η : Type v} (F : Finset η) (ψ : η → Lp ℂ 2 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type v) (I : Finset ι) (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i)) (r : ι → ℝ),
      Orthonormal ℂ (fun i ↦ (r i : ℂ) • indicatorL2 ρ (hS i)) ∧
      ∀ k ∈ F, ‖ψ k - ∑ i ∈ I, ⟪(r i : ℂ) • indicatorL2 ρ (hS i), ψ k⟫_ℂ •
        (r i : ℂ) • indicatorL2 ρ (hS i)‖ ≤ ε := by
  classical
  -- simple functions close to the vectors
  have h1 : ∀ k, ∃ σ : Lp.simpleFunc ℂ 2 ρ, ‖ψ k - (σ : Lp ℂ 2 ρ)‖ < ε / 2 := fun k ↦ by
    obtain ⟨σ, hσ⟩ := (Lp.simpleFunc.denseRange (E := ℂ) (μ := ρ) (p := 2)
      ENNReal.ofNat_ne_top).exists_dist_lt (ψ k) (half_pos hε)
    exact ⟨σ, by rwa [← dist_eq_norm]⟩
  choose σ hσ using h1
  set τ : η → SimpleFunc X ℂ := fun k ↦ Lp.simpleFunc.toSimpleFunc (σ k) with hτ
  -- the common partition
  set S : ({k // k ∈ F} → ℂ) → Set X := fun y ↦ ⋂ k, τ k.val ⁻¹' {y k} with hSdef
  have hSm : ∀ y, MeasurableSet (S y) := fun y ↦
    MeasurableSet.iInter fun k ↦ (τ k.val).measurableSet_fiber _
  set Y : Finset ({k // k ∈ F} → ℂ) := Fintype.piFinset fun k ↦ (τ k.val).range with hY
  have hdisj : ∀ y y', y ≠ y' → S y ∩ S y' = ∅ := fun y y' hne ↦ by
    ext x
    simp only [hSdef, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h2 h3 ↦ hne (funext fun k ↦ (h2 k).symm.trans (h3 k))
  -- the simple functions are combinations of the indicator functions
  have hcomb : ∀ k (hk : k ∈ F), (σ k : Lp ℂ 2 ρ) =
      ∑ y ∈ Y, y ⟨k, hk⟩ • indicatorL2 ρ (hSm y) := fun k hk ↦ by
    refine Lp.ext ?_
    have h2 : ⇑(∑ y ∈ Y, y ⟨k, hk⟩ • indicatorL2 ρ (hSm y)) =ᵐ[ρ]
        fun x ↦ ∑ y ∈ Y, y ⟨k, hk⟩ * (S y).indicator (fun _ ↦ (1 : ℂ)) x := by
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      have h3 : ∀ y ∈ Y, ⇑(y ⟨k, hk⟩ • indicatorL2 ρ (hSm y)) =ᵐ[ρ]
          fun x ↦ y ⟨k, hk⟩ * (S y).indicator (fun _ ↦ (1 : ℂ)) x := fun y _ ↦ by
        filter_upwards [Lp.coeFn_smul (y ⟨k, hk⟩) (indicatorL2 ρ (hSm y)),
          indicatorConstLp_coeFn (p := 2) (hs := hSm y) (hμs := measure_ne_top ρ _) (c := (1 : ℂ))]
          with x h4 h5
        rw [h4, Pi.smul_apply, indicatorL2, h5, smul_eq_mul]
      have h4 := (Finset.eventually_all Y).2 h3
      filter_upwards [h4] with x hx
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl hx
    refine (Lp.simpleFunc.toSimpleFunc_eq_toFun (σ k)).symm.trans (Filter.EventuallyEq.trans
      (.of_forall fun x ↦ ?_) h2.symm)
    have h5 : (fun j : {k // k ∈ F} ↦ τ j.val x) ∈ Y :=
      Fintype.mem_piFinset.2 fun j ↦ SimpleFunc.mem_range_self _ _
    rw [Finset.sum_eq_single_of_mem _ h5 fun y _ hy ↦ ?_]
    · rw [Set.indicator_of_mem (Set.mem_iInter.2 fun j ↦ rfl), mul_one]
    · rw [Set.indicator_of_notMem (fun h6 ↦ hy (funext fun j ↦ ?_)), mul_zero]
      exact (Set.mem_iInter.1 h6 j).symm
  -- the sets of positive measure
  have hnull : ∀ y, ρ.real (S y) = 0 → indicatorL2 ρ (hSm y) = 0 := fun y hy ↦ by
    have h2 := inner_indicatorL2_indicatorL2 (ρ := ρ) (hSm y) (hSm y)
    rw [Set.inter_self, hy, Complex.ofReal_zero, inner_self_eq_zero] at h2
    exact h2
  have horth : Orthonormal ℂ fun y : {y // ρ.real (S y) ≠ 0} ↦
      (((√(ρ.real (S y.val)))⁻¹ : ℝ) : ℂ) • indicatorL2 ρ (hSm y.val) := by
    refine ⟨fun y ↦ ?_, fun y y' hne ↦ ?_⟩
    · have hpos : 0 < ρ.real (S y.val) := lt_of_le_of_ne measureReal_nonneg (Ne.symm y.property)
      have h2 := inner_indicatorL2_indicatorL2 (ρ := ρ) (hSm y.val) (hSm y.val)
      rw [Set.inter_self, inner_self_eq_norm_sq_to_K] at h2
      have h3 : ‖indicatorL2 ρ (hSm y.val)‖ ^ 2 = ρ.real (S y.val) := by
        refine Complex.ofReal_injective ?_
        push_cast
        exact h2
      have h4 : ‖indicatorL2 ρ (hSm y.val)‖ = √(ρ.real (S y.val)) := by
        rw [← h3, Real.sqrt_sq (norm_nonneg _)]
      rw [norm_smul, h4, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne']
    · have h2 : S y.val ∩ S y'.val = ∅ := hdisj _ _ fun h3 ↦ hne (Subtype.ext h3)
      change ⟪(((√(ρ.real (S y.val)))⁻¹ : ℝ) : ℂ) • indicatorL2 ρ (hSm y.val),
        (((√(ρ.real (S y'.val)))⁻¹ : ℝ) : ℂ) • indicatorL2 ρ (hSm y'.val)⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, inner_indicatorL2_indicatorL2, h2, measureReal_empty,
        Complex.ofReal_zero, mul_zero, mul_zero]
  refine ⟨{y // ρ.real (S y) ≠ 0}, Y.subtype _, fun y ↦ S y.val,
    fun y ↦ hSm y.val, fun y ↦ (√(ρ.real (S y.val)))⁻¹, horth, fun k hk ↦ ?_⟩
  -- the simple function is in the span
  have h2 : (σ k : Lp ℂ 2 ρ) = ∑ y ∈ Y.subtype fun y ↦ ρ.real (S y) ≠ 0,
      (y.val ⟨k, hk⟩ * √(ρ.real (S y.val))) •
        (((√(ρ.real (S y.val)))⁻¹ : ℝ) : ℂ) • indicatorL2 ρ (hSm y.val) := by
    rw [hcomb k hk, ← Finset.sum_filter_add_sum_filter_not Y fun y ↦ ρ.real (S y) ≠ 0,
      Finset.sum_eq_zero (s := Y.filter fun y ↦ ¬ ρ.real (S y) ≠ 0) fun y hy ↦ by
        rw [hnull y (not_not.1 (Finset.mem_filter.1 hy).2), smul_zero], add_zero,
      ← Finset.sum_subtype_eq_sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hpos : 0 < ρ.real (S y.val) := lt_of_le_of_ne measureReal_nonneg (Ne.symm y.property)
    have h3 : (√(ρ.real (S y.val)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
    rw [smul_smul]
    congr 1
    push_cast
    rw [mul_assoc, mul_inv_cancel₀ h3, mul_one]
  have h3 := norm_sub_sum_inner_le horth (Y.subtype fun y ↦ ρ.real (S y) ≠ 0) (ψ k)
    fun y ↦ y.val ⟨k, hk⟩ * √(ρ.real (S y.val))
  rw [← h2] at h3
  linarith [hσ k]

/-- **The trace of an operator that is positive on the indicator functions is not negative.** Let
`A = ∑_k w_k |ψ_k⟩⟨χ_k|` on `L²(ρ)` with `∑_k |w_k| < ∞`, `‖ψ_k‖ ≤ 1` and `‖χ_k‖ ≤ C`. If
`⟨1_S, A 1_S⟩ ≥ 0` for every measurable set `S`, then `∑_k w_k ⟨χ_k, ψ_k⟩ ≥ 0`. Both inequalities
include that the number is real. -/
theorem tsum_inner_nonneg_of_indicator {η : Type*} {w : η → ℝ} (hw : Summable fun k ↦ |w k|)
    {ψ χ : η → Lp ℂ 2 ρ} {C : ℝ} (hψ : ∀ k, ‖ψ k‖ ≤ 1) (hχ : ∀ k, ‖χ k‖ ≤ C)
    (h : ∀ {S : Set X} (hS : MeasurableSet S), 0 ≤ ∑' k, (w k : ℂ) *
      (⟪indicatorL2 ρ hS, ψ k⟫_ℂ * ⟪χ k, indicatorL2 ρ hS⟫_ℂ)) :
    0 ≤ ∑' k, (w k : ℂ) * ⟪χ k, ψ k⟫_ℂ := by
  classical
  rcases isEmpty_or_nonempty η with hη | ⟨⟨k₀⟩⟩
  · simp
  have hC : 0 ≤ C := (norm_nonneg _).trans (hχ k₀)
  have hbound : ∀ (φ : η → Lp ℂ 2 ρ) (c : ℝ), (∀ k, ‖φ k‖ ≤ c) →
      Summable fun k ↦ (w k : ℂ) * ⟪χ k, φ k⟫_ℂ := fun φ c hφ ↦ by
    refine Summable.of_norm_bounded (hw.mul_right (C * c)) fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hχ k) (hφ k) (norm_nonneg _) hC)) (abs_nonneg _)
  -- the trace is a limit of numbers `≥ 0`
  refine (isClosed_Ici (a := (0 : ℂ))).closure_eq.subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  set W := ∑' k, |w k| with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun k ↦ abs_nonneg _
  obtain ⟨F, hF⟩ := (hw.hasSum.eventually (Metric.ball_mem_nhds W
    (by positivity : 0 < ε / (4 * (C + 1))))).exists
  have hFc : ∑' k : {k // k ∉ F}, |w k.val| < ε / (4 * (C + 1)) := by
    have h1 := hw.sum_add_tsum_subtype_compl F
    rw [Real.dist_eq, abs_lt] at hF
    linarith [hF.1]
  obtain ⟨ι, I, S, hS, r, horth, hP⟩ := exists_partition F ψ
    (by positivity : 0 < ε / (4 * (C + 1) * (W + 1)))
  set e : ι → Lp ℂ 2 ρ := fun i ↦ (r i : ℂ) • indicatorL2 ρ (hS i) with he
  set P : η → Lp ℂ 2 ρ := fun k ↦ ∑ i ∈ I, ⟪e i, ψ k⟫_ℂ • e i with hPdef
  have hP2 : ∀ k, ‖ψ k - P k‖ ≤ 2 := fun k ↦ by
    have h1 := norm_sub_sum_inner_le horth I (ψ k) 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at h1
    exact h1.trans (by linarith [hψ k])
  have hP3 : ∀ k, ‖P k‖ ≤ 3 := fun k ↦ by
    have h1 := norm_sub_le (ψ k) (ψ k - P k)
    rw [sub_sub_cancel] at h1
    linarith [hψ k, hP2 k]
  refine ⟨∑' k, (w k : ℂ) * ⟪χ k, P k⟫_ℂ, ?_, ?_⟩
  · -- the trace of the projected operator
    have h1 : ∀ k, (w k : ℂ) * ⟪χ k, P k⟫_ℂ = ∑ i ∈ I, ((r i ^ 2 : ℝ) : ℂ) * ((w k : ℂ) *
        (⟪indicatorL2 ρ (hS i), ψ k⟫_ℂ * ⟪χ k, indicatorL2 ρ (hS i)⟫_ℂ)) := fun k ↦ by
      rw [hPdef]
      dsimp only
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [he]
      dsimp only
      rw [inner_smul_right, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
      push_cast
      ring
    have h2 : ∀ i, Summable fun k ↦ ((r i ^ 2 : ℝ) : ℂ) * ((w k : ℂ) *
        (⟪indicatorL2 ρ (hS i), ψ k⟫_ℂ * ⟪χ k, indicatorL2 ρ (hS i)⟫_ℂ)) := fun i ↦ by
      refine Summable.mul_left _ (Summable.of_norm_bounded (hw.mul_right
        (‖indicatorL2 ρ (hS i)‖ * (C * ‖indicatorL2 ρ (hS i)‖))) fun k ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ((norm_inner_le_norm _ _).trans ?_)
        ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      · exact mul_le_of_le_one_right (norm_nonneg _) (hψ k)
      · exact mul_le_mul_of_nonneg_right (hχ k) (norm_nonneg _)
    rw [Set.mem_Ici, tsum_congr h1, Summable.tsum_finsetSum fun i _ ↦ h2 i]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [tsum_mul_left]
    exact mul_nonneg (by exact_mod_cast sq_nonneg (r i)) (h (hS i))
  · -- the error
    have h1 : ∑' k, (w k : ℂ) * ⟪χ k, ψ k⟫_ℂ - ∑' k, (w k : ℂ) * ⟪χ k, P k⟫_ℂ =
        ∑' k, (w k : ℂ) * ⟪χ k, ψ k - P k⟫_ℂ := by
      rw [← (hbound ψ 1 hψ).tsum_sub (hbound P 3 hP3)]
      exact tsum_congr fun k ↦ by rw [inner_sub_right, mul_sub]
    have h2 := hbound (fun k ↦ ψ k - P k) 2 hP2
    have hterm : ∀ k (c : ℝ), ‖ψ k - P k‖ ≤ c → ‖(w k : ℂ) * ⟪χ k, ψ k - P k⟫_ℂ‖ ≤
        |w k| * (C * c) := fun k c hc ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul (hχ k) hc (norm_nonneg _) hC)) (abs_nonneg _)
    rw [dist_eq_norm, h1, ← h2.sum_add_tsum_subtype_compl F]
    have h3 : ‖∑ k ∈ F, (w k : ℂ) * ⟪χ k, ψ k - P k⟫_ℂ‖ ≤ ε / 4 := by
      refine (norm_sum_le_of_le _ fun k hk ↦ hterm k _ (hP k hk)).trans ?_
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (hw.sum_le_tsum F fun k _ ↦ abs_nonneg _)
        (by positivity)).trans ?_
      rw [← hW, div_eq_mul_inv, div_eq_mul_inv]
      have h4 : W * (C * (ε * (4 * (C + 1) * (W + 1))⁻¹)) =
          ε * 4⁻¹ * ((W / (W + 1)) * (C / (C + 1))) := by
        field_simp
      rw [h4]
      refine mul_le_of_le_one_right (by positivity) ?_
      exact (mul_le_mul ((div_le_one (by positivity)).2 (by linarith))
        ((div_le_one (by positivity)).2 (by linarith)) (by positivity) zero_le_one).trans_eq
          (one_mul 1)
    have h4 : ‖∑' k : {k // k ∉ F}, (w k.val : ℂ) * ⟪χ k.val, ψ k.val - P k.val⟫_ℂ‖ ≤ ε / 2 := by
      have h5 : Summable fun k : {k // k ∉ F} ↦ |w k.val| * (C * 2) :=
        (hw.subtype _).mul_right _
      refine (tsum_of_norm_bounded h5.hasSum fun k ↦ hterm k.val 2 (hP2 k.val)).trans ?_
      rw [tsum_mul_right]
      refine (mul_le_mul_of_nonneg_right hFc.le (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    calc _ ≤ ε / 4 + ε / 2 := (norm_add_le _ _).trans (add_le_add h3 h4)
      _ < ε := by linarith

end Trace

end LGT

end
