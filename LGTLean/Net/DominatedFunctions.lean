/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TracePositivity
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Domination of functions, and of traces

Let a Hilbert space be identified with `L²(ρ)` by `J`, for a finite measure `ρ`. A vector `f` is
*dominated* by `g` if `|f| ≤ g` almost everywhere (`LGT.Dominated`, `LGT.dominated_iff`).

* An operator that preserves the functions that are not negative preserves the domination
  (`LGT.Dominated.map_of_posCone`).
* If `Re ⟨1_S, A 1_S⟩ ≥ 0` for all measurable sets `S`, for a trace class operator `A`, then
  `Re Tr A ≥ 0` (`LGT.re_tsum_inner_nonneg_of_indicator`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexOrder lp

noncomputable section

namespace LGT

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- **Domination**, `|f| ≤ g`, of the functions of two vectors, tested on the indicator
functions. -/
structure Dominated (J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ) (f g : 𝓗) : Prop where
  norm_le : ∀ (S : Set X) (hS : MeasurableSet S),
    ‖⟪indicatorL2 ρ hS, J f⟫_ℂ‖ ≤ (⟪indicatorL2 ρ hS, J g⟫_ℂ).re
  mem_posCone : g ∈ posCone J

variable {J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ} {f f' g g' : 𝓗}

/-- Domination is `|f| ≤ g` almost everywhere. -/
theorem dominated_iff :
    Dominated J f g ↔ (∀ᵐ u ∂ρ, ‖J f u‖ ≤ (J g u).re) ∧ g ∈ posCone J := by
  have hf : Integrable (J f) ρ := (Lp.memLp (J f)).integrable one_le_two
  have hg : Integrable (J g) ρ := (Lp.memLp (J g)).integrable one_le_two
  have hre : ∀ S : Set X, (∫ u in S, J g u ∂ρ).re = ∫ u in S, (J g u).re ∂ρ := fun S ↦
    (integral_re hg.integrableOn).symm
  constructor
  · intro h
    refine ⟨?_, h.mem_posCone⟩
    have h1 : ∀ w : ℂ, ∀ᵐ u ∂ρ, (w * J f u).re ≤ ‖w‖ * (J g u).re := fun w ↦ by
      have hi : Integrable (fun u ↦ ‖w‖ * (J g u).re - (w * J f u).re) ρ :=
        (hg.re.const_mul _).sub (hf.const_mul w).re
      have h2 := ae_nonneg_of_forall_setIntegral_nonneg hi fun S hS _ ↦ by
        have h3 := h.norm_le S hS
        rw [inner_indicatorL2, inner_indicatorL2, hre] at h3
        have h4 : ∫ u in S, (w * J f u).re ∂ρ = (w * ∫ u in S, J f u ∂ρ).re := by
          rw [← integral_const_mul]
          exact integral_re (hf.const_mul w).integrableOn
        have hi1 : Integrable (fun u ↦ ‖w‖ * (J g u).re) (ρ.restrict S) :=
          (hg.re.const_mul _).integrableOn
        have hi2 : Integrable (fun u ↦ (w * J f u).re) (ρ.restrict S) :=
          (hf.const_mul w).re.integrableOn
        rw [integral_sub hi1 hi2, integral_const_mul]
        refine sub_nonneg.2 ?_
        refine h4.trans_le ((Complex.re_le_norm _).trans ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      filter_upwards [h2] with u h3
      exact sub_nonneg.1 h3
    have h2 : ∀ᵐ u ∂ρ, ∀ k : ℕ, (TopologicalSpace.denseSeq ℂ k * J f u).re ≤
        ‖TopologicalSpace.denseSeq ℂ k‖ * (J g u).re := ae_all_iff.2 fun k ↦ h1 _
    filter_upwards [h2] with u h3
    have h4 : ∀ w : ℂ, (w * J f u).re ≤ ‖w‖ * (J g u).re := fun w ↦ by
      refine (TopologicalSpace.denseRange_denseSeq ℂ).induction_on (p := fun w ↦
        (w * J f u).re ≤ ‖w‖ * (J g u).re) w (isClosed_le
          (Complex.continuous_re.comp (continuous_id.mul continuous_const))
          (continuous_norm.mul continuous_const)) h3
    by_cases h5 : J f u = 0
    · have h6 := h4 1
      rw [h5, mul_zero, Complex.zero_re, norm_one, one_mul] at h6
      rwa [h5, norm_zero]
    · have h6 := h4 (star (J f u))
      have h7 : star (J f u) * J f u = ((‖J f u‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        exact Complex.conj_mul' _
      rw [h7, Complex.ofReal_re, norm_star, sq] at h6
      exact le_of_mul_le_mul_left h6 (norm_pos_iff.2 h5)
  · rintro ⟨h, hg0⟩
    refine ⟨fun S hS ↦ ?_, hg0⟩
    rw [inner_indicatorL2, inner_indicatorL2, hre]
    exact norm_integral_le_of_norm_le hg.re.integrableOn (ae_restrict_of_ae h)

theorem Dominated.zero : Dominated J 0 0 := ⟨fun S hS ↦ by simp, fun S hS ↦ by simp⟩

theorem Dominated.add (h : Dominated J f g) (h' : Dominated J f' g') :
    Dominated J (f + f') (g + g') := by
  refine ⟨fun S hS ↦ ?_, add_mem_posCone h.mem_posCone h'.mem_posCone⟩
  rw [map_add, map_add, inner_add_right, inner_add_right, Complex.add_re]
  exact (norm_add_le _ _).trans (add_le_add (h.norm_le S hS) (h'.norm_le S hS))

theorem Dominated.smul (h : Dominated J f g) {c : ℂ} {r : ℝ} (hc : ‖c‖ ≤ r) :
    Dominated J (c • f) ((r : ℂ) • g) := by
  refine ⟨fun S hS ↦ ?_, smul_mem_posCone ((norm_nonneg _).trans hc) h.mem_posCone⟩
  rw [map_smul, map_smul, inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, norm_mul]
  exact mul_le_mul hc (h.norm_le S hS) (norm_nonneg _) ((norm_nonneg _).trans hc)

theorem Dominated.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F F' : ι → 𝓗}
    (hF : Filter.Tendsto F l (nhds f)) (hF' : Filter.Tendsto F' l (nhds g))
    (h : ∀ᶠ i in l, Dominated J (F i) (F' i)) : Dominated J f g := by
  refine ⟨fun S hS ↦ ?_, isClosed_posCone.mem_of_tendsto hF' (h.mono fun i hi ↦ hi.mem_posCone)⟩
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.inner ((J.continuous.tendsto _).comp hF)).norm)
    ((Complex.continuous_re.tendsto _).comp
      (tendsto_const_nhds.inner ((J.continuous.tendsto _).comp hF'))) ?_
  filter_upwards [h] with i hi
  exact hi.norm_le S hS

/-- A function that is not negative dominates itself. -/
theorem Dominated.of_mem_posCone (h : f ∈ posCone J) : Dominated J f f := by
  refine ⟨fun S hS ↦ ?_, h⟩
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 (h S hS)
  rw [← Complex.abs_re_eq_norm.2 h2.symm, abs_of_nonneg h1]

/-- **Domination passes to averages** of diagonal operators on the square-summable functions. -/
theorem Dominated.of_integral {Z Ω : Type*} [Countable Z] [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℓ²(Z, ℂ) ≃ₗᵢ[ℂ] Lp ℂ 2 ρ} {f g f' g' : ℓ²(Z, ℂ)} {m m' : Ω → Z → ℂ} {B : Ω → ℝ}
    (hm : ∀ x, AEStronglyMeasurable (fun ω ↦ m ω x) P)
    (hm' : ∀ x, AEStronglyMeasurable (fun ω ↦ m' ω x) P) (hB : Integrable B P)
    (hmB : ∀ ω x, ‖m ω x‖ ≤ B ω) (hmB' : ∀ ω x, ‖m' ω x‖ ≤ B ω) {F F' : Ω → ℓ²(Z, ℂ)}
    (hF : ∀ ω x, F ω x = m ω x * f x) (hF' : ∀ ω x, F' ω x = m' ω x * g x)
    (h : ∀ ω, Dominated J (F ω) (F' ω)) (hf' : ∀ x, f' x = (∫ ω, m ω x ∂P) * f x)
    (hg' : ∀ x, g' x = (∫ ω, m' ω x ∂P) * g x) : Dominated J f' g' := by
  -- the integral of the numbers
  have key : ∀ {m : Ω → Z → ℂ} {f f' : ℓ²(Z, ℂ)} {F : Ω → ℓ²(Z, ℂ)},
      (∀ x, AEStronglyMeasurable (fun ω ↦ m ω x) P) → (∀ ω x, ‖m ω x‖ ≤ B ω) →
      (∀ ω x, F ω x = m ω x * f x) → (∀ x, f' x = (∫ ω, m ω x ∂P) * f x) →
      ∀ e : ℓ²(Z, ℂ), Integrable (fun ω ↦ ⟪e, F ω⟫_ℂ) P ∧ ⟪e, f'⟫_ℂ = ∫ ω, ⟪e, F ω⟫_ℂ ∂P :=
    fun {m f f' F} hm hmB hF hf' e ↦ by
      have h0 : ∀ ω, HasSum (fun x ↦ m ω x * (star (e x) * f x)) ⟪e, F ω⟫_ℂ := fun ω ↦
        (lp.hasSum_inner (𝕜 := ℂ) e (F ω)).congr_fun fun x ↦ by
          rw [hF, RCLike.inner_apply]
          change _ = m ω x * f x * star (e x)
          ring
      have hs : Summable fun x ↦ ‖star (e x) * f x‖ := by
        have h1 := (lp.summable_inner (𝕜 := ℂ) e f).norm
        refine h1.congr fun x ↦ ?_
        rw [RCLike.inner_apply, mul_comm]
        rfl
      have hi : ∀ x, Integrable (fun ω ↦ m ω x * (star (e x) * f x)) P := fun x ↦
        (hB.mono' (hm x) (.of_forall fun ω ↦ hmB ω x)).mul_const _
      have h2 : ∀ x, ∫ ω, ‖m ω x * (star (e x) * f x)‖ ∂P ≤ (∫ ω, B ω ∂P) * ‖star (e x) * f x‖ :=
        fun x ↦ by
          rw [← integral_mul_const]
          refine integral_mono (hi x).norm (hB.mul_const _) fun ω ↦ ?_
          beta_reduce
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hmB ω x) (norm_nonneg _)
      have h3 := hasSum_integral_of_summable_integral_norm hi
        (Summable.of_nonneg_of_le (fun x ↦ integral_nonneg fun ω ↦ norm_nonneg _) h2
          (hs.mul_left _))
      simp only [(h0 _).tsum_eq] at h3
      have h4 : HasSum (fun x ↦ ∫ ω, m ω x * (star (e x) * f x) ∂P) ⟪e, f'⟫_ℂ :=
        (lp.hasSum_inner (𝕜 := ℂ) e f').congr_fun fun x ↦ by
          rw [integral_mul_const, hf', RCLike.inner_apply]
          change _ = (∫ ω, m ω x ∂P) * f x * star (e x)
          ring
      have h5 : AEStronglyMeasurable (fun ω ↦ ⟪e, F ω⟫_ℂ) P := by
        have h6 : (fun ω ↦ ⟪e, F ω⟫_ℂ) = fun ω ↦ ∑' x, m ω x * (star (e x) * f x) :=
          funext fun ω ↦ (h0 ω).tsum_eq.symm
        rw [h6]
        exact (AEMeasurable.tsum fun x ↦ (hi x).aestronglyMeasurable.aemeasurable)
          |>.aestronglyMeasurable
      refine ⟨(hB.mul_const (∑' x, ‖star (e x) * f x‖)).mono' h5 (.of_forall fun ω ↦ ?_),
        h4.unique h3⟩
      rw [← (h0 ω).tsum_eq]
      refine tsum_of_norm_bounded (hs.hasSum.mul_left (B ω)) fun x ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hmB ω x) (norm_nonneg _)
  have hJ : ∀ (S : Set X) (hS : MeasurableSet S) (x : ℓ²(Z, ℂ)),
      ⟪indicatorL2 ρ hS, J x⟫_ℂ = ⟪J.symm (indicatorL2 ρ hS), x⟫_ℂ := fun S hS x ↦ by
    rw [← J.inner_map_map (J.symm _), J.apply_symm_apply]
  refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := key hm hmB hF hf' (J.symm (indicatorL2 ρ hS))
    obtain ⟨h3, h4⟩ := key hm' hmB' hF' hg' (J.symm (indicatorL2 ρ hS))
    rw [hJ, hJ, h2, h4]
    refine (norm_integral_le_of_norm_le h3.re (.of_forall fun ω ↦ ?_)).trans_eq (integral_re h3)
    have h5 := (h ω).norm_le S hS
    rw [hJ, hJ] at h5
    exact h5
  · obtain ⟨h3, h4⟩ := key hm' hmB' hF' hg' (J.symm (indicatorL2 ρ hS))
    rw [hJ, h4]
    refine integral_nonneg fun ω ↦ ?_
    have h5 := (h ω).mem_posCone S hS
    rwa [hJ] at h5

/-- **An operator that preserves the functions that are not negative preserves the domination.** -/
theorem Dominated.map_of_posCone (h : Dominated J f g) {P : 𝓗 →ₗ[ℂ] 𝓗}
    (hP : ∀ x ∈ posCone J, P x ∈ posCone J) : Dominated J (P f) (P g) := by
  have h0 := (dominated_iff.1 h).1
  have hg := h.mem_posCone
  have hg0 := mem_posCone_iff.1 hg
  -- the real and the imaginary part
  set f₁ : 𝓗 := J.symm ((1 / 2 : ℂ) • (J f + star (J f))) with hf₁
  set f₂ : 𝓗 := J.symm ((-Complex.I / 2 : ℂ) • (J f - star (J f))) with hf₂
  have hv₁ : ∀ᵐ u ∂ρ, J f₁ u = ((J f u).re : ℂ) := by
    rw [hf₁, J.apply_symm_apply]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (J f + star (J f)), Lp.coeFn_add (J f) (star (J f)),
      Lp.coeFn_star (J f)] with u h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.star_apply, smul_eq_mul, Complex.star_def,
      Complex.add_conj]
    push_cast
    ring
  have hv₂ : ∀ᵐ u ∂ρ, J f₂ u = ((J f u).im : ℂ) := by
    rw [hf₂, J.apply_symm_apply]
    filter_upwards [Lp.coeFn_smul (-Complex.I / 2 : ℂ) (J f - star (J f)),
      Lp.coeFn_sub (J f) (star (J f)), Lp.coeFn_star (J f)] with u h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.star_apply, smul_eq_mul, Complex.star_def,
      Complex.sub_conj]
    push_cast
    linear_combination (-((J f u).im : ℂ)) * Complex.I_sq
  have hsum : f = f₁ + Complex.I • f₂ := J.injective (Lp.ext (by
    rw [map_add, map_smul]
    filter_upwards [hv₁, hv₂, Lp.coeFn_add (J f₁) (Complex.I • J f₂),
      Lp.coeFn_smul Complex.I (J f₂)] with u h1 h2 h3 h4
    rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1, h2, smul_eq_mul, mul_comm Complex.I]
    exact (Complex.re_add_im _).symm))
  -- the combinations that are not negative
  have hcomb : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → g - ((a : ℂ) • f₁ + (b : ℂ) • f₂) ∈ posCone J :=
    fun a b hab ↦ by
      rw [mem_posCone_iff, map_sub, map_add, map_smul, map_smul]
      filter_upwards [h0, hg0, hv₁, hv₂, Lp.coeFn_sub (J g) ((a : ℂ) • J f₁ + (b : ℂ) • J f₂),
        Lp.coeFn_add ((a : ℂ) • J f₁) ((b : ℂ) • J f₂), Lp.coeFn_smul (a : ℂ) (J f₁),
        Lp.coeFn_smul (b : ℂ) (J f₂)] with u h1 h2 h3 h4 h5 h6 h7 h8
      rw [h5, Pi.sub_apply, h6, Pi.add_apply, h7, h8, Pi.smul_apply, Pi.smul_apply, h3, h4,
        smul_eq_mul, smul_eq_mul, Complex.nonneg_iff]
      obtain ⟨h9, h10⟩ := Complex.nonneg_iff.1 h2
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      refine ⟨?_, h10⟩
      have h11 : a * (J f u).re + b * (J f u).im ≤ ‖J f u‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_nonneg (a * (J f u).im - b * (J f u).re),
          mul_nonneg (sub_nonneg.2 hab) (add_nonneg (sq_nonneg (J f u).re) (sq_nonneg (J f u).im))]
      linarith
  refine ⟨fun S hS ↦ ?_, hP _ hg⟩
  -- the numbers of the parts are real
  have hreal : ∀ {f₀ : 𝓗}, g - f₀ ∈ posCone J → g + f₀ ∈ posCone J →
      (⟪indicatorL2 ρ hS, J (P f₀)⟫_ℂ).im = 0 := fun {f₀} h1 h2 ↦ by
    have h3 := (Complex.nonneg_iff.1 (hP _ h1 S hS)).2
    have h4 := (Complex.nonneg_iff.1 (hP _ h2 S hS)).2
    rw [map_sub, map_sub, inner_sub_right, Complex.sub_im] at h3
    rw [map_add, map_add, inner_add_right, Complex.add_im] at h4
    linarith
  have h1 : (⟪indicatorL2 ρ hS, J (P f₁)⟫_ℂ).im = 0 := by
    refine hreal ?_ ?_
    · simpa using hcomb 1 0 (by norm_num)
    · simpa using hcomb (-1) 0 (by norm_num)
  have h2 : (⟪indicatorL2 ρ hS, J (P f₂)⟫_ℂ).im = 0 := by
    refine hreal ?_ ?_
    · simpa using hcomb 0 1 (by norm_num)
    · simpa using hcomb 0 (-1) (by norm_num)
  set p₁ := (⟪indicatorL2 ρ hS, J (P f₁)⟫_ℂ).re with hp₁
  set p₂ := (⟪indicatorL2 ρ hS, J (P f₂)⟫_ℂ).re with hp₂
  have e₁ : ⟪indicatorL2 ρ hS, J (P f₁)⟫_ℂ = p₁ := Complex.ext rfl (by rw [h1, Complex.ofReal_im])
  have e₂ : ⟪indicatorL2 ρ hS, J (P f₂)⟫_ℂ = p₂ := Complex.ext rfl (by rw [h2, Complex.ofReal_im])
  have h3 : ⟪indicatorL2 ρ hS, J (P f)⟫_ℂ = p₁ + Complex.I * p₂ := by
    rw [hsum, map_add, map_smul, map_add, map_smul, inner_add_right, inner_smul_right, e₁, e₂]
  have h4 : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → a * p₁ + b * p₂ ≤
      (⟪indicatorL2 ρ hS, J (P g)⟫_ℂ).re := fun a b hab ↦ by
    have h5 := (Complex.nonneg_iff.1 (hP _ (hcomb a b hab) S hS)).1
    rw [map_sub, map_add, map_smul, map_smul, map_sub, map_add, map_smul, map_smul,
      inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, e₁, e₂,
      Complex.sub_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re] at h5
    linarith
  rw [h3]
  set m := ‖(p₁ : ℂ) + Complex.I * p₂‖ with hm
  have hm2 : m ^ 2 = p₁ ^ 2 + p₂ ^ 2 := by
    rw [hm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rcases (norm_nonneg ((p₁ : ℂ) + Complex.I * p₂)).eq_or_lt with h5 | h5
  · rw [← hm] at h5
    rw [← h5]
    simpa using h4 0 0 (by norm_num)
  · rw [← hm] at h5
    have h6 := h4 (p₁ / m) (p₂ / m) (by
      rw [div_pow, div_pow, ← add_div, ← hm2, div_self (by positivity)])
    have h7 : p₁ / m * p₁ + p₂ / m * p₂ = m := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← hm2, sq,
        mul_div_cancel_right₀ _ h5.ne']
    linarith

/-! ### Traces -/

/-- A sum over two copies of the index set, the second with the conjugate terms. -/
theorem tsum_sum_star_eq {η : Type*} {w : η → ℝ} {w' : η ⊕ η → ℝ} {K : ℝ}
    (hl : ∀ k, w' (.inl k) = w k) (hr : ∀ k, w' (.inr k) = K * w k) (F : η → ℂ)
    (hF : Summable fun k ↦ (w k : ℂ) * F k) (F' : η ⊕ η → ℂ) (h1 : ∀ k, F' (.inl k) = F k)
    (h2 : ∀ k, (K : ℂ) * F' (.inr k) = star (F k)) :
    ∑' k, (w' k : ℂ) * F' k = ((2 * (∑' k, (w k : ℂ) * F k).re : ℝ) : ℂ) := by
  have h3 : HasSum (fun k ↦ (w' k : ℂ) * F' k)
      (∑' k, (w k : ℂ) * F k + star (∑' k, (w k : ℂ) * F k)) := by
    refine HasSum.sum ?_ ?_
    · refine hF.hasSum.congr_fun fun k ↦ ?_
      change (w' (.inl k) : ℂ) * F' (.inl k) = _
      rw [h1, hl]
    · refine hF.hasSum.star.congr_fun fun k ↦ ?_
      change (w' (.inr k) : ℂ) * F' (.inr k) = _
      rw [star_mul', ← h2, Complex.star_def, Complex.conj_ofReal, hr]
      push_cast
      ring
  rw [h3.tsum_eq, Complex.star_def, Complex.add_conj]

/-- Two families of vectors, the second one exchanged and rescaled, for the sum of an operator with
its adjoint. -/
theorem tsum_adjoint_eq {H η : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {w : η → ℝ}
    (hw : Summable fun k ↦ |w k|) {ψ χ : η → H} {K : ℝ} (hK : 0 < K) (hψ : ∀ k, ‖ψ k‖ ≤ 1)
    (hχ : ∀ k, ‖χ k‖ ≤ K) (e : H) :
    ∑' k : η ⊕ η, ((Sum.elim w (fun k ↦ K * w k) k : ℝ) : ℂ) *
      (⟪e, Sum.elim ψ (fun k ↦ ((K⁻¹ : ℝ) : ℂ) • χ k) k⟫_ℂ * ⟪Sum.elim χ ψ k, e⟫_ℂ) =
        ((2 * (∑' k, (w k : ℂ) * (⟪e, ψ k⟫_ℂ * ⟪χ k, e⟫_ℂ)).re : ℝ) : ℂ) := by
  have hKK : (K : ℂ) * ((K⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hK.ne', Complex.ofReal_one]
  refine tsum_sum_star_eq (K := K) (fun k ↦ rfl) (fun k ↦ rfl) (fun k ↦ ⟪e, ψ k⟫_ℂ * ⟪χ k, e⟫_ℂ)
    (Summable.of_norm_bounded (hw.mul_right (‖e‖ * (K * ‖e‖))) fun k ↦ ?_) _ (fun k ↦ rfl)
    fun k ↦ ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ((norm_inner_le_norm _ _).trans ?_)
      ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    · exact mul_le_of_le_one_right (norm_nonneg _) (hψ k)
    · exact mul_le_mul_of_nonneg_right (hχ k) (norm_nonneg _)
  · change (K : ℂ) * (⟪e, ((K⁻¹ : ℝ) : ℂ) • χ k⟫_ℂ * ⟪ψ k, e⟫_ℂ) = _
    rw [inner_smul_right, ← mul_assoc, ← mul_assoc, hKK, one_mul, star_mul', Complex.star_def,
      inner_conj_symm, inner_conj_symm, mul_comm]

/-- The trace of the sum of an operator with its adjoint. -/
theorem tsum_inner_adjoint_eq {H η : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {w : η → ℝ} (hw : Summable fun k ↦ |w k|) {ψ χ : η → H} {K : ℝ} (hK : 0 < K)
    (hψ : ∀ k, ‖ψ k‖ ≤ 1) (hχ : ∀ k, ‖χ k‖ ≤ K) :
    ∑' k : η ⊕ η, ((Sum.elim w (fun k ↦ K * w k) k : ℝ) : ℂ) *
      ⟪Sum.elim χ ψ k, Sum.elim ψ (fun k ↦ ((K⁻¹ : ℝ) : ℂ) • χ k) k⟫_ℂ =
        ((2 * (∑' k, (w k : ℂ) * ⟪χ k, ψ k⟫_ℂ).re : ℝ) : ℂ) := by
  have hKK : (K : ℂ) * ((K⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hK.ne', Complex.ofReal_one]
  refine tsum_sum_star_eq (K := K) (fun k ↦ rfl) (fun k ↦ rfl) (fun k ↦ ⟪χ k, ψ k⟫_ℂ)
    (Summable.of_norm_bounded (hw.mul_right (K * 1)) fun k ↦ ?_) _ (fun k ↦ rfl) fun k ↦ ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hχ k) (hψ k) (norm_nonneg _) hK.le)) (abs_nonneg _)
  · change (K : ℂ) * ⟪ψ k, ((K⁻¹ : ℝ) : ℂ) • χ k⟫_ℂ = _
    rw [inner_smul_right, ← mul_assoc, hKK, one_mul, Complex.star_def, inner_conj_symm]

/-- The real part of the trace of an operator with `Re ⟨1_S, A 1_S⟩ ≥ 0` is not negative. -/
theorem re_tsum_inner_nonneg_of_indicator {η : Type*} {w : η → ℝ} (hw : Summable fun k ↦ |w k|)
    {ψ χ : η → Lp ℂ 2 ρ} {C : ℝ} (hψ : ∀ k, ‖ψ k‖ ≤ 1) (hχ : ∀ k, ‖χ k‖ ≤ C)
    (h : ∀ {S : Set X} (hS : MeasurableSet S), 0 ≤ (∑' k, (w k : ℂ) *
      (⟪indicatorL2 ρ hS, ψ k⟫_ℂ * ⟪χ k, indicatorL2 ρ hS⟫_ℂ)).re) :
    0 ≤ (∑' k, (w k : ℂ) * ⟪χ k, ψ k⟫_ℂ).re := by
  obtain ⟨K, hK1, hCK⟩ : ∃ K : ℝ, 1 ≤ K ∧ C ≤ K := ⟨max C 1, le_max_right _ _, le_max_left _ _⟩
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hχ' : ∀ k, ‖χ k‖ ≤ K := fun k ↦ (hχ k).trans hCK
  have hsum : Summable fun k : η ⊕ η ↦ |Sum.elim w (fun k ↦ K * w k) k| :=
    (HasSum.sum (f := fun k : η ⊕ η ↦ |Sum.elim w (fun k ↦ K * w k) k|) hw.hasSum
      ((hw.mul_left K).hasSum.congr_fun fun k ↦ by
        change |K * w k| = K * |w k|
        rw [abs_mul, abs_of_pos hK0])).summable
  have h1 : ∀ k : η ⊕ η, ‖Sum.elim ψ (fun k ↦ ((K⁻¹ : ℝ) : ℂ) • χ k) k‖ ≤ 1 := by
    rintro (k | k)
    · exact hψ k
    · change ‖((K⁻¹ : ℝ) : ℂ) • χ k‖ ≤ 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hK0, mul_one]
      exact hχ' k
  have h2 : ∀ k : η ⊕ η, ‖Sum.elim χ ψ k‖ ≤ K := by
    rintro (k | k)
    exacts [hχ' k, (hψ k).trans hK1]
  have key := tsum_inner_nonneg_of_indicator (ρ := ρ) hsum h1 h2 fun {S} hS ↦ by
    rw [tsum_adjoint_eq hw hK0 hψ hχ' (indicatorL2 ρ hS)]
    exact Complex.zero_le_real.2 (mul_nonneg zero_le_two (h hS))
  rw [tsum_inner_adjoint_eq hw hK0 hψ hχ'] at key
  have h3 := Complex.zero_le_real.1 key
  linarith

end LGT
