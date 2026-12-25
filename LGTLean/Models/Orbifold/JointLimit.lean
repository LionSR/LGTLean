/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LinkConcentration
import LGTLean.Models.Orbifold.InfiniteMass

/-!
# The joint limit of infinite masses

On a finite lattice the expectations of the orbifold lattice theory of arXiv:2506.00755v4 converge
to those of the `SU(N)` Wilson theory when `m²` and `m²_U(1)` tend to infinity, without any relation
between the two, for every continuous observable of at most Gaussian growth
(`LGT.Orbifold.tendsto_orbifoldMean`). This is the limit of Section 3.3 of the source.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L]

/-- The weight of a family of links. -/
def familyWeight (α β : ℝ) (Y : L → Matrix n n ℂ) : ℝ := ∏ l, linkWeight α β (Y l)

theorem familyWeight_pos (α β : ℝ) (Y : L → Matrix n n ℂ) : 0 < familyWeight α β Y :=
  Finset.prod_pos fun _ _ ↦ linkWeight_pos _ _ _

theorem continuous_familyWeight (α β : ℝ) : Continuous (familyWeight (n := n) (L := L) α β) :=
  continuous_finsetProd _ fun l _ ↦ (continuous_linkWeight α β).comp (continuous_apply l)

/-- The total defect of unitarity. -/
def totalDefect (Y : L → Matrix n n ℂ) : ℝ := ∑ l, ‖defect (Y l)‖ ^ 2

theorem totalDefect_nonneg (Y : L → Matrix n n ℂ) : 0 ≤ totalDefect Y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem exp_totalDefect_mul_familyWeight (b α β : ℝ) (Y : L → Matrix n n ℂ) :
    Real.exp (b * totalDefect Y) * familyWeight α β Y = familyWeight (α - b) β Y := by
  rw [totalDefect, Finset.mul_sum, Real.exp_sum, familyWeight, familyWeight,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [linkWeight, linkWeight, ← Real.exp_add]
  ring_nf

variable (μ₁ : Measure (Matrix n n ℂ)) [μ₁.IsAddHaarMeasure]

instance isAddHaarMeasure_pi_matrix :
    (Measure.pi fun _ : L ↦ μ₁).IsAddHaarMeasure := by
  have : ContinuousAdd (Matrix n n ℂ) := inferInstance
  have : MeasurableAdd (Matrix n n ℂ) :=
    ⟨fun c ↦ (continuous_const.add continuous_id).measurable,
      fun c ↦ (continuous_id.add continuous_const).measurable⟩
  exact Measure.pi.isAddHaarMeasure _

theorem integral_familyWeight (α β : ℝ) :
    ∫ Y : L → Matrix n n ℂ, familyWeight α β Y ∂(Measure.pi fun _ ↦ μ₁) =
      linkIntegral μ₁ α β ^ Fintype.card L := by
  simp only [familyWeight]
  rw [integral_fintype_prod_eq_prod]
  simp [linkIntegral]

theorem integrable_familyWeight {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β) :
    Integrable (familyWeight (n := n) (L := L) α β) (Measure.pi fun _ ↦ μ₁) :=
  Integrable.fintype_prod fun _ ↦ integrable_linkWeight μ₁ hα hβ

/-- The set of matrices far from the special unitary group. -/
def farSet (n : Type*) [Fintype n] [DecidableEq n] (δ : ℝ) : Set (Matrix n n ℂ) :=
  {Z | δ ≤ ‖defect Z‖ ^ 2 ∨ δ ≤ ‖Z.det - 1‖ ^ 2}

theorem measurableSet_farSet (δ : ℝ) : MeasurableSet (farSet n δ) :=
  (measurableSet_defect_ge δ).union (measurableSet_det_ge δ)

variable [DecidableEq L]

/-- The weight of a family of links, restricted to the configurations in which the link `l` is
far from the special unitary group. -/
def farWeight (δ α β : ℝ) (l : L) (Y : L → Matrix n n ℂ) : ℝ :=
  ∏ k, if k = l then (farSet n δ).indicator (linkWeight α β) (Y k) else linkWeight α β (Y k)

theorem farWeight_nonneg (δ α β : ℝ) (l : L) (Y : L → Matrix n n ℂ) :
    0 ≤ farWeight δ α β l Y := by
  refine Finset.prod_nonneg fun k _ ↦ ?_
  split_ifs
  · exact indicator_nonneg (fun _ _ ↦ (linkWeight_pos _ _ _).le) _
  · exact (linkWeight_pos _ _ _).le

theorem farWeight_eq (δ α β : ℝ) {l : L} {Y : L → Matrix n n ℂ} (h : Y l ∈ farSet n δ) :
    farWeight δ α β l Y = familyWeight α β Y := by
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [hk, indicator_of_mem h]
  · rfl

theorem integrable_farWeight (δ : ℝ) {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β) (l : L) :
    Integrable (farWeight (n := n) δ α β l) (Measure.pi fun _ ↦ μ₁) := by
  refine Integrable.fintype_prod (f := fun k Z ↦ if k = l then
    (farSet n δ).indicator (linkWeight α β) Z else linkWeight α β Z) fun k ↦ ?_
  split_ifs
  · exact (integrable_linkWeight μ₁ hα hβ).indicator (measurableSet_farSet δ)
  · exact integrable_linkWeight μ₁ hα hβ

theorem integral_farWeight (δ b α β : ℝ) (l : L) :
    ∫ Y, farWeight (n := n) δ (α - b) β l Y ∂(Measure.pi fun _ ↦ μ₁) =
      farIntegral μ₁ δ b α β * linkIntegral μ₁ (α - b) β ^ (Fintype.card L - 1) := by
  simp only [farWeight]
  rw [integral_fintype_prod_eq_prod (f := fun k Z ↦ if k = l then
    (farSet n δ).indicator (linkWeight (α - b) β) Z else linkWeight (α - b) β Z),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  congr 1
  · simp only [ite_true]
    rw [integral_indicator (measurableSet_farSet δ)]
    rfl
  · have : ∀ k ∈ Finset.univ.erase l, ∫ Z, (if k = l then
        (farSet n δ).indicator (linkWeight (α - b) β) Z else linkWeight (α - b) β Z) ∂μ₁ =
        linkIntegral μ₁ (α - b) β := fun k hk ↦ by
      simp only [ite_eq_right (Finset.ne_of_mem_erase hk)]; rfl
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
      Finset.card_univ]

/-- The partition function with a shifted mass is comparable with the original one. -/
theorem linkIntegral_sub_le {δ b α β : ℝ} (hb : 0 ≤ b) (hα : b + 1 ≤ α) (hβ : 0 ≤ β) :
    linkIntegral μ₁ (α - b) β ≤
      Real.exp (b * δ) * linkIntegral μ₁ α β + farIntegral μ₁ δ b α β := by
  have hi := integrable_linkWeight μ₁ (by linarith : 1 ≤ α - b) hβ
  have hi' := (integrable_linkWeight μ₁ (by linarith : 1 ≤ α) hβ).const_mul (Real.exp (b * δ))
  rw [linkIntegral, ← integral_add_compl (measurableSet_farSet δ) hi, add_comm]
  refine add_le_add ?_ le_rfl
  rw [linkIntegral, ← integral_const_mul]
  refine (setIntegral_mono_on hi.integrableOn hi'.integrableOn (measurableSet_farSet δ).compl
    fun Z hZ ↦ ?_).trans (setIntegral_le_integral hi' (Eventually.of_forall fun Z ↦
      mul_nonneg (Real.exp_pos _).le (linkWeight_pos _ _ _).le))
  have h1 : ‖defect Z‖ ^ 2 < δ := not_le.1 fun h ↦ hZ (Or.inl h)
  rw [linkWeight, linkWeight, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith [mul_le_mul_of_nonneg_left h1.le hb]

/-! ### Functions that vanish on the special unitary group -/

omit [DecidableEq L] in
/-- A continuous function that vanishes on families of special unitary matrices is small on
families close to them. -/
theorem exists_small_near [Nonempty L] {g : (L → Matrix n n ℂ) → ℝ} (hg : Continuous g)
    (h0 : ∀ Y : L → Matrix n n ℂ, (∀ l, Y l ∈ specialUnitaryGroup n ℂ) → g Y = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ Y : L → Matrix n n ℂ, (∀ l, Y l ∉ farSet n δ) →
      |g Y| ≤ ε := by
  let S : Set (L → Matrix n n ℂ) :=
    (univ.pi fun _ ↦ {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ 1}) ∩ {Y | ε ≤ |g Y|}
  have hS : IsCompact S := (isCompact_univ_pi fun _ ↦ isCompact_defect_le 1).inter_right
    (isClosed_le continuous_const hg.abs)
  let q : (L → Matrix n n ℂ) → ℝ := fun Y ↦ ∑ l, (‖defect (Y l)‖ ^ 2 + ‖(Y l).det - 1‖ ^ 2)
  have hq : Continuous q := continuous_finsetSum _ fun l _ ↦
    (continuous_norm_defect_sq.comp (continuous_apply l)).add
      (continuous_norm_det_sq.comp (continuous_apply l))
  have hc : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  rcases S.eq_empty_or_nonempty with hSe | hSn
  · refine ⟨1, one_pos, fun Y hY ↦ ?_⟩
    by_contra h
    have : Y ∈ S := ⟨fun l _ ↦ (not_le.1 fun h' ↦ hY l (Or.inl h')).le, (not_le.1 h).le⟩
    rw [hSe] at this
    exact this
  · obtain ⟨Y₀, hY₀, hmin⟩ := hS.exists_isMinOn hSn hq.continuousOn
    have hpos : 0 < q Y₀ := by
      have hn : 0 ≤ q Y₀ := Finset.sum_nonneg fun l _ ↦ by positivity
      refine hn.lt_of_ne fun h ↦ ?_
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ by positivity).1 h.symm
      have hsu : ∀ l, Y₀ l ∈ specialUnitaryGroup n ℂ := by
        intro l
        have h1 := hz l (Finset.mem_univ l)
        have h2 : ‖defect (Y₀ l)‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg ‖defect (Y₀ l)‖, sq_nonneg ‖(Y₀ l).det - 1‖]
        have h3 : ‖(Y₀ l).det - 1‖ ^ 2 = 0 := by linarith
        rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
        exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)),
          sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))⟩
      have h4 : ε ≤ |g Y₀| := hY₀.2
      rw [h0 Y₀ hsu, abs_zero] at h4
      linarith
    refine ⟨min 1 (q Y₀ / (2 * Fintype.card L)), by positivity, fun Y hY ↦ ?_⟩
    by_contra h
    have h1 : ∀ l, ‖defect (Y l)‖ ^ 2 < min 1 (q Y₀ / (2 * Fintype.card L)) := fun l ↦
      not_le.1 fun h' ↦ hY l (Or.inl h')
    have h2 : ∀ l, ‖(Y l).det - 1‖ ^ 2 < min 1 (q Y₀ / (2 * Fintype.card L)) := fun l ↦
      not_le.1 fun h' ↦ hY l (Or.inr h')
    have hYS : Y ∈ S := ⟨fun l _ ↦ ((h1 l).trans_le (min_le_left _ _)).le, (not_le.1 h).le⟩
    have h3 : q Y₀ ≤ q Y := hmin hYS
    have h4 : q Y < ∑ _l : L, q Y₀ / Fintype.card L := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun l _ ↦ ?_
      have h5 := (h1 l).trans_le (min_le_right _ _)
      have h6 := (h2 l).trans_le (min_le_right _ _)
      calc _ < q Y₀ / (2 * Fintype.card L) + q Y₀ / (2 * Fintype.card L) := add_lt_add h5 h6
        _ = _ := by field_simp; ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at h4
    linarith

/-- **Families of links**: the mean of a continuous function that vanishes on families of special
unitary matrices tends to zero when both masses tend to infinity. -/
theorem tendsto_family_mean_zero [Nonempty n] [Nonempty L] {g : (L → Matrix n n ℂ) → ℝ}
    (hg : Continuous g)
    (h0 : ∀ Y : L → Matrix n n ℂ, (∀ l, Y l ∈ specialUnitaryGroup n ℂ) → g Y = 0) {C b : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hgb : ∀ Y, |g Y| ≤ C * Real.exp (b * totalDefect Y)) :
    Tendsto (fun p : ℝ × ℝ ↦ (∫ Y, g Y * familyWeight p.1 p.2 Y ∂(Measure.pi fun _ ↦ μ₁)) /
      linkIntegral μ₁ p.1 p.2 ^ Fintype.card L) (atTop ×ˢ atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hnear⟩ := exists_small_near hg h0 (half_pos hε)
  set N := Fintype.card L with hN
  have hfar := tendsto_farIntegral_div μ₁ hδ hb
  -- the bound of the far part tends to zero
  have hbound : Tendsto (fun p : ℝ × ℝ ↦ C * (N * (farIntegral μ₁ δ b p.1 p.2 /
      linkIntegral μ₁ p.1 p.2 * (Real.exp (b * δ) + farIntegral μ₁ δ b p.1 p.2 /
        linkIntegral μ₁ p.1 p.2) ^ (N - 1)))) (atTop ×ˢ atTop) (𝓝 0) := by
    have := ((hfar.mul ((hfar.const_add (Real.exp (b * δ))).pow (N - 1))).const_mul
      (N : ℝ)).const_mul C
    simpa using this
  filter_upwards [hbound.eventually (gt_mem_nhds (half_pos hε)),
    (eventually_ge_atTop (b + 1)).prod_mk (eventually_ge_atTop 0)] with p hp1 hp2
  obtain ⟨α, β⟩ := p
  obtain ⟨hα, hβ⟩ := hp2
  simp only at hp1 hα hβ ⊢
  have hα1 : 1 ≤ α := by linarith
  have hD := linkIntegral_pos μ₁ hα1 hβ
  set Z₀ := linkIntegral μ₁ α β with hZ₀
  set F := farIntegral μ₁ δ b α β with hF
  have hF0 : 0 ≤ F := integral_nonneg fun _ ↦ (linkWeight_pos _ _ _).le
  have hiw := integrable_familyWeight (L := L) μ₁ hα1 hβ
  have hif : ∀ l : L, Integrable (farWeight (n := n) δ (α - b) β l) (Measure.pi fun _ ↦ μ₁) :=
    fun l ↦ integrable_farWeight μ₁ δ (by linarith) hβ l
  have hpt : ∀ Y, ‖g Y * familyWeight α β Y‖ ≤
      ε / 2 * familyWeight α β Y + C * ∑ l, farWeight δ (α - b) β l Y := by
    intro Y
    have hw := familyWeight_pos α β Y
    have hs : 0 ≤ C * ∑ l, farWeight δ (α - b) β l Y :=
      mul_nonneg hC (Finset.sum_nonneg fun l _ ↦ farWeight_nonneg _ _ _ _ _)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw]
    by_cases h : ∀ l, Y l ∉ farSet n δ
    · have := mul_le_mul_of_nonneg_right (hnear Y h) hw.le
      linarith
    · push Not at h
      obtain ⟨l, hl⟩ := h
      have h1 : |g Y| * familyWeight α β Y ≤ C * familyWeight (α - b) β Y := by
        rw [← exp_totalDefect_mul_familyWeight, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hgb Y) hw.le
      have h2 : familyWeight (α - b) β Y ≤ ∑ l, farWeight δ (α - b) β l Y := by
        rw [← farWeight_eq δ (α - b) β hl]
        exact Finset.single_le_sum (f := fun l ↦ farWeight δ (α - b) β l Y)
          (fun k _ ↦ farWeight_nonneg _ _ _ _ _) (Finset.mem_univ l)
      have h3 : 0 ≤ ε / 2 * familyWeight α β Y := by positivity
      linarith [mul_le_mul_of_nonneg_left h2 hC]
  have hint : |∫ Y, g Y * familyWeight α β Y ∂(Measure.pi fun _ ↦ μ₁)| ≤
      ε / 2 * Z₀ ^ N + C * (N * (F * linkIntegral μ₁ (α - b) β ^ (N - 1))) := by
    have hsum := (integrable_finsetSum Finset.univ fun l _ ↦ hif l).const_mul C
    refine (norm_integral_le_of_norm_le ((hiw.const_mul (ε / 2)).add hsum)
      (Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_add' (hiw.const_mul (ε / 2)) hsum, integral_const_mul, integral_const_mul,
      integral_familyWeight, integral_finsetSum _ fun l _ ↦ hif l]
    simp only [integral_farWeight]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hZs : linkIntegral μ₁ (α - b) β ≤ (Real.exp (b * δ) + F / Z₀) * Z₀ := by
    rw [add_mul, div_mul_cancel₀ _ hD.ne']
    exact linkIntegral_sub_le μ₁ hb hα hβ
  have hZs0 : 0 ≤ linkIntegral μ₁ (α - b) β := (linkIntegral_pos μ₁ (by linarith) hβ).le
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hD N), div_lt_iff₀ (pow_pos hD N)]
  refine hint.trans_lt ?_
  have hNpos : 0 < N := Fintype.card_pos
  have h5 : F * linkIntegral μ₁ (α - b) β ^ (N - 1) ≤
      F / Z₀ * (Real.exp (b * δ) + F / Z₀) ^ (N - 1) * Z₀ ^ N := by
    calc _ ≤ F * ((Real.exp (b * δ) + F / Z₀) * Z₀) ^ (N - 1) := by gcongr
      _ = _ := by
        obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, mul_pow, pow_succ]
        field_simp
  have h6 : C * (N * (F * linkIntegral μ₁ (α - b) β ^ (N - 1))) ≤
      C * (N * (F / Z₀ * (Real.exp (b * δ) + F / Z₀) ^ (N - 1))) * Z₀ ^ N := by
    calc _ ≤ C * (N * (F / Z₀ * (Real.exp (b * δ) + F / Z₀) ^ (N - 1) * Z₀ ^ N)) := by gcongr
      _ = _ := by ring
  have h7 := mul_lt_mul_of_pos_right hp1 (pow_pos hD N)
  linarith

/-! ### Averages over a group -/

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
  {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  (η : Measure G) [IsProbabilityMeasure η]

/-- Averaging over a group of linear isometries does not change the integral with an invariant
weight. -/
theorem integral_average_mul (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (hρ : Continuous fun p : G × E ↦ ρ p.1 p.2) {f w B : E → ℝ} (hf : Continuous f)
    (hw : Continuous w) (hinv : ∀ u x, w (ρ u x) = w x) (hB : Integrable B m)
    (hb : ∀ u x, ‖f (ρ u x) * w x‖ ≤ B x) :
    Integrable (fun x ↦ (∫ u, f (ρ u x) ∂η) * w x) m ∧
      ∫ x, (∫ u, f (ρ u x) ∂η) * w x ∂m = ∫ x, f x * w x ∂m := by
  have hprod : Integrable (fun q : G × E ↦ f (ρ q.1 q.2) * w q.2) (η.prod m) :=
    (hB.comp_snd η).mono' ((hf.comp hρ).mul (hw.comp continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ hb q.1 q.2)
  refine ⟨by simpa only [integral_mul_const] using hprod.integral_prod_right, ?_⟩
  have hu : ∀ u, ∫ x, f (ρ u x) * w x ∂m = ∫ x, f x * w x ∂m := by
    intro u
    have h := (measurePreserving_linearIsometryEquiv m (ρ u)).integral_comp
      (ρ u).toHomeomorph.measurableEmbedding (fun x ↦ f x * w x)
    simpa [hinv] using h
  calc _ = ∫ x, ∫ u, f (ρ u x) * w x ∂η ∂m := by simp only [integral_mul_const]
    _ = ∫ u, ∫ x, f (ρ u x) * w x ∂m ∂η := (integral_integral_swap hprod).symm
    _ = _ := by simp [hu]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_average [CompactSpace G] (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (hρ : Continuous fun p : G × E ↦ ρ p.1 p.2) {f : E → ℝ} (hf : Continuous f) :
    Continuous fun x ↦ ∫ u, f (ρ u x) ∂η := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have h : Continuous (Function.uncurry fun (x : E) (u : G) ↦ f (ρ u x)) :=
    hf.comp (hρ.comp (continuous_snd.prodMk continuous_fst))
  simpa using continuous_parametric_integral_of_continuous (μ := η) h isCompact_univ

end Average

/-! ### The orbifold lattice -/

section Lattice

variable {Λ D : Type*} [Fintype Λ] [Fintype D] [LinearOrder D]

omit [DecidableEq L] in
theorem familyWeight_eq (α β : ℝ) (Y : L → Matrix n n ℂ) :
    familyWeight α β Y =
      Real.exp (-(α * totalDefect Y + β * ∑ l, ‖(Y l).det - 1‖ ^ 2)) := by
  rw [familyWeight, totalDefect, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  rfl

theorem isUnitaryHom_subtype : IsUnitaryHom (specialUnitaryGroup n ℂ).subtype :=
  ⟨fun g ↦ mul_eq_one_comm.1
    (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 g.property).1)⟩

omit [DecidableEq L] in
theorem linkAction_coe (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) (l : L) :
    linkAction L isUnitaryHom_subtype u Y l = (u l : Matrix n n ℂ) * Y l := rfl

omit [DecidableEq L] in
theorem familyWeight_linkAction (α β : ℝ) (u : L → specialUnitaryGroup n ℂ)
    (Y : L → Matrix n n ℂ) :
    familyWeight α β (linkAction L isUnitaryHom_subtype u Y) = familyWeight α β Y := by
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hu := mem_specialUnitaryGroup_iff.1 (u l).property
  have hdet : (linkAction L isUnitaryHom_subtype u Y l).det = (Y l).det := by
    rw [linkAction_coe, det_mul, hu.2, one_mul]
  rw [linkWeight, linkWeight, hdet, linkAction_coe,
    norm_defect_unitary_mul (mem_unitaryGroup_iff.1 hu.1)]

omit [DecidableEq L] in
theorem totalDefect_linkAction (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    totalDefect (linkAction L isUnitaryHom_subtype u Y) = totalDefect Y :=
  Finset.sum_congr rfl fun l _ ↦ by
    rw [linkAction_coe, norm_defect_unitary_mul (mem_unitaryGroup_iff.1
      (mem_specialUnitaryGroup_iff.1 (u l).property).1)]

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  (Γ : SpacetimeLattice Λ D) (P : Couplings)

omit [DecidableEq L] in
/-- The average over the group of a function of the links is constant on families of special
unitary matrices, equal to its mean over the group. -/
theorem average_eq_mean [ν.IsHaarMeasure] (f : (L → Matrix n n ℂ) → ℝ) {Y : L → Matrix n n ℂ}
    (hY : ∀ l, Y l ∈ specialUnitaryGroup n ℂ) :
    ∫ u, f (linkAction L isUnitaryHom_subtype u Y) ∂(Measure.pi fun _ ↦ ν) =
      ∫ V : L → specialUnitaryGroup n ℂ, f (fun l ↦ V l) ∂(Measure.pi fun _ ↦ ν) := by
  have hright : (Measure.pi fun _ : L ↦ ν).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  let w : L → specialUnitaryGroup n ℂ := fun l ↦ ⟨Y l, hY l⟩
  exact integral_mul_right_eq_self (fun V : L → specialUnitaryGroup n ℂ ↦ f fun l ↦ V l) w

/-- **The mean of a continuous function over families of links** tends to its mean over the
special unitary group when both masses tend to infinity. -/
theorem tendsto_family_mean [Nonempty n] [ν.IsHaarMeasure]
    {f : (L → Matrix n n ℂ) → ℝ} (hf : Continuous f) {C b : ℝ} (hb : 0 ≤ b)
    (hfb : ∀ Y, |f Y| ≤ C * Real.exp (b * totalDefect Y)) :
    Tendsto (fun p : ℝ × ℝ ↦ (∫ Y, f Y * familyWeight p.1 p.2 Y ∂(Measure.pi fun _ ↦ μ₁)) /
      linkIntegral μ₁ p.1 p.2 ^ Fintype.card L) (atTop ×ˢ atTop)
      (𝓝 (∫ V : L → specialUnitaryGroup n ℂ, f (fun l ↦ V l) ∂(Measure.pi fun _ ↦ ν))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ V : L → specialUnitaryGroup n ℂ, f (fun l ↦ V l)
      ∂(Measure.pi fun _ ↦ ν) := ⟨_, rfl⟩
  rw [← hc]
  rcases isEmpty_or_nonempty L with hL | hL
  · -- without links the mean is a value of `f`
    have hf0 : ∀ Y, f Y = c := fun Y ↦ by
      rw [hc, integral_congr_ae (g := fun _ ↦ f Y)
        (Eventually.of_forall fun V ↦ congrArg f (Subsingleton.elim _ _))]
      simp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 0)] with p hp
    simp only [hf0]
    rw [integral_const_mul, integral_familyWeight,
      mul_div_cancel_right₀ _ (pow_pos (linkIntegral_pos μ₁ hp.1 hp.2) _).ne']
  have hρc : Continuous fun p : (L → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦
      linkAction L isUnitaryHom_subtype p.1 p.2 := continuous_linkAction _ continuous_subtypeVal
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hfb 0)) (Real.exp_pos _)
  let F : (L → Matrix n n ℂ) → ℝ := fun Y ↦
    ∫ u, f (linkAction L isUnitaryHom_subtype u Y) ∂(Measure.pi fun _ ↦ ν)
  have hFc : Continuous F := continuous_average _ _ hρc hf
  have hfu : ∀ (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ),
      |f (linkAction L isUnitaryHom_subtype u Y)| ≤ C * Real.exp (b * totalDefect Y) := by
    intro u Y
    have := hfb (linkAction L isUnitaryHom_subtype u Y)
    rwa [totalDefect_linkAction] at this
  have hFb : ∀ Y, |F Y| ≤ C * Real.exp (b * totalDefect Y) := fun Y ↦ by
    have h : ∀ u, ‖f (linkAction L isUnitaryHom_subtype u Y)‖ ≤
        C * Real.exp (b * totalDefect Y) := fun u ↦ hfu u Y
    simpa using norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : L ↦ ν)
      (Eventually.of_forall h)
  have hFz : ∀ Y : L → Matrix n n ℂ, (∀ l, Y l ∈ specialUnitaryGroup n ℂ) → F Y - c = 0 :=
    fun Y hY ↦ by rw [sub_eq_zero, hc]; exact average_eq_mean ν f hY
  have hgb : ∀ Y, |F Y - c| ≤ (C + |c|) * Real.exp (b * totalDefect Y) := fun Y ↦ by
    have h1 : (1 : ℝ) ≤ Real.exp (b * totalDefect Y) :=
      Real.one_le_exp (mul_nonneg hb (totalDefect_nonneg Y))
    calc |F Y - c| ≤ |F Y| + |c| := abs_sub _ _
      _ ≤ C * Real.exp (b * totalDefect Y) + |c| * Real.exp (b * totalDefect Y) :=
          add_le_add (hFb Y) (le_mul_of_one_le_right (abs_nonneg _) h1)
      _ = _ := by ring
  have key := tendsto_family_mean_zero μ₁ (hFc.sub continuous_const) hFz
    (add_nonneg hC (abs_nonneg c)) hb hgb
  have hlim := key.add_const c
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [(eventually_ge_atTop (b + 1)).prod_mk (eventually_ge_atTop 0)] with p hp
  obtain ⟨hα, hβ⟩ := hp
  have hα1 : 1 ≤ p.1 := by linarith
  have hD := pow_pos (linkIntegral_pos μ₁ hα1 hβ) (Fintype.card L)
  have hiw := integrable_familyWeight (L := L) μ₁ hα1 hβ
  have his : Integrable (fun Y : L → Matrix n n ℂ ↦ C * familyWeight (p.1 - b) p.2 Y)
      (Measure.pi fun _ ↦ μ₁) := (integrable_familyWeight μ₁ (by linarith) hβ).const_mul C
  obtain ⟨hFi, hsame⟩ := integral_average_mul (Measure.pi fun _ : L ↦ μ₁)
    (Measure.pi fun _ : L ↦ ν) (linkAction L isUnitaryHom_subtype) hρc hf
    (continuous_familyWeight p.1 p.2) (familyWeight_linkAction p.1 p.2) his fun u Y ↦ by
      have hw := familyWeight_pos p.1 p.2 Y
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw,
        ← exp_totalDefect_mul_familyWeight, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hfu u Y) hw.le
  change (∫ Y, (F Y - c) * familyWeight p.1 p.2 Y ∂(Measure.pi fun _ ↦ μ₁)) / _ + c = _
  simp only [sub_mul]
  rw [integral_sub hFi (hiw.const_mul c), integral_const_mul, integral_familyWeight, hsame,
    sub_div, mul_div_cancel_right₀ _ hD.ne', sub_add_cancel]

/-- The integral over the temporal links is continuous in the spatial links. -/
theorem continuous_reduced {F : Observable n Λ D} (hF : Continuous F) :
    Continuous (reduced ν Γ P F) := by
  have hj : Continuous fun (U : Λ → specialUnitaryGroup n ℂ) x ↦ (U x : Matrix n n ℂ) :=
    continuous_pi fun x ↦ continuous_subtypeVal.comp (continuous_apply x)
  have hS : Continuous fun q : (Λ × D → Matrix n n ℂ) × (Λ → Matrix n n ℂ) ↦
      restAction Γ P q.1 q.2 :=
    (contDiff_restAction (m := 0) Γ P contDiff_fst contDiff_snd).continuous
  have hpair : Continuous fun q : (Λ × D → Matrix n n ℂ) × (Λ → specialUnitaryGroup n ℂ) ↦
      ((√(P.scale D) • q.1, fun x ↦ (q.2 x : Matrix n n ℂ)) :
        (Λ × D → Matrix n n ℂ) × (Λ → Matrix n n ℂ)) :=
    ((continuous_const_smul (√(P.scale D))).comp continuous_fst).prodMk
      (hj.comp continuous_snd)
  have h : Continuous (Function.uncurry fun (Y : Λ × D → Matrix n n ℂ)
      (U : Λ → specialUnitaryGroup n ℂ) ↦ F (√(P.scale D) • Y, fun x ↦ U x) *
        Real.exp (-restAction Γ P (√(P.scale D) • Y) fun x ↦ U x)) :=
    (hF.comp hpair).mul (Real.continuous_exp.comp (hS.comp hpair).neg)
  have h' := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : Λ ↦ ν) h isCompact_univ
  simp only [Measure.restrict_univ] at h'
  exact h'

omit [BorelSpace (specialUnitaryGroup n ℂ)] in
theorem reduced_defect_growth {F : Observable n Λ D} (hF : HasGaussianGrowth F) :
    ∃ C b : ℝ, 0 ≤ b ∧ ∀ Y, |reduced ν Γ P F Y| ≤ C * Real.exp (b * totalDefect Y) := by
  obtain ⟨C, b, hb, h⟩ := reduced_growth ν Γ P hF
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h 0)) (Real.exp_pos _)
  refine ⟨C * Real.exp (b * (Fintype.card (Λ × D) * (3 * ‖(1 : Matrix n n ℂ)‖ ^ 2))), b, hb,
    fun Y ↦ (h Y).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hb
  have h1 := two_mul_sum_norm_sq_le (κ := 0) le_rfl Y
  have h2 : Laplace.sumPotential (Λ × D) (linkPotential 0) Y = totalDefect Y :=
    Finset.sum_congr rfl fun l _ ↦ by rw [linkPotential, zero_mul, add_zero]
  rw [h2] at h1
  have h3 : 0 ≤ ∑ l, ‖Y l‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

omit [BorelSpace (specialUnitaryGroup n ℂ)] [IsProbabilityMeasure ν] in
/-- The orbifold integral with independent masses `m² > 0` and `m²_U(1)`. -/
theorem orbifoldIntegral_eq_family (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure]
    (μ₁ : Measure (Matrix n n ℂ)) [μ₁.IsAddHaarMeasure] {m2 : ℝ} (hm : 0 < m2) (mU2 : ℝ) :
    ∃ J : ℝ, J ≠ 0 ∧ ∀ F : Observable n Λ D, orbifoldIntegral μ ν Γ P m2 mU2 F =
      J * ∫ Y, reduced ν Γ P F Y *
        familyWeight (m2 * P.massCoeff D) (mU2 * (4 * P.massCoeff D)) Y
          ∂(Measure.pi fun _ ↦ μ₁) := by
  obtain ⟨J, hJ, h⟩ := orbifoldIntegral_eq ν Γ P μ (4 * mU2 / m2) m2
  have hκ : 4 * mU2 / m2 / 4 * m2 = mU2 := by field_simp
  rw [hκ] at h
  have hμ := Measure.isAddLeftInvariant_eq_smul μ (Measure.pi fun _ : Λ × D ↦ μ₁)
  have hk0 := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ
    (Measure.pi fun _ : Λ × D ↦ μ₁)
  generalize μ.addHaarScalarFactor (Measure.pi fun _ : Λ × D ↦ μ₁) = k at hμ hk0
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  refine ⟨J * k, mul_ne_zero hJ.ne' hk, fun F ↦ ?_⟩
  rw [h F, hμ, integral_smul_nnreal_measure, mul_assoc, NNReal.smul_def, smul_eq_mul]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  simp only
  rw [familyWeight_eq]
  congr 3
  simp only [Laplace.sumPotential, linkPotential, totalDefect, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  field_simp

omit [LinearOrder D] [MeasurableSpace (specialUnitaryGroup n ℂ)]
  [BorelSpace (specialUnitaryGroup n ℂ)] in
theorem hasGaussianGrowth_one :
    HasGaussianGrowth (fun _ : (Λ × D → Matrix n n ℂ) × (Λ → Matrix n n ℂ) ↦ (1 : ℝ)) :=
  ⟨1, 0, le_rfl, fun Z U ↦ by simp⟩

omit [BorelSpace (specialUnitaryGroup n ℂ)] [IsProbabilityMeasure ν] in
theorem integral_reduced_div [Nonempty n] (F : Observable n Λ D) :
    (∫ V : Λ × D → specialUnitaryGroup n ℂ, reduced ν Γ P F (fun l ↦ V l)
      ∂(Measure.pi fun _ ↦ ν)) / (∫ V : Λ × D → specialUnitaryGroup n ℂ,
        reduced ν Γ P (fun _ ↦ 1) (fun l ↦ V l) ∂(Measure.pi fun _ ↦ ν)) =
      wilsonMean (specialUnitaryGroup n ℂ).subtype ν ν Γ P F := by
  have h1 := integral_reduced ν Γ P ν (isUnitaryHom_subtype (n := n)) F
  have h2 := integral_reduced ν Γ P ν (isUnitaryHom_subtype (n := n)) fun _ ↦ (1 : ℝ)
  rw [wilsonMean, ← mul_div_mul_left (wilsonIntegral _ ν ν Γ P F) _
    (Real.exp_pos (-actionConstant n Λ D P)).ne', ← h1, ← h2]
  rfl

theorem tendsto_reduced_mean [Nonempty n] [ν.IsHaarMeasure] {F : Observable n Λ D}
    (hF : Continuous F) (hFg : HasGaussianGrowth F) :
    Tendsto (fun q : ℝ × ℝ ↦
      (∫ Y, reduced ν Γ P F Y * familyWeight q.1 q.2 Y ∂(Measure.pi fun _ ↦ μ₁)) /
        linkIntegral μ₁ q.1 q.2 ^ Fintype.card (Λ × D)) (atTop ×ˢ atTop)
      (𝓝 (∫ V : Λ × D → specialUnitaryGroup n ℂ, reduced ν Γ P F (fun l ↦ V l)
        ∂(Measure.pi fun _ ↦ ν))) := by
  classical
  obtain ⟨C, b, hb, h⟩ := reduced_defect_growth ν Γ P hFg
  exact tendsto_family_mean μ₁ ν (continuous_reduced ν Γ P hF) hb h

theorem tendsto_reduced_ratio [Nonempty n] [ν.IsHaarMeasure] {F : Observable n Λ D}
    (hF : Continuous F) (hFg : HasGaussianGrowth F) :
    Tendsto (fun q : ℝ × ℝ ↦
      (∫ Y, reduced ν Γ P F Y * familyWeight q.1 q.2 Y ∂(Measure.pi fun _ ↦ μ₁)) /
        ∫ Y, reduced ν Γ P (fun _ ↦ 1) Y * familyWeight q.1 q.2 Y ∂(Measure.pi fun _ ↦ μ₁))
      (atTop ×ˢ atTop) (𝓝 (wilsonMean (specialUnitaryGroup n ℂ).subtype ν ν Γ P F)) := by
  have hpos := integral_reduced_one_pos ν Γ P ν
    (ι := (specialUnitaryGroup n ℂ).subtype) continuous_subtypeVal
  have hlim := (tendsto_reduced_mean μ₁ ν Γ P hF hFg).div
    (tendsto_reduced_mean μ₁ ν Γ P continuous_const hasGaussianGrowth_one) hpos.ne'
  rw [integral_reduced_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 0)] with q hq
  rw [Pi.div_apply, div_div_div_cancel_right₀
    (pow_pos (linkIntegral_pos μ₁ hq.1 hq.2) (Fintype.card (Λ × D))).ne']

/-- **The infinite-mass limit of the orbifold lattice** (arXiv:2506.00755v4, Section 3.3). On a
finite lattice of any dimension and for every `N ≥ 1`, the expectation of every continuous
observable of at most Gaussian growth, in particular of every bounded continuous one, in the theory
`eq:4d_lattice-action`, `eq:deltaS_orbifold` with the flat measure converges to its expectation with
the Wilson action and the Haar measure of `SU(N)` as `m²` and `m²_U(1)` tend to infinity. The two
masses are independent. -/
theorem tendsto_orbifoldMean [Nonempty n] [ν.IsHaarMeasure]
    (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure]
    {F : Observable n Λ D} (hF : Continuous F) (hFg : HasGaussianGrowth F) :
    Tendsto (fun p : ℝ × ℝ ↦ orbifoldMean μ ν Γ P p.1 p.2 F) (atTop ×ˢ atTop)
      (𝓝 (wilsonMean (specialUnitaryGroup n ℂ).subtype ν ν Γ P F)) := by
  let μ₁ : Measure (Matrix n n ℂ) := Measure.addHaar
  have hA : 0 < P.massCoeff D := P.massCoeff_pos
  have hpar : Tendsto (fun p : ℝ × ℝ ↦ (p.1 * P.massCoeff D, p.2 * (4 * P.massCoeff D)))
      (atTop ×ˢ atTop) (atTop ×ˢ atTop) :=
    (tendsto_id.atTop_mul_const hA).prodMap (tendsto_id.atTop_mul_const (by positivity))
  refine ((tendsto_reduced_ratio μ₁ ν Γ P hF hFg).comp hpar).congr' ?_
  filter_upwards [(eventually_gt_atTop 0).prod_mk (eventually_ge_atTop 0)] with p hp
  obtain ⟨J, hJ, h⟩ := orbifoldIntegral_eq_family ν Γ P μ μ₁ hp.1 p.2
  rw [orbifoldMean, h, h, mul_div_mul_left _ _ hJ]
  rfl

end Lattice

end LGT.Orbifold
