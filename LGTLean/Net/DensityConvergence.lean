/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DensityCoupling
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# New values with a density, for labels with small sets

Let `Y` be a compact metric space with a probability measure, `F ≥ 0` a square-integrable function
on `Y^I`, and `w` a bounded function. Replace `Y` by finitely many labels `x` with the laws `κ x`,
which are concentrated on sets `s x ⊆ Y`, as in `LGTLean/Net/LabelConvergence.lean`.

* `LGT.exists_condRoot_close`: **the function `(∫ F² dκ) ^ (1/2)` of the labels is near to `F` in
  the norm of `L²`**, if the sets of all but a small part of the labels are small.
* `LGT.exists_densityGain_le`: so the gain of `F` with the density `w` is at most that of the
  function of the labels with the lifted density, up to `ε`.

For `w = 1` the second statement holds without `ε` (`LGT.updateGain_le`), by the inequality of
Cauchy and Schwarz for given labels. For another `w` the two values are not independent for given
labels, and this proof fails.
-/

open MeasureTheory Function Finset Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT

/-- The square of a sum of three terms. -/
theorem add_three_sq_le (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 9 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  set M := max a (max b c) with hM
  have ha : a ≤ M := le_max_left _ _
  have hb : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hc : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : M ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    rcases max_choice a (max b c) with h | h
    · rw [hM, h, add_assoc]; exact le_self_add
    · rcases max_choice b c with h' | h'
      · rw [hM, h, h', add_right_comm]; exact le_add_self
      · rw [hM, h, h']; exact le_add_self
  calc _ ≤ (M + M + M) ^ 2 := by gcongr
    _ = 9 * M ^ 2 := by ring
    _ ≤ _ := by gcongr

/-! ### The joint law of a point and a conditional value -/

section Joint

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- The joint law. -/
def jointLaw (Q : Measure A) (L : A → Measure B) : Measure (A × B) :=
  Q.bind fun a ↦ (Measure.dirac a).prod (L a)

theorem lintegral_jointLaw {Q : Measure A} {L : A → Measure B} [∀ a, IsProbabilityMeasure (L a)]
    (hL : Measurable L) {H : A × B → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂jointLaw Q L = ∫⁻ a, ∫⁻ b, H (a, b) ∂L a ∂Q := by
  rw [jointLaw, Measure.lintegral_bind
    (measurable_prod_kernel Measure.measurable_dirac hL).aemeasurable hH.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [lintegral_prod _ hH.aemeasurable, lintegral_dirac' _ hH.lintegral_prod_right']

end Joint

variable {I Y : Type*} [Fintype I]

section Root

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {κ : Ω → Measure Ω'}
  [∀ x, IsProbabilityMeasure (κ x)]

omit [MeasurableSpace Ω] [∀ (x : Ω), IsProbabilityMeasure (κ x)] in
/-- The inequality of Minkowski. -/
theorem condRoot_le_add {F G D : (I → Ω') → ℝ≥0∞} (hF : Measurable F) (hD : Measurable D)
    (h : ∀ U, G U ≤ F U + D U) (x : I → Ω) : condRoot κ G x ≤ condRoot κ F x + condRoot κ D x := by
  have h1 := ENNReal.lintegral_Lp_add_le (μ := piKernel κ x) (p := 2) hF.aemeasurable
    hD.aemeasurable one_le_two
  simp only [ENNReal.rpow_ofNat, Pi.add_apply] at h1
  refine le_trans ?_ h1
  rw [condRoot]
  gcongr with U
  exact h U

omit [MeasurableSpace Ω] in
/-- A lower bound of the function is one of the root. -/
theorem le_condRoot {F : (I → Ω') → ℝ≥0∞} {c : ℝ≥0∞} {x : I → Ω}
    (h : ∀ᵐ U ∂piKernel κ x, c ≤ F U) : c ≤ condRoot κ F x := by
  have h1 : c ^ 2 ≤ condRoot κ F x ^ 2 := by
    rw [sq_condRoot]
    refine le_trans (le_of_eq (by simp)) (lintegral_mono_ae (f := fun _ ↦ c ^ 2)
      (h.mono fun U hU ↦ pow_le_pow_left' hU 2))
  by_contra h2
  exact absurd h1 (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero (not_le.1 h2)))

end Root

variable [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ]

/-- A small positive number. -/
theorem exists_ofReal_small (c : ℝ≥0∞) (hc : c ≠ ∞) {e : ℝ≥0∞} (he : e ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ c * ENNReal.ofReal δ ≤ e := by
  have h1 : Tendsto (fun x : ℝ ↦ c * ENNReal.ofReal x) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ ↦ ENNReal.ofReal x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h2 (.inr hc)
  obtain ⟨x, ⟨hx, hx1⟩, hx0⟩ := ((((h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 he)))).and
    (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (zero_lt_one (α := ℝ))))).and
      self_mem_nhdsWithin).exists
  exact ⟨x, hx0, hx1, hx⟩

/-- A continuous function near to a function in `L²`. -/
theorem exists_continuous_near {F : (I → Y) → ℝ≥0∞} (hF : Measurable F)
    (hN : ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (φ : (I → Y) → ℝ) (D : (I → Y) → ℝ≥0∞), Continuous φ ∧ Measurable D ∧
      (∀ U, F U ≤ ENNReal.ofReal (φ U) + D U) ∧ (∀ U, ENNReal.ofReal (φ U) ≤ F U + D U) ∧
        ∫⁻ U, D U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≤ ε := by
  set π : Measure (I → Y) := Measure.pi fun _ ↦ μ with hπ
  have hfin : ∀ᵐ U ∂π, F U < ∞ := by
    refine (ae_lt_top (hF.pow_const 2) hN).mono fun U hU ↦ ?_
    by_contra h
    rw [not_lt, top_le_iff] at h
    simp [h] at hU
  have hmem : MemLp (fun U ↦ (F U).toReal) 2 π := by
    refine (memLp_two_iff_integrable_sq hF.ennreal_toReal.aestronglyMeasurable).2 ?_
    have h1 := integrable_toReal_of_lintegral_ne_top (hF.pow_const 2).aemeasurable hN
    simpa only [ENNReal.toReal_pow] using h1
  have he : (ε / 4) ^ (1 / 2 : ℝ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    simp [hε]
  obtain ⟨φ, hφ, -⟩ := hmem.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top he
  refine ⟨φ, fun U ↦ (F U - ENNReal.ofReal (φ U)) + (ENNReal.ofReal (φ U) - F U), φ.continuous,
    ?_, fun U ↦ ?_, fun U ↦ ?_, ?_⟩
  · have h1 : Measurable fun U ↦ ENNReal.ofReal (φ U) := φ.continuous.measurable.ennreal_ofReal
    exact (hF.sub h1).add (h1.sub hF)
  · exact le_add_tsub.trans (add_le_add_right le_self_add _)
  · exact le_add_tsub.trans (add_le_add_right le_add_self _)
  · have h1 : ∫⁻ U, ‖(F U).toReal - φ U‖ₑ ^ 2 ∂π ≤ ε / 4 := by
      have h2 := pow_le_pow_left' hφ 2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hF.ennreal_toReal.sub φ.continuous.measurable).aestronglyMeasurable] at h2
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h2
      rw [sq_sqrt, sq_sqrt] at h2
      exact h2
    have h2 : ∀ᵐ U ∂π, ((F U - ENNReal.ofReal (φ U)) + (ENNReal.ofReal (φ U) - F U)) ^ 2 ≤
        4 * ‖(F U).toReal - φ U‖ₑ ^ 2 := hfin.mono fun U hU ↦ by
      have h3 : F U = ENNReal.ofReal (F U).toReal := (ENNReal.ofReal_toReal hU.ne).symm
      set y := (F U).toReal with hy
      have h4 : ENNReal.ofReal y - ENNReal.ofReal (φ U) ≤ ‖y - φ U‖ₑ := by
        refine tsub_le_iff_right.2 ?_
        rw [Real.eNorm_eq_ofReal_abs]
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        linarith [le_abs_self (y - φ U)]
      have h5 : ENNReal.ofReal (φ U) - ENNReal.ofReal y ≤ ‖y - φ U‖ₑ := by
        refine tsub_le_iff_right.2 ?_
        rw [Real.eNorm_eq_ofReal_abs]
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        linarith [neg_abs_le (y - φ U)]
      rw [h3]
      calc _ ≤ (‖y - φ U‖ₑ + ‖y - φ U‖ₑ) ^ 2 := by gcongr
        _ = _ := by ring
    refine (lintegral_mono_ae h2).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num)]
    calc _ ≤ 4 * (ε / 4) := by gcongr
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

omit [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The configurations with a value in a given small set. -/
theorem measure_pi_exists_le {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] {p : X → Prop} {r : ℝ≥0∞} (hp : m {x | p x} ≤ r) :
    (Measure.pi fun _ : I ↦ m) {x | ∃ i, p (x i)} ≤ Fintype.card I * r := by
  have h4 : {x : I → X | ∃ i, p (x i)} = ⋃ i : I, (fun x : I → X ↦ x i) ⁻¹' {x | p x} := by
    ext x; simp
  rw [h4]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (sum_le_card_nsmul _ _ r fun i _ ↦ ?_).trans (by simp)
  rw [(measurePreserving_eval (fun _ : I ↦ m) i).measure_preimage
    (MeasurableSet.of_discrete).nullMeasurableSet]
  exact hp

/-- **The function of the labels is near to the function.** -/
theorem exists_condRoot_close {F : (I → Y) → ℝ≥0∞} (hF : Measurable F)
    (hN : ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (X : Type) [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X] (m : Measure X)
      [IsProbabilityMeasure m] (κ : X → Measure Y) [∀ x, IsProbabilityMeasure (κ x)]
      (_ : m.bind κ = μ) (s : X → Set Y) (_ : ∀ x, ∀ᵐ y ∂κ x, y ∈ s x)
      (_ : m {x | ¬ ∃ y, s x ⊆ Metric.ball y δ} ≤ ENNReal.ofReal δ),
      ∫⁻ x, ∫⁻ U, (F U - condRoot κ F x) ^ 2 ∂piKernel κ x ∂(Measure.pi fun _ : I ↦ m) ≤ ε := by
  have he : ε / 36 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε, by norm_num⟩
  obtain ⟨φ, D, hφ, hD, h1, h2, h3⟩ := exists_continuous_near (μ := μ) hF hN he
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ U, φ U ≤ n := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge C
    exact ⟨n, fun U ↦ (le_abs_self _).trans ((hC U trivial).trans hn)⟩
  obtain ⟨η, hη, hη1, hη2⟩ := exists_ofReal_small 1 ENNReal.one_ne_top he
  rw [one_mul] at hη2
  have hη3 : ENNReal.ofReal η ^ 2 ≤ ε / 36 := by
    refine le_trans ?_ hη2
    rw [sq]
    exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 hη1)
  obtain ⟨δ₁, hδ₁, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hφ) η hη
  set c : ℝ≥0∞ := n ^ 2 * Fintype.card I with hc
  obtain ⟨δ₂, hδ₂, -, hδ₂'⟩ := exists_ofReal_small c (by finiteness) he
  refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂,
    fun δ hδ hδ0 X _ _ _ m _ κ _ hκ s hs hsmall ↦ ?_⟩
  have hκm : Measurable κ := .of_discrete
  have hφm : Measurable fun U ↦ ENNReal.ofReal (φ U) := hφ.measurable.ennreal_ofReal
  set R : Set (I → X) := {x | ∃ i, ¬ ∃ y, s (x i) ⊆ Metric.ball y δ} with hR
  have hRm : (Measure.pi fun _ : I ↦ m) R ≤ Fintype.card I * ENNReal.ofReal δ :=
    measure_pi_exists_le hsmall
  -- the continuous function
  have h4 : ∀ x : I → X, ∀ᵐ U ∂piKernel κ x, (ENNReal.ofReal (φ U) -
      condRoot κ (fun U ↦ ENNReal.ofReal (φ U)) x) ^ 2 ≤
        ENNReal.ofReal η ^ 2 + R.indicator (fun _ ↦ (n : ℝ≥0∞) ^ 2) x := fun x ↦ by
    have h5 : ∀ᵐ U ∂piKernel κ x, ∀ i, U i ∈ s (x i) := ae_all_iff.2 fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun i ↦ κ (x i)) i).ae (hs (x i))
    by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx]
      refine .of_forall fun U ↦ le_add_left (pow_le_pow_left' (tsub_le_self.trans ?_) 2)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hn U)
    · refine h5.mono fun U hU ↦ le_add_right (pow_le_pow_left' (tsub_le_iff_left.2 ?_) 2)
      rw [← tsub_le_iff_right]
      refine le_condRoot (h5.mono fun U' hU' ↦ ?_)
      rw [tsub_le_iff_right]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      have h6 : dist U U' < δ₁ := by
        refine (dist_pi_lt_iff hδ₁).2 fun i ↦ ?_
        have h7 : ∃ y, s (x i) ⊆ Metric.ball y δ := by
          by_contra h
          exact hx ⟨i, h⟩
        obtain ⟨y, hy⟩ := h7
        have h8 := hy (hU i)
        have h9 := hy (hU' i)
        rw [Metric.mem_ball] at h8 h9
        have h10 := dist_triangle_right (U i) (U' i) y
        have h11 := hδ0.trans (min_le_left _ _)
        linarith
      have h7 := hu h6
      rw [Real.dist_eq] at h7
      linarith [(abs_lt.1 h7).2]
  have h5 : ∀ x : I → X, ∫⁻ U, (F U - condRoot κ F x) ^ 2 ∂piKernel κ x ≤
      9 * (∫⁻ U, D U ^ 2 ∂piKernel κ x + (ENNReal.ofReal η ^ 2 +
        R.indicator (fun _ ↦ (n : ℝ≥0∞) ^ 2) x) + ∫⁻ U, D U ^ 2 ∂piKernel κ x) := fun x ↦ by
    have h6 : ∀ᵐ U ∂piKernel κ x, (F U - condRoot κ F x) ^ 2 ≤ 9 * (D U ^ 2 +
        (ENNReal.ofReal η ^ 2 + R.indicator (fun _ ↦ (n : ℝ≥0∞) ^ 2) x) +
          condRoot κ D x ^ 2) := (h4 x).mono fun U hU ↦ by
      refine le_trans ?_ ((add_three_sq_le (D U) _ (condRoot κ D x)).trans (by gcongr))
      refine pow_le_pow_left' (tsub_le_iff_right.2 ((h1 U).trans ?_)) 2
      set p := ENNReal.ofReal (φ U) with hp
      set q := condRoot κ (fun U ↦ ENNReal.ofReal (φ U)) x with hq
      have h7 : q ≤ condRoot κ F x + condRoot κ D x := condRoot_le_add hF hD h2 x
      calc _ ≤ (p - q + q) + D U := by gcongr; exact le_tsub_add
        _ ≤ (p - q + (condRoot κ F x + condRoot κ D x)) + D U := by gcongr
        _ = _ := by ring
    refine (lintegral_mono_ae h6).trans_eq ?_
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const,
      lintegral_add_right _ measurable_const, lintegral_const, lintegral_const, measure_univ,
      mul_one, mul_one, sq_condRoot]
  refine (lintegral_mono h5).trans ?_
  have h6 := lintegral_piKernel hκm hκ (hD.pow_const 2)
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left .of_discrete,
    lintegral_add_left .of_discrete, lintegral_add_left .of_discrete, h6,
    lintegral_indicator MeasurableSet.of_discrete, lintegral_const, lintegral_const, measure_univ,
    mul_one, Measure.restrict_apply_univ]
  have h7 : (n : ℝ≥0∞) ^ 2 * (Measure.pi fun _ : I ↦ m) R ≤ ε / 36 := by
    refine le_trans ?_ hδ₂'
    rw [hc, mul_assoc]
    refine mul_le_mul_right (hRm.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (hδ0.trans (min_le_right _ _))) _)) _
  calc _ ≤ 9 * (ε / 36 + (ε / 36 + ε / 36) + ε / 36) := by gcongr
    _ = 36 * (ε / 36) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

section Pairs

variable [DecidableEq I] {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
  {κ : X → Measure Y} [∀ x, IsProbabilityMeasure (κ x)]

variable (m κ) in
/-- The joint law of the labels, a new label, the elements, and a new element. -/
def pairLaw (I : Type*) [Fintype I] : Measure (((I → X) × X) × ((I → Y) × Y)) :=
  jointLaw ((Measure.pi fun _ : I ↦ m).prod m) fun q ↦ (piKernel κ q.1).prod (κ q.2)

omit [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [DecidableEq I] in
theorem lintegral_pairLaw (hκ : Measurable κ) {H : ((I → X) × X) × ((I → Y) × Y) → ℝ≥0∞}
    (hH : Measurable H) : ∫⁻ q, H q ∂pairLaw m κ I =
      ∫⁻ x, ∫⁻ t, ∫⁻ U, ∫⁻ t', H ((x, t), (U, t')) ∂κ t ∂piKernel κ x ∂m
        ∂(Measure.pi fun _ : I ↦ m) := by
  have h1 : Measurable fun q : (I → X) × X ↦ (piKernel κ q.1).prod (κ q.2) :=
    measurable_prod_kernel ((measurable_piKernel hκ).comp measurable_fst) (hκ.comp measurable_snd)
  have h2 : Measurable fun q : (I → X) × X ↦ ∫⁻ p, H (q, p) ∂(piKernel κ q.1).prod (κ q.2) :=
    measurable_lintegral_family (μ := fun q : (I → X) × X ↦ (piKernel κ q.1).prod (κ q.2)) h1 hH
  rw [pairLaw, lintegral_jointLaw h1 hH, lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun x ↦ lintegral_congr fun t ↦ ?_
  exact lintegral_prod _ (hH.comp measurable_prodMk_left).aemeasurable

omit [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [DecidableEq I] in
/-- The old values. -/
theorem lintegral_pairLaw_old (hκ : Measurable κ) {u : (I → X) × (I → Y) → ℝ≥0∞}
    (hu : Measurable u) : ∫⁻ q, u (q.1.1, q.2.1) ∂pairLaw m κ I =
      ∫⁻ x, ∫⁻ U, u (x, U) ∂piKernel κ x ∂(Measure.pi fun _ : I ↦ m) := by
  rw [lintegral_pairLaw hκ (H := fun q ↦ u (q.1.1, q.2.1)) (hu.comp (by fun_prop))]
  simp

omit [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
/-- The new values have the same law. -/
theorem lintegral_pairLaw_new (hκ : Measurable κ) (i : I) {u : (I → X) × (I → Y) → ℝ≥0∞}
    (hu : Measurable u) :
    ∫⁻ q, u (update q.1.1 i q.1.2, update q.2.1 i q.2.2) ∂pairLaw m κ I =
      ∫⁻ x, ∫⁻ U, u (x, U) ∂piKernel κ x ∂(Measure.pi fun _ : I ↦ m) := by
  have hup : Measurable fun p : (I → X) × X ↦ update p.1 i p.2 := measurable_update'
  have hup' : Measurable fun p : (I → Y) × Y ↦ update p.1 i p.2 := measurable_update'
  have h1 : Measurable fun q : (I → X) × X ↦ (piKernel κ q.1).prod (κ q.2) :=
    measurable_prod_kernel ((measurable_piKernel hκ).comp measurable_fst) (hκ.comp measurable_snd)
  rw [pairLaw, lintegral_jointLaw h1 (H := fun q ↦
    u (update q.1.1 i q.1.2, update q.2.1 i q.2.2))
      (hu.comp ((hup.comp measurable_fst).prodMk (hup'.comp measurable_snd)))]
  have h2 : Measurable fun x : I → X ↦ ∫⁻ U, u (x, U) ∂piKernel κ x :=
    measurable_lintegral_family (measurable_piKernel hκ) hu
  have h3 : ∀ q : (I → X) × X, ∫⁻ p, u (update q.1 i q.2, update p.1 i p.2)
      ∂(piKernel κ q.1).prod (κ q.2) =
        ∫⁻ U, u (update q.1 i q.2, U) ∂piKernel κ (update q.1 i q.2) := fun q ↦ by
    have h4 := map_update_pi (m := fun j ↦ κ (q.1 j)) i (κ q.2)
    rw [show update (fun j ↦ κ (q.1 j)) i (κ q.2) = fun j ↦ κ (update q.1 i q.2 j) from
      (comp_update κ q.1 i q.2).symm] at h4
    exact h4.lintegral_comp (f := fun U ↦ u (update q.1 i q.2, U)) (hu.comp measurable_prodMk_left)
  simp only [h3]
  have h5 := map_update_pi (m := fun _ : I ↦ m) i m
  rw [update_eq_self] at h5
  exact h5.lintegral_comp h2

end Pairs

/-- **Two products that are near to each other**, with a bounded weight. -/
theorem lintegral_mul_mul_le {Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    {F₀ F₁ f₀ f₁ w₀ : Z → ℝ≥0∞} (hF₀ : Measurable F₀) (hF₁ : Measurable F₁) (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hw₀ : Measurable w₀) {C N ρ : ℝ≥0∞} (hC : C ≠ ∞) (hwC : ∀ q, w₀ q ≤ C)
    (n1 : ∫⁻ q, (F₀ q - f₀ q) ^ 2 ∂P ≤ ρ ^ 2) (n2 : ∫⁻ q, (F₁ q - f₁ q) ^ 2 ∂P ≤ ρ ^ 2)
    (n3 : ∫⁻ q, F₁ q ^ 2 ∂P ≤ N) (n4 : ∫⁻ q, f₀ q ^ 2 ∂P ≤ N) :
    ∫⁻ q, F₀ q * F₁ q * w₀ q ∂P ≤ ∫⁻ q, f₀ q * f₁ q * w₀ q ∂P +
      C * (2 * N ^ (1 / 2 : ℝ)) * ρ := by
  have h3 : ∀ q, F₀ q * F₁ q * w₀ q ≤ f₀ q * f₁ q * w₀ q +
      C * ((F₀ q - f₀ q) * F₁ q + f₀ q * (F₁ q - f₁ q)) := fun q ↦ by
    have h4 : F₀ q * F₁ q ≤ f₀ q * f₁ q + ((F₀ q - f₀ q) * F₁ q + f₀ q * (F₁ q - f₁ q)) :=
      calc _ ≤ (f₀ q + (F₀ q - f₀ q)) * F₁ q := by gcongr; exact le_add_tsub
        _ = f₀ q * F₁ q + (F₀ q - f₀ q) * F₁ q := add_mul _ _ _
        _ ≤ f₀ q * (f₁ q + (F₁ q - f₁ q)) + (F₀ q - f₀ q) * F₁ q := by gcongr; exact le_add_tsub
        _ = _ := by ring
    refine (mul_le_mul_left h4 _).trans ?_
    rw [add_mul, mul_comm C]
    gcongr
    exact hwC _
  have hroot : ∀ {z : ℝ≥0∞}, z ≤ ρ ^ 2 → z ^ (1 / 2 : ℝ) ≤ ρ := fun hz ↦ by
    refine (ENNReal.rpow_le_rpow hz (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have e1 : ∫⁻ q, (F₀ q - f₀ q) * F₁ q ∂P ≤ ρ * N ^ (1 / 2 : ℝ) := by
    refine (lintegral_mul_le_sqrt (hF₀.sub hf₀).aemeasurable hF₁.aemeasurable).trans ?_
    gcongr
    exact hroot n1
  have e2 : ∫⁻ q, f₀ q * (F₁ q - f₁ q) ∂P ≤ N ^ (1 / 2 : ℝ) * ρ := by
    refine (lintegral_mul_le_sqrt hf₀.aemeasurable (hF₁.sub hf₁).aemeasurable).trans ?_
    gcongr
    exact hroot n2
  refine (lintegral_mono h3).trans ?_
  have m1 : Measurable fun q ↦ f₀ q * f₁ q * w₀ q := (hf₀.mul hf₁).mul hw₀
  have m2 : Measurable fun q ↦ (F₀ q - f₀ q) * F₁ q := (hF₀.sub hf₀).mul hF₁
  rw [lintegral_add_left m1, lintegral_const_mul' _ _ hC, lintegral_add_left m2]
  refine add_le_add le_rfl ?_
  calc _ ≤ C * (ρ * N ^ (1 / 2 : ℝ) + N ^ (1 / 2 : ℝ) * ρ) := by gcongr
    _ = _ := by ring

omit [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
/-- **The gain of a function with a density and that of the function of given labels.** -/
theorem densityGain_le_of_close [DecidableEq I] {F : (I → Y) → ℝ≥0∞} (hF : Measurable F)
    {w : Y → Y → ℝ≥0∞} (hw : Measurable (uncurry w)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hwC : ∀ x y, w x y ≤ C) (i : I) {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] {κ : X → Measure Y} [∀ x, IsProbabilityMeasure (κ x)]
    (hκm : Measurable κ) (hκ : m.bind κ = μ) {ρ : ℝ≥0∞}
    (hD : ∫⁻ x, ∫⁻ U, (F U - condRoot κ F x) ^ 2 ∂piKernel κ x ∂(Measure.pi fun _ : I ↦ m) ≤
      ρ ^ 2) : densityGain μ w i F ≤ densityGain m (liftDensity κ w) i (condRoot κ F) +
        C * (2 * (∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ)) ^ (1 / 2 : ℝ)) * ρ := by
  have hfm0 : Measurable (condRoot κ F) := measurable_condRoot hκm hF
  have hN0 := lintegral_sq_condRoot hκm hκ hF
  generalize condRoot κ F = f at hfm0 hN0 hD ⊢
  have hfm : Measurable f := hfm0
  generalize hNd : ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) = N at hN0 ⊢
  have hup : Measurable fun p : (I → X) × X ↦ update p.1 i p.2 := measurable_update'
  have hup' : Measurable fun p : (I → Y) × Y ↦ update p.1 i p.2 := measurable_update'
  have h0 : Measurable fun q : ((I → X) × X) × ((I → Y) × Y) ↦ (q.2.1 i, q.2.2) :=
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have m1 : Measurable fun q : ((I → X) × X) × ((I → Y) × Y) ↦ F q.2.1 :=
    hF.comp (measurable_fst.comp measurable_snd)
  have m2 : Measurable fun q : ((I → X) × X) × ((I → Y) × Y) ↦ F (update q.2.1 i q.2.2) :=
    hF.comp (hup'.comp measurable_snd)
  have m3 : Measurable fun q : ((I → X) × X) × ((I → Y) × Y) ↦ f q.1.1 :=
    hfm.comp (measurable_fst.comp measurable_fst)
  have m4 : Measurable fun q : ((I → X) × X) × ((I → Y) × Y) ↦
      f (update q.1.1 i q.1.2) := hfm.comp (hup.comp measurable_fst)
  have m5 : Measurable fun q : ((I → X) × X) × ((I → Y) × Y) ↦ w (q.2.1 i) q.2.2 := hw.comp h0
  have hd : Measurable fun p : (I → X) × (I → Y) ↦ (F p.2 - f p.1) ^ 2 :=
    ((hF.comp measurable_snd).sub (hfm.comp measurable_fst)).pow_const 2
  have hF2 : Measurable fun p : (I → X) × (I → Y) ↦ F p.2 ^ 2 :=
    (hF.comp measurable_snd).pow_const 2
  have hf2 : Measurable fun p : (I → X) × (I → Y) ↦ f p.1 ^ 2 :=
    (hfm.comp measurable_fst).pow_const 2
  have n1 : ∫⁻ q, (F q.2.1 - f q.1.1) ^ 2 ∂pairLaw m κ I ≤ ρ ^ 2 :=
    (lintegral_pairLaw_old hκm hd).trans_le hD
  have n2 : ∫⁻ q, (F (update q.2.1 i q.2.2) - f (update q.1.1 i q.1.2)) ^ 2 ∂pairLaw m κ I ≤
      ρ ^ 2 := (lintegral_pairLaw_new hκm i hd).trans_le hD
  have n3 : ∫⁻ q, F (update q.2.1 i q.2.2) ^ 2 ∂pairLaw m κ I ≤ N :=
    ((lintegral_pairLaw_new hκm i hF2).trans
      ((lintegral_piKernel hκm hκ (hF.pow_const 2)).trans hNd)).le
  have n4 : ∫⁻ q, f q.1.1 ^ 2 ∂pairLaw m κ I ≤ N := by
    refine ((lintegral_pairLaw_old hκm hf2).trans ?_).le
    simpa using hN0
  have key := lintegral_mul_mul_le m1 m2 m3 m4 m5 hC (fun _ ↦ hwC _ _) n1 n2 n3 n4
  rw [lintegral_pairLaw hκm (H := fun q ↦ F q.2.1 * F (update q.2.1 i q.2.2) * w (q.2.1 i) q.2.2)
      ((m1.mul m2).mul m5), lintegral_pairLaw hκm (H := fun q ↦ f q.1.1 *
        f (update q.1.1 i q.1.2) * w (q.2.1 i) q.2.2) ((m3.mul m4).mul m5)] at key
  have h3 : Measurable fun p : (I → Y) × Y ↦ (p.1 i, p.2) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have h4 : Measurable fun p : (I → Y) × Y ↦ w (p.1 i) p.2 := hw.comp h3
  have h1 : Measurable fun p : (I → Y) × Y ↦ F p.1 * F (update p.1 i p.2) * w (p.1 i) p.2 :=
    ((hF.comp measurable_fst).mul (hF.comp hup')).mul h4
  rw [densityGain_lift_eq hw]
  exact (lintegral_pi_lintegral hκm hκ h1).trans_le key

/-- **The gain of a function with a density is at most that of the function of the labels**, up to
`ε`. -/
theorem exists_densityGain_le [DecidableEq I] {F : (I → Y) → ℝ≥0∞} (hF : Measurable F)
    (hN : ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) {w : Y → Y → ℝ≥0∞}
    (hw : Measurable (uncurry w)) {C : ℝ≥0∞} (hC : C ≠ ∞) (hwC : ∀ x y, w x y ≤ C)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (X : Type) [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X] (m : Measure X)
      [IsProbabilityMeasure m] (κ : X → Measure Y) [∀ x, IsProbabilityMeasure (κ x)]
      (_ : m.bind κ = μ) (s : X → Set Y) (_ : ∀ x, ∀ᵐ y ∂κ x, y ∈ s x)
      (_ : m {x | ¬ ∃ y, s x ⊆ Metric.ball y δ} ≤ ENNReal.ofReal δ), ∀ i,
      densityGain μ w i F ≤ densityGain m (liftDensity κ w) i (condRoot κ F) + ε := by
  have hN2 : (∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ)) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hN
  obtain ⟨r, hr, -, hr1⟩ := exists_ofReal_small
    (C * (2 * (∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ)) ^ (1 / 2 : ℝ))) (by finiteness) hε
  obtain ⟨δ₀, hδ₀, H⟩ := exists_condRoot_close hF hN
    (pow_ne_zero 2 (ENNReal.ofReal_pos.2 hr).ne')
  refine ⟨δ₀, hδ₀, fun δ hδ hδ0 X _ _ _ m _ κ _ hκ s hs hsmall i ↦ ?_⟩
  refine (densityGain_le_of_close hF hw hC hwC i .of_discrete hκ
    (H δ hδ hδ0 X m κ hκ s hs hsmall)).trans ?_
  gcongr

end LGT

end
