/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.IntermediateValue

/-!
# Width of an energy distribution at a prescribed loss

Measure the smallest total length needed to retain all but a given mass.
The set may be disconnected, and a null set can carry positive spectral
mass. Taking a bounded part of the law with a prescribed density bound
gives a dual estimate. The converse uses a Hahn decomposition and a cut
of Lebesgue measure between two neighbouring thresholds.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace ManyBody.UnitaryFlow

variable {μ ν ρ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {η r : ℝ}

/-- The infimum of the lengths of measurable sets leaving less than `η`
mass outside. We use this quantity for positive `η`. -/
def energyWidth (μ : Measure ℝ) (η : ℝ) : ℝ :=
  sInf {w | ∃ A : Set ℝ, MeasurableSet A ∧ volume A ≠ ∞ ∧ μ.real Aᶜ < η ∧
    volume.real A = w}

theorem energyWidth_nonneg (μ : Measure ℝ) (η : ℝ) : 0 ≤ energyWidth μ η := by
  apply Real.sInf_nonneg
  rintro _ ⟨A, -, -, -, rfl⟩
  exact measureReal_nonneg

omit [IsFiniteMeasure μ] in
theorem energyWidth_le {A : Set ℝ} (hA : MeasurableSet A) (hf : volume A ≠ ∞)
    (h : μ.real Aᶜ < η) : energyWidth μ η ≤ volume.real A := by
  refine csInf_le ⟨0, ?_⟩ ⟨A, hA, hf, h, rfl⟩
  rintro _ ⟨B, -, -, -, rfl⟩
  exact measureReal_nonneg

theorem exists_interval_of_loss (μ : Measure ℝ) [IsFiniteMeasure μ] (hη : 0 < η) :
    ∃ a w : ℝ, 0 < w ∧ μ.real (Ioc a (a + w))ᶜ < η := by
  obtain ⟨K, -, hk, h⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (show ENNReal.ofReal η ≠ 0 by positivity)
  obtain ⟨l, hl⟩ := hk.bddBelow
  obtain ⟨b, hb⟩ := hk.bddAbove
  let a := l - 1
  let w := max b l - a
  refine ⟨a, w, by unfold w a; linarith [le_max_right b l], ?_⟩
  apply lt_of_le_of_lt (measureReal_mono (s₂ := univ \ K) ?_) (ENNReal.toReal_lt_of_lt_ofReal h)
  intro x hx
  refine ⟨mem_univ _, fun h' ↦ hx ⟨by unfold a; linarith [show l ≤ x from hl h'], ?_⟩⟩
  unfold w
  linarith [show x ≤ b from hb h', le_max_left b l]

theorem exists_set_of_energyWidth_lt (hη : 0 < η) (h : energyWidth μ η < r) :
    ∃ A : Set ℝ, MeasurableSet A ∧ volume A ≠ ∞ ∧ μ.real Aᶜ < η ∧ volume.real A < r := by
  obtain ⟨a, w, -, hw⟩ := exists_interval_of_loss μ hη
  unfold energyWidth at h
  have hn : {w | ∃ A : Set ℝ, MeasurableSet A ∧ volume A ≠ ∞ ∧ μ.real Aᶜ < η ∧
      volume.real A = w}.Nonempty := ⟨_, _, measurableSet_Ioc,
        by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top, hw, rfl⟩
  obtain ⟨_, ⟨A, hA, hf, he, rfl⟩, h'⟩ := exists_lt_of_csInf_lt hn h
  exact ⟨A, hA, hf, he, h'⟩

/-- A bounded part of the law gives a lower bound on the width. -/
theorem submeasure_le_energyWidth (hη : 0 < η) {c : ℝ} (hc : 0 < c) (hν : ν ≤ μ)
    (h : ν ≤ ENNReal.ofReal c • volume) :
    ν.real univ ≤ η + c * energyWidth μ η := by
  by_contra! hh
  obtain ⟨A, hA, hf, he, hw⟩ := exists_set_of_energyWidth_lt hη
    (show energyWidth μ η < (ν.real univ - η) / c by
      rw [lt_div_iff₀ hc]
      linarith)
  have he' : ν.real Aᶜ < η :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (hν Aᶜ)).trans_lt he
  have ha : ν.real A ≤ c * volume.real A := by
    have hu := h A
    rw [smul_apply, smul_eq_mul] at hu
    simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hu
  rw [measureReal_compl hA] at he'
  linarith [(lt_div_iff₀ hc).mp hw]

private theorem cut_interval_volume {a b : ℝ} (hab : a ≤ b) {D : Set ℝ}
    (hd : MeasurableSet D) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ (volume.restrict (Ioc a b)).real D) :
    ∃ B ⊆ D, MeasurableSet B ∧ (volume.restrict (Ioc a b)).real B = t := by
  let ρ := volume.restrict (Ioc a b)
  let F (x : ℝ) := ρ.real (D ∩ Iic x)
  have hxy (x y : ℝ) (h : x ≤ y) : dist (F x) (F y) ≤ dist x y := by
    have hf : F x ≤ F y := measureReal_mono (inter_subset_inter_right D (Iic_subset_Iic.mpr h))
    have hg : F y ≤ F x + ρ.real (Ioc x y) := by
      refine le_trans (measureReal_mono ?_) (measureReal_union_le (D ∩ Iic x) (Ioc x y))
      rintro z ⟨hz, hz'⟩
      rcases le_or_gt z x with hz'' | hz''
      · exact Or.inl ⟨hz, hz''⟩
      · exact Or.inr ⟨hz'', hz'⟩
    have hu : ρ.real (Ioc x y) ≤ volume.real (Ioc x y) :=
      ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (Measure.restrict_apply_le _ _)
    rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr h)] at hu
    rw [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hf), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  have hF : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    rcases le_total x y with h | h
    · exact hxy x y h
    · simpa only [dist_comm (F y), dist_comm y] using hxy y x h
  have ha : F a = 0 := by
    rw [show F a = volume.real ((D ∩ Iic a) ∩ Ioc a b) from
      measureReal_restrict_apply (hd.inter measurableSet_Iic)]
    have he : (D ∩ Iic a) ∩ Ioc a b = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_lt.mpr h.1.2 h.2.1
    simp [he]
  have hb : F b = ρ.real D := by
    unfold F ρ
    rw [measureReal_restrict_apply (hd.inter measurableSet_Iic), measureReal_restrict_apply hd,
      inter_assoc, inter_eq_self_of_subset_right (show Ioc a b ⊆ Iic b from fun _ h ↦ h.2)]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab hF.continuous.continuousOn
    (show t ∈ Icc (F a) (F b) by rw [ha, hb]; exact ⟨ht, ht'⟩)
  exact ⟨_, inter_subset_left, hd.inter measurableSet_Iic, hx⟩

private theorem exists_energy_threshold {c : ℝ} (hc : 0 < c)
    (hcap : ∀ ξ : Measure ℝ, IsFiniteMeasure ξ → ξ ≤ μ → ξ ≤ ENNReal.ofReal c • ρ →
      ξ.real univ ≤ η + c * r) :
    ∃ A : Set ℝ, MeasurableSet A ∧
      (∀ B : Set ℝ, MeasurableSet B → B ⊆ A → c * ρ.real B ≤ μ.real B) ∧
      (∀ B : Set ℝ, MeasurableSet B → B ⊆ Aᶜ → μ.real B ≤ c * ρ.real B) ∧
      μ.real Aᶜ + c * ρ.real A ≤ η + c * r := by
  let τ := ENNReal.ofReal c • ρ
  have : IsFiniteMeasure τ :=
    ⟨by unfold τ
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have ht (B : Set ℝ) : τ.real B = c * ρ.real B := by
    simp only [τ, Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le]
  obtain ⟨A, hA⟩ := exists_isHahnDecomposition τ μ
  have h₁ : τ.restrict A + μ.restrict Aᶜ ≤ μ :=
    (add_le_add hA.le_on le_rfl).trans_eq (Measure.restrict_add_restrict_compl hA.measurableSet)
  have h₂ : τ.restrict A + μ.restrict Aᶜ ≤ τ :=
    (add_le_add le_rfl hA.ge_on_compl).trans_eq
      (Measure.restrict_add_restrict_compl hA.measurableSet)
  refine ⟨A, hA.measurableSet, fun B hb hs ↦ ?_, fun B hb hs ↦ ?_, ?_⟩
  · rw [← ht]
    have h := hA.le_on B
    rw [Measure.restrict_apply hb, Measure.restrict_apply hb, inter_eq_self_of_subset_left hs] at h
    exact ENNReal.toReal_mono (measure_ne_top μ _) h
  · rw [← ht]
    have h := hA.ge_on_compl B
    rw [Measure.restrict_apply hb, Measure.restrict_apply hb, inter_eq_self_of_subset_left hs] at h
    exact ENNReal.toReal_mono (measure_ne_top τ _) h
  · have h := hcap _ inferInstance h₁ h₂
    rw [Measure.real_def, add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    rw [add_comm, ← ht]
    exact h

omit [IsFiniteMeasure μ] in
private theorem loss_ge_of_restrict_lt_energyWidth {A I : Set ℝ}
    (hi : MeasurableSet I) (hf : volume I ≠ ∞) (ha : MeasurableSet A)
    (h : (volume.restrict I).real A < energyWidth μ η) :
    η ≤ μ.real Aᶜ + μ.real Iᶜ := by
  by_contra! h'
  rw [measureReal_restrict_apply ha] at h
  have he : μ.real (A ∩ I)ᶜ < η := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans_lt h'
  exact h.not_ge (energyWidth_le (ha.inter hi) (ne_top_of_le_ne_top hf
    (measure_mono inter_subset_right)) he)

private theorem loss_of_crossing {a b c d t : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hA : (volume.restrict (Ioc a b)).real A ≤ t)
    (hB : t < (volume.restrict (Ioc a b)).real B)
    (h : ∀ D : Set ℝ, MeasurableSet D → D ⊆ B →
      c * (volume.restrict (Ioc a b)).real D ≤ μ.real D)
    (h' : μ.real Aᶜ + (c + d) * (volume.restrict (Ioc a b)).real A ≤ η + (c + d) * r) :
    ∃ C : Set ℝ, MeasurableSet C ∧ (volume.restrict (Ioc a b)).real C = t ∧
      μ.real Cᶜ + c * t ≤ η + (c + d) * r := by
  let ρ := volume.restrict (Ioc a b)
  have he : t - ρ.real A ≤ ρ.real (B \ A) := by
    linarith [measureReal_inter_add_sdiff (μ := ρ) (s := B) ha,
      measureReal_mono (μ := ρ) (show B ∩ A ⊆ A from inter_subset_right)]
  obtain ⟨D, hs, hm, ht⟩ :=
    cut_interval_volume hab (hb.diff ha) (sub_nonneg.mpr hA) he
  have hD : Disjoint A D := Set.disjoint_left.mpr fun _ hx hy ↦ (hs hy).2 hx
  have h₁ := measureReal_union (μ := ρ) hD hm
  have h₂ := measureReal_union (μ := μ) hD hm
  refine ⟨A ∪ D, ha.union hm, by rw [h₁, ht]; ring, ?_⟩
  have hu := h D hm (hs.trans sdiff_subset)
  rw [ht] at hu
  rw [measureReal_compl (ha.union hm), h₂]
  rw [measureReal_compl ha] at h'
  linarith [mul_nonneg hd (measureReal_nonneg (μ := ρ) (s := A))]

/-- **Dual characterization of the width.** For every positive trial length
strictly below the width there is a bounded submeasure on a bounded interval
whose mass exceeds the permitted loss plus its density bound times the trial
length. This includes mixed laws and unbounded supports. -/
theorem exists_submeasure_of_lt_energyWidth (hη : 0 < η) (hr : 0 < r)
    (h : r < energyWidth μ η) :
    ∃ (ν : Measure ℝ) (a w c : ℝ), IsFiniteMeasure ν ∧ 0 < w ∧ 0 < c ∧
      ν ≤ μ ∧ ν ≤ ENNReal.ofReal c • volume.restrict (Ioc a (a + w)) ∧
      η + c * r < ν.real univ := by
  obtain ⟨t, hrt, ht⟩ := exists_between h
  have ht₀ := hr.trans hrt
  -- The first threshold captures most of the mass uniformly in the cutoff interval.
  obtain ⟨u, v, hv, hu⟩ := exists_interval_of_loss μ
    (show 0 < η / 4 by positivity)
  let c₀ := η / 4 / v
  have hc : 0 < c₀ := by unfold c₀; positivity
  have hc₀ : c₀ * v = η / 4 := div_mul_cancel₀ _ hv.ne'
  let ε := c₀ * (t - r) / 4
  have he : 0 < ε := div_pos (mul_pos hc (sub_pos.mpr hrt)) (by norm_num)
  let d := ε / r
  have hd : 0 < d := div_pos he hr
  have hdr : d * r = ε := div_mul_cancel₀ _ hr.ne'
  obtain ⟨a, w, hw, hI⟩ := exists_interval_of_loss μ
    (lt_min (show 0 < η / 4 by positivity) he)
  rw [lt_min_iff] at hI
  let I := Ioc a (a + w)
  let ρ := volume.restrict I
  have hi : volume I ≠ ∞ := by unfold I; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hi
  let c (n : ℕ) := c₀ + n * d
  have hcn (n : ℕ) : 0 < c n := by unfold c; positivity
  by_contra! hfail
  choose A ha hlo hup hmass using fun n ↦
    exists_energy_threshold (μ := μ) (ρ := ρ) (r := r) (η := η) (hcn n)
      (fun ξ hf hμ hρ ↦ hfail ξ a w (c n) hf hw (hcn n) hμ hρ)
  -- A crossing of the target length would produce a set cheaper than the width.
  have hall (n : ℕ) : t < ρ.real (A n) := by
    induction n with
    | zero =>
      by_contra! hz
      have hl := loss_ge_of_restrict_lt_energyWidth measurableSet_Ioc hi (ha 0) (hz.trans_lt ht)
      let J := Ioc u (u + v)
      have hm := hup 0 (J \ A 0) (measurableSet_Ioc.diff (ha 0)) (fun _ hx ↦ hx.2)
      have hn : ρ.real (J \ A 0) ≤ v := by
        have h₁ : ρ.real J ≤ volume.real J :=
          ENNReal.toReal_mono (by unfold J; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
            (Measure.restrict_apply_le _ _)
        rw [show volume.real J = v by
          unfold J; rw [Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hv.le]] at h₁
        exact (measureReal_mono sdiff_subset).trans h₁
      have hb : μ.real (A 0)ᶜ ≤ μ.real (J \ A 0) + μ.real Jᶜ := by
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro x hx
        by_cases hx' : x ∈ J
        · exact Or.inl ⟨hx', hx⟩
        · exact Or.inr hx'
      simp only [c, Nat.cast_zero, zero_mul, add_zero] at hm
      linarith [mul_le_mul_of_nonneg_left hn hc.le, hI.1]
    | succ n ih =>
      by_contra! hz
      have hh := hmass (n + 1)
      rw [show c (n + 1) = c n + d by simp [c, add_mul, add_assoc]] at hh
      obtain ⟨C, hC, hCt, hCm⟩ := loss_of_crossing (a := a) (b := a + w)
        (by linarith) hd.le (ha _) (ha _) hz ih (hlo n) hh
      have hl := loss_ge_of_restrict_lt_energyWidth measurableSet_Ioc hi hC (hCt.trans_lt ht)
      have hcg : c₀ * (t - r) ≤ c n * (t - r) :=
        mul_le_mul_of_nonneg_right (by unfold c; exact le_add_of_nonneg_right (by positivity))
          (sub_nonneg.mpr hrt.le)
      linarith [hI.2, show 4 * ε = c₀ * (t - r) by unfold ε; ring]
  -- At large thresholds the total mass precludes this.
  obtain ⟨n, hn⟩ := exists_nat_gt (μ.real univ / (d * t))
  have hu' := (hlo n _ (ha n) Subset.rfl).trans (measureReal_mono (subset_univ _))
  have hg := mul_lt_mul_of_pos_left (hall n) (hcn n)
  unfold c at hu' hg
  linarith [(div_lt_iff₀ (mul_pos hd ht₀)).mp hn, mul_pos hc ht₀]

end ManyBody.UnitaryFlow
