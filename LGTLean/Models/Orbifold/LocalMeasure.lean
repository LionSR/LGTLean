/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianLower

/-!
# Localization in small balls around the group elements

Every integral over the links near `SU(N)^L` is the average over the group of integrals over a small
ball around the identity with a weight (`LGT.Orbifold.integral_weight_act`,
`LGT.Orbifold.integral_ballWeight_act`). The weight is the inverse of the Haar measure of the group
elements that move a point into the ball. It varies at most by a factor that does not depend on the
radius (`LGT.Orbifold.hits_le`, `LGT.Orbifold.le_hits`), since the Haar measure of a small ball
grows at most by the factor `5 ^ D` when the radius is doubled
(`LGT.Orbifold.measure_nearOne_two_mul_le`).
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

/-- Haar probability measure of a compact group is invariant under inversion. -/
theorem isInvInvariant_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (P : Measure G) [IsProbabilityMeasure P] [P.IsHaarMeasure] : P.IsInvInvariant := by
  have hright : P.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace P
  constructor
  have hprob : IsProbabilityMeasure P.inv :=
    ⟨by rw [Measure.inv_apply, Set.inv_univ, measure_univ]⟩
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace P.inv P
  set c := Measure.haarScalarFactor P.inv P
  have h1 := congrArg (fun m : Measure G ↦ m univ) h
  simp only [measure_univ, smul_apply] at h1
  have h2 : c = 1 := by
    have : (c : ENNReal) = 1 := by
      have h3 : (c : ENNReal) * 1 = 1 := h1.symm
      rwa [mul_one] at h3
    exact_mod_cast this
  rw [h, h2, one_smul]

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure]

/-- The product of the Haar measures of the links. -/
abbrev haarLinks (L : Type*) [Fintype L] : Measure (L → specialUnitaryGroup n ℂ) :=
  Measure.pi fun _ ↦ ν

/-! ### Averages of weighted integrals -/

theorem measurePreserving_act (u : L → specialUnitaryGroup n ℂ) :
    MeasurePreserving (act (n := n) u) μ μ :=
  measurePreserving_linearIsometryEquiv μ (linkAction L (isUnitaryHom_subtype (n := n)) u)

theorem act_inv_act (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    act u⁻¹ (act u Y) = Y := by
  rw [← act_mul, inv_mul_cancel]
  exact funext fun l ↦ Matrix.one_mul _

theorem act_act_inv (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    act u (act u⁻¹ Y) = Y := by
  rw [← act_mul, mul_inv_cancel]
  exact funext fun l ↦ Matrix.one_mul _

/-- **The average over the group of a weighted integral**: the weight is replaced by its average. -/
theorem integral_weight_act {w H : (L → Matrix n n ℂ) → ℝ} (hw : Measurable w) {c : ℝ}
    (hc : ∀ Y, |w Y| ≤ c) (hH : Continuous H) (hs : HasCompactSupport H) :
    Integrable (fun u : L → specialUnitaryGroup n ℂ ↦ ∫ Y, w Y * H (act u Y) ∂μ)
        (haarLinks ν L) ∧
      ∫ u, ∫ Y, w Y * H (act u Y) ∂μ ∂(haarLinks ν L) =
        ∫ Y, (∫ u, w (act u Y) ∂(haarLinks ν L)) * H Y ∂μ := by
  have hinv : (haarLinks ν L).IsInvInvariant := isInvInvariant_of_compactSpace _
  have hsub : ∀ u : L → specialUnitaryGroup n ℂ,
      ∫ Y, w Y * H (act u Y) ∂μ = ∫ Y, w (act u⁻¹ Y) * H Y ∂μ := fun u ↦ by
    have h := (measurePreserving_act (μ := μ) u).integral_comp
      (linkAction L (isUnitaryHom_subtype (n := n)) u).toHomeomorph.measurableEmbedding
      (fun Y ↦ w (act u⁻¹ Y) * H Y)
    simp only [act_inv_act] at h
    exact h
  have hm : Measurable fun p : (L → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦
      w (act p.1⁻¹ p.2) :=
    hw.comp (continuous_act.comp ((continuous_fst.inv).prodMk continuous_snd)).measurable
  have hprod : Integrable (fun p : (L → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦
      w (act p.1⁻¹ p.2) * H p.2) ((haarLinks ν L).prod μ) := by
    have h1 : Integrable (fun p : (L → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦ H p.2)
        ((haarLinks ν L).prod μ) := (hH.integrable_of_hasCompactSupport hs).comp_snd _
    exact h1.bdd_mul (c := c) hm.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hc _)
  simp only [hsub]
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  simp only [integral_mul_const]
  congr 1
  exact integral_inv_eq_self (fun u ↦ w (act u Y)) (haarLinks ν L)

/-! ### Balls of the group -/

/-- The identity of `SU(N)^L` as a family of matrices. -/
def oneLinks : L → Matrix n n ℂ := fun _ ↦ 1

theorem act_oneLinks (u : L → specialUnitaryGroup n ℂ) : act u (oneLinks (n := n)) = coeLinks u :=
  funext fun _ ↦ Matrix.mul_one _

/-- The elements of the group at distance at most `ρ` from the identity. -/
def nearOne (ρ : ℝ) : Set (L → specialUnitaryGroup n ℂ) := {u | ‖coeLinks u - oneLinks‖ ≤ ρ}

theorem isClosed_nearOne (ρ : ℝ) : IsClosed (nearOne (n := n) (L := L) ρ) :=
  isClosed_le (continuous_coeLinks.sub continuous_const).norm continuous_const

theorem measure_nearOne_pos {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (haarLinks ν L).real (nearOne (n := n) ρ) := by
  have h1 : nearOne (n := n) (L := L) ρ ∈ 𝓝 1 := by
    have hc : Continuous fun u : L → specialUnitaryGroup n ℂ ↦ ‖coeLinks u - oneLinks‖ :=
      (continuous_coeLinks.sub continuous_const).norm
    have h0 : ‖coeLinks (1 : L → specialUnitaryGroup n ℂ) - oneLinks‖ < ρ := by
      have : coeLinks (1 : L → specialUnitaryGroup n ℂ) = oneLinks := rfl
      rw [this, sub_self, norm_zero]; exact hρ
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h0] with u hu using le_of_lt hu
  exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ h1).ne' (measure_ne_top _ _)

theorem norm_coeLinks_sub (u v : L → specialUnitaryGroup n ℂ) :
    ‖coeLinks (v⁻¹ * u) - oneLinks‖ = ‖coeLinks u - coeLinks v‖ := by
  rw [← norm_act v]
  congr 1
  have h1 : act v (coeLinks (v⁻¹ * u)) = coeLinks u := by
    rw [← act_oneLinks, ← act_mul, mul_inv_cancel_left, act_oneLinks]
  have h2 : act v (coeLinks (v⁻¹ * u) - oneLinks) =
      act v (coeLinks (v⁻¹ * u)) - act v oneLinks :=
    funext fun l ↦ Matrix.mul_sub _ _ _
  rw [h2, h1, act_oneLinks]

/-- **Doubling**: the Haar measure of a ball grows at most by `5 ^ D` when the radius is doubled,
where `D` is the dimension of the space of links. -/
theorem measure_nearOne_two_mul_le {ρ : ℝ} (hρ : 0 < ρ) :
    (haarLinks ν L).real (nearOne (n := n) (2 * ρ)) ≤
      5 ^ Module.finrank ℝ (L → Matrix n n ℂ) * (haarLinks ν L).real (nearOne (n := n) ρ) := by
  classical
  set D := Module.finrank ℝ (L → Matrix n n ℂ)
  let Sep : Finset (L → specialUnitaryGroup n ℂ) → Prop := fun s ↦
    (∀ u ∈ s, u ∈ nearOne (n := n) (2 * ρ)) ∧
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ρ ≤ ‖coeLinks u - coeLinks v‖
  have hcard : ∀ s, Sep s → s.card ≤ 5 ^ D := by
    intro s hs
    let f : (L → specialUnitaryGroup n ℂ) → (L → Matrix n n ℂ) := fun u ↦
      ρ⁻¹ • (coeLinks u - oneLinks)
    have hdiff : ∀ u v, ‖f u - f v‖ = ρ⁻¹ * ‖coeLinks u - coeLinks v‖ := fun u v ↦ by
      simp only [f]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ),
        sub_sub_sub_cancel_right]
    have hsep : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 1 ≤ ‖f u - f v‖ := fun u hu v hv h ↦ by
      rw [hdiff, ← div_eq_inv_mul, le_div_iff₀ hρ, one_mul]
      exact hs.2 u hu v hv h
    have hinj : Set.InjOn f s := fun u hu v hv h ↦ by
      by_contra hne
      have := hsep u hu v hv hne
      rw [h, sub_self, norm_zero] at this
      linarith
    rw [← Finset.card_image_of_injOn hinj]
    refine Besicovitch.card_le_of_separated _ (fun c hc ↦ ?_) fun c hc d hd h ↦ ?_
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      simp only [f]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), ← div_eq_inv_mul,
        div_le_iff₀ hρ]
      exact hs.1 u hu
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hd
      exact hsep u hu v hv fun h' ↦ h (by rw [h'])
  -- a separated set of maximal size
  have hne : {m : ℕ | ∃ s, Sep s ∧ s.card = m}.Nonempty :=
    ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hbdd : BddAbove {m : ℕ | ∃ s, Sep s ∧ s.card = m} :=
    ⟨5 ^ D, fun m ⟨s, hs, hm⟩ ↦ hm ▸ hcard s hs⟩
  obtain ⟨s, hs, hsm⟩ := Nat.sSup_mem hne hbdd
  have hcover : nearOne (n := n) (2 * ρ) ⊆ ⋃ v ∈ s, (fun u ↦ v⁻¹ * u) ⁻¹' nearOne (n := n) ρ := by
    intro u hu
    by_contra hno
    simp only [mem_iUnion, mem_preimage, not_exists] at hno
    have hfar : ∀ v ∈ s, ρ < ‖coeLinks u - coeLinks v‖ := fun v hv ↦ by
      have := hno v hv
      rw [nearOne, mem_ofPred_eq, norm_coeLinks_sub, not_le] at this
      exact this
    have hus : u ∉ s := fun h ↦ by
      have := hfar u h
      rw [sub_self, norm_zero] at this
      linarith
    have hins : Sep (insert u s) := by
      refine ⟨fun v hv ↦ ?_, fun v hv w hw hvw ↦ ?_⟩
      · rcases Finset.mem_insert.1 hv with rfl | hv
        · exact hu
        · exact hs.1 v hv
      · rcases Finset.mem_insert.1 hv with hv' | hv' <;>
          rcases Finset.mem_insert.1 hw with hw' | hw'
        · exact absurd (hv'.trans hw'.symm) hvw
        · rw [hv']; exact (hfar w hw').le
        · rw [hw', norm_sub_rev]; exact (hfar v hv').le
        · exact hs.2 v hv' w hw' hvw
    have h1 := le_csSup hbdd ⟨insert u s, hins, rfl⟩
    rw [Finset.card_insert_of_notMem hus, hsm] at h1
    omega
  calc (haarLinks ν L).real (nearOne (n := n) (2 * ρ))
      ≤ (haarLinks ν L).real (⋃ v ∈ s, (fun u ↦ v⁻¹ * u) ⁻¹' nearOne (n := n) ρ) :=
        measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ v ∈ s, (haarLinks ν L).real ((fun u ↦ v⁻¹ * u) ⁻¹' nearOne (n := n) ρ) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _v ∈ s, (haarLinks ν L).real (nearOne (n := n) ρ) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Measure.real, measure_preimage_mul, Measure.real]
    _ = s.card * (haarLinks ν L).real (nearOne (n := n) ρ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact_mod_cast hcard s hs

/-! ### The weight -/

/-- The Haar measure of the group elements that move `Y` into the ball of radius `r` around the
identity. -/
def hits (r : ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  (haarLinks ν L).real {u | act u Y ∈ Metric.closedBall (oneLinks (n := n)) r}

/-- The links at distance at most `r / 2` from the group. -/
def tube (r : ℝ) : Set (L → Matrix n n ℂ) :=
  {Y | ∃ k : L → specialUnitaryGroup n ℂ, ‖Y - coeLinks k‖ ≤ r / 2}

theorem act_sub (u : L → specialUnitaryGroup n ℂ) (X Y : L → Matrix n n ℂ) :
    act u (X - Y) = act u X - act u Y := funext fun _ ↦ Matrix.mul_sub _ _ _

theorem act_coeLinks (u k : L → specialUnitaryGroup n ℂ) :
    act u (coeLinks k) = coeLinks (u * k) := by
  rw [← act_oneLinks, ← act_mul, act_oneLinks]

theorem act_mem_tube {r : ℝ} (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    act u Y ∈ tube r ↔ Y ∈ tube r := by
  have h : ∀ (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ),
      Y ∈ tube r → act u Y ∈ tube r := fun u Y ⟨k, hk⟩ ↦
    ⟨u * k, by rwa [← act_coeLinks, ← act_sub, norm_act]⟩
  exact ⟨fun hY ↦ by simpa only [act_inv_act] using h u⁻¹ _ hY, h u Y⟩

theorem isClosed_tube (r : ℝ) : IsClosed (tube (n := n) (L := L) r) := by
  have h : tube (n := n) (L := L) r =
      Prod.fst '' {p : (L → Matrix n n ℂ) × (L → specialUnitaryGroup n ℂ) |
        ‖p.1 - coeLinks p.2‖ ≤ r / 2} := by
    ext Y; simp [tube]
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le
    (continuous_fst.sub (continuous_coeLinks.comp continuous_snd)).norm continuous_const)

theorem measurable_hits (r : ℝ) : Measurable (hits (n := n) (L := L) ν r) := by
  have hS : MeasurableSet {p : (L → Matrix n n ℂ) × (L → specialUnitaryGroup n ℂ) |
      act p.2 p.1 ∈ Metric.closedBall (oneLinks (n := n)) r} :=
    (Metric.isClosed_closedBall.preimage
      (continuous_act.comp (continuous_snd.prodMk continuous_fst))).measurableSet
  exact (measurable_measure_prodMk_left (ν := haarLinks ν L) hS).ennreal_toReal

theorem hits_act (r : ℝ) (v : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    hits ν r (act v Y) = hits ν r Y := by
  have hright : (haarLinks ν L).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  have h : {u : L → specialUnitaryGroup n ℂ |
      act u (act v Y) ∈ Metric.closedBall (oneLinks (n := n)) r} =
      (fun u ↦ u * v) ⁻¹' {u | act u Y ∈ Metric.closedBall (oneLinks (n := n)) r} := by
    ext u; simp only [mem_ofPred_eq, mem_preimage, act_mul]
  rw [hits, hits, h, Measure.real, measure_preimage_mul_right, Measure.real]

/-- The weight is bounded from below on the tube. -/
theorem le_hits {r : ℝ} {Y : L → Matrix n n ℂ} (hY : Y ∈ tube r) :
    (haarLinks ν L).real (nearOne (n := n) (r / 2)) ≤ hits ν r Y := by
  obtain ⟨k, hk⟩ := hY
  have hY' : Y = act k (act k⁻¹ Y) := (act_act_inv k Y).symm
  rw [hY', hits_act]
  refine measureReal_mono fun u hu ↦ ?_
  rw [mem_ofPred_eq, mem_closedBall_iff_norm]
  have h1 : act u (act k⁻¹ Y) - oneLinks =
      act u (act k⁻¹ (Y - coeLinks k)) + (coeLinks u - oneLinks) := by
    rw [act_sub, act_sub, act_coeLinks, inv_mul_cancel, act_coeLinks, mul_one]; abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_act, norm_act]
  have : ‖coeLinks u - oneLinks‖ ≤ r / 2 := hu
  linarith

/-- The weight is bounded from above. -/
theorem hits_le {r : ℝ} (hr : 0 < r) (Y : L → Matrix n n ℂ) :
    hits ν r Y ≤ 5 ^ Module.finrank ℝ (L → Matrix n n ℂ) *
      (5 ^ Module.finrank ℝ (L → Matrix n n ℂ) *
        (haarLinks ν L).real (nearOne (n := n) (r / 2))) := by
  have h3 := measure_nearOne_two_mul_le (n := n) (L := L) ν (half_pos hr)
  rw [mul_div_cancel₀ r two_ne_zero] at h3
  have h2 := (measure_nearOne_two_mul_le (n := n) (L := L) ν hr).trans
    (mul_le_mul_of_nonneg_left h3 (by positivity))
  rcases isEmpty_or_nonempty {u : L → specialUnitaryGroup n ℂ //
      act u Y ∈ Metric.closedBall (oneLinks (n := n)) r} with he | ⟨v, hv⟩
  · have : {u : L → specialUnitaryGroup n ℂ |
        act u Y ∈ Metric.closedBall (oneLinks (n := n)) r} = ∅ :=
      eq_empty_of_forall_notMem fun u hu ↦ he.false ⟨u, hu⟩
    rw [hits, this, measureReal_empty]; positivity
  · rw [← hits_act ν r v Y]
    refine le_trans (measureReal_mono fun u hu ↦ ?_) h2
    rw [mem_ofPred_eq, mem_closedBall_iff_norm] at hu
    rw [mem_closedBall_iff_norm] at hv
    change ‖coeLinks u - oneLinks‖ ≤ 2 * r
    have h1 : coeLinks u - oneLinks =
        (act u (act v Y) - oneLinks) - act u (act v Y - oneLinks) := by
      rw [act_sub, act_oneLinks]; abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_act]
    linarith

/-- The weight on the ball of radius `r` around the identity whose average over the group is the
indicator function of the tube. -/
def ballWeight (r : ℝ) : (L → Matrix n n ℂ) → ℝ :=
  (Metric.closedBall (oneLinks (n := n)) r ∩ tube r).indicator fun Y ↦ (hits ν r Y)⁻¹

theorem measurable_ballWeight (r : ℝ) : Measurable (ballWeight (n := n) (L := L) ν r) :=
  (measurable_hits ν r).inv.indicator
    (measurableSet_closedBall.inter (isClosed_tube r).measurableSet)

theorem ballWeight_nonneg (r : ℝ) (Y : L → Matrix n n ℂ) : 0 ≤ ballWeight ν r Y :=
  indicator_nonneg (fun _ _ ↦ inv_nonneg.2 measureReal_nonneg) _

theorem ballWeight_le {r : ℝ} (hr : 0 < r) (Y : L → Matrix n n ℂ) :
    ballWeight ν r Y ≤ (Metric.closedBall (oneLinks (n := n)) r).indicator
      (fun _ ↦ ((haarLinks ν L).real (nearOne (n := n) (r / 2)))⁻¹) Y := by
  have hp := measure_nearOne_pos (L := L) ν (half_pos hr)
  by_cases h : Y ∈ Metric.closedBall (oneLinks (n := n)) r ∩ tube r
  · rw [ballWeight, indicator_of_mem h, indicator_of_mem h.1]
    exact inv_anti₀ hp (le_hits ν h.2)
  · rw [ballWeight, indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ ↦ inv_nonneg.2 hp.le) _

theorem abs_ballWeight_le {r : ℝ} (hr : 0 < r) (Y : L → Matrix n n ℂ) :
    |ballWeight ν r Y| ≤ ((haarLinks ν L).real (nearOne (n := n) (r / 2)))⁻¹ := by
  rw [abs_of_nonneg (ballWeight_nonneg ν r Y)]
  refine (ballWeight_le ν hr Y).trans (indicator_le_self' (fun _ _ ↦ ?_) _)
  exact inv_nonneg.2 measureReal_nonneg

theorem integral_ballWeight {r : ℝ} (hr : 0 < r) (Y : L → Matrix n n ℂ) :
    ∫ u, ballWeight ν r (act u Y) ∂(haarLinks ν L) = (tube r).indicator (fun _ ↦ 1) Y := by
  by_cases hY : Y ∈ tube r
  · rw [indicator_of_mem hY]
    have h1 : ∀ u : L → specialUnitaryGroup n ℂ, ballWeight ν r (act u Y) =
        {u | act u Y ∈ Metric.closedBall (oneLinks (n := n)) r}.indicator
          (fun _ ↦ (hits ν r Y)⁻¹) u := fun u ↦ by
      by_cases hu : act u Y ∈ Metric.closedBall (oneLinks (n := n)) r
      · have hmem : act u Y ∈ Metric.closedBall (oneLinks (n := n)) r ∩ tube r :=
          ⟨hu, (act_mem_tube u Y).2 hY⟩
        rw [ballWeight, indicator_of_mem hmem, hits_act, indicator_of_mem (by exact hu)]
      · have hmem : act u Y ∉ Metric.closedBall (oneLinks (n := n)) r ∩ tube r := fun h ↦ hu h.1
        rw [ballWeight, indicator_of_notMem hmem, indicator_of_notMem (by exact hu)]
    simp only [h1]
    have hm : MeasurableSet {u : L → specialUnitaryGroup n ℂ |
        act u Y ∈ Metric.closedBall (oneLinks (n := n)) r} :=
      (Metric.isClosed_closedBall.preimage (continuous_act_left Y)).measurableSet
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀
      ((measure_nearOne_pos (L := L) ν (half_pos hr)).trans_le (le_hits ν hY)).ne'
  · rw [indicator_of_notMem hY]
    have h1 : ∀ u : L → specialUnitaryGroup n ℂ, ballWeight ν r (act u Y) = 0 := fun u ↦ by
      have hmem : act u Y ∉ Metric.closedBall (oneLinks (n := n)) r ∩ tube r := fun h ↦
        hY ((act_mem_tube u Y).1 h.2)
      rw [ballWeight, indicator_of_notMem hmem]
    simp [h1]

/-- **Localization**: the integral over the tube is the average over the group of weighted integrals
over the ball. -/
theorem integral_ballWeight_act {r : ℝ} (hr : 0 < r) {H : (L → Matrix n n ℂ) → ℝ}
    (hH : Continuous H) (hs : HasCompactSupport H) :
    Integrable (fun u : L → specialUnitaryGroup n ℂ ↦ ∫ Y, ballWeight ν r Y * H (act u Y) ∂μ)
        (haarLinks ν L) ∧
      ∫ u, ∫ Y, ballWeight ν r Y * H (act u Y) ∂μ ∂(haarLinks ν L) = ∫ Y in tube r, H Y ∂μ := by
  have h := integral_weight_act (μ := μ) ν (measurable_ballWeight ν r) (abs_ballWeight_le ν hr)
    hH hs
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← integral_indicator (isClosed_tube r).measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  simp only [integral_ballWeight ν hr]
  by_cases hY : Y ∈ tube r
  · rw [indicator_of_mem hY, indicator_of_mem hY, one_mul]
  · rw [indicator_of_notMem hY, indicator_of_notMem hY, zero_mul]

/-- The average over the group of integrals over the ball is bounded by the integral. -/
theorem integral_ball_act_le {r : ℝ} (hr : 0 < r) {H : (L → Matrix n n ℂ) → ℝ}
    (hH : Continuous H) (hs : HasCompactSupport H) (hH0 : ∀ Y, 0 ≤ H Y) :
    Integrable (fun u : L → specialUnitaryGroup n ℂ ↦
        ∫ Y in Metric.closedBall (oneLinks (n := n)) r, H (act u Y) ∂μ) (haarLinks ν L) ∧
      ∫ u, ∫ Y in Metric.closedBall (oneLinks (n := n)) r, H (act u Y) ∂μ ∂(haarLinks ν L) ≤
        5 ^ Module.finrank ℝ (L → Matrix n n ℂ) * (5 ^ Module.finrank ℝ (L → Matrix n n ℂ) *
          (haarLinks ν L).real (nearOne (n := n) (r / 2))) * ∫ Y, H Y ∂μ := by
  set B := Metric.closedBall (oneLinks (n := n) (L := L)) r
  let w : (L → Matrix n n ℂ) → ℝ := B.indicator fun _ ↦ 1
  have hwm : Measurable w := measurable_const.indicator measurableSet_closedBall
  have hw1 : ∀ Y, |w Y| ≤ 1 := fun Y ↦ by
    simp only [w]
    by_cases h : Y ∈ B
    · rw [indicator_of_mem h, abs_one]
    · rw [indicator_of_notMem h, abs_zero]; exact zero_le_one
  have h := integral_weight_act (μ := μ) ν hwm hw1 hH hs
  have e1 : ∀ u : L → specialUnitaryGroup n ℂ,
      ∫ Y in B, H (act u Y) ∂μ = ∫ Y, w Y * H (act u Y) ∂μ := fun u ↦ by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
    simp only [w]
    by_cases h : Y ∈ B
    · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  have e2 : ∀ Y, ∫ u, w (act u Y) ∂(haarLinks ν L) = hits ν r Y := fun Y ↦ by
    have hm : MeasurableSet {u : L → specialUnitaryGroup n ℂ | act u Y ∈ B} :=
      (Metric.isClosed_closedBall.preimage (continuous_act_left Y)).measurableSet
    have : ∀ u : L → specialUnitaryGroup n ℂ,
        w (act u Y) = {u | act u Y ∈ B}.indicator (fun _ ↦ 1) u := fun u ↦ rfl
    simp only [this]
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]; rfl
  simp only [e1]
  refine ⟨h.1, h.2.le.trans ?_⟩
  simp only [e2]
  rw [← integral_const_mul]
  have hHi : Integrable H μ := hH.integrable_of_hasCompactSupport hs
  refine integral_mono_of_nonneg (Eventually.of_forall fun Y ↦
    mul_nonneg measureReal_nonneg (hH0 Y)) (hHi.const_mul _) (Eventually.of_forall fun Y ↦ ?_)
  exact mul_le_mul_of_nonneg_right (hits_le ν hr Y) (hH0 Y)

end LGT.Orbifold
