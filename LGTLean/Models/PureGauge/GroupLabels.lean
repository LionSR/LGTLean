/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.SquareMatter
import LGTLean.Models.PureGauge.CompactTwoField
import LGTLean.Net.CellLabels

/-!
# Finitely many labels for the elements of a compact group

Let `G` be a compact group with the normalized Haar measure `μ`. A system of labels
(`LGT.CompactGroup.Labels`) is a finite set `X` with a set `s x ⊆ G` and a density `ρ x` on `s x`
for every label `x`, such that the mean of the densities is one and every label has an inverse,
whose set is that of the inverses. Let `B` be a set that is invariant under conjugation and
inversion. A plaquette with labels is flat if all elements of the sets have a holonomy in `B`, and a
link is aligned with the labels at its ends if the same holds for `g k h⁻¹`. These are values of
links and matter variables in the sense of `LGT.SquareValues`
(`LGT.CompactGroup.Labels.squareValues`).

* `LGT.CompactGroup.Labels.isBounded`: **a condition allows at most the part `μ(B)` of the labels**
  of each variable, as in a group of the order `1 / μ(B)`.
* `LGT.CompactGroup.exists_labels`: there are labels such that the sets of all but a small part of
  the labels are small, and one of them is near to `1`.
-/

open MeasureTheory Finset
open scoped ENNReal Pointwise

noncomputable section

namespace LGT.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **Finitely many labels** for the elements of a group, with equal weights. -/
structure Labels (μ : Measure G) where
  /-- The labels. -/
  X : Type
  [fintype : Fintype X]
  [decidableEq : DecidableEq X]
  /-- The elements with a label. -/
  s : X → Set G
  /-- The density of the elements with a label. -/
  ρ : X → G → ℝ≥0∞
  /-- The label of the inverses. -/
  rev : X → X
  /-- A label near to one. -/
  one : X
  measurable : ∀ x, Measurable (ρ x)
  lintegral : ∀ x, ∫⁻ g, ρ x g ∂μ = 1
  sum : ∀ g, ∑ x, ρ x g = Fintype.card X
  mem : ∀ x g, ρ x g ≠ 0 → g ∈ s x
  rev_rev : ∀ x, rev (rev x) = x
  mem_rev : ∀ x g, g ∈ s (rev x) ↔ g⁻¹ ∈ s x
  density_rev : ∀ x g, ρ (rev x) g = ρ x g⁻¹

attribute [instance] Labels.fintype Labels.decidableEq

namespace Labels

variable {μ : Measure G} (Y : Labels μ) (B : Set G)

/-- The values for the links and the vertices, `B` a set that is invariant under conjugation and
inversion. -/
@[reducible]
def squareValues (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) (hinv : ∀ g ∈ B, g⁻¹ ∈ B)
    (hflat : ∀ g₁ ∈ Y.s Y.one, ∀ g₂ ∈ Y.s Y.one, ∀ g₃ ∈ Y.s Y.one, ∀ g₄ ∈ Y.s Y.one,
      g₁ * g₂ * g₃⁻¹ * g₄⁻¹ ∈ B)
    (haligned : ∀ g ∈ Y.s Y.one, ∀ h ∈ Y.s Y.one, ∀ k ∈ Y.s Y.one, g * k * h⁻¹ ∈ B) :
    SquareValues Y.X where
  flat a b c d := ∀ g₁ ∈ Y.s a, ∀ g₂ ∈ Y.s b, ∀ g₃ ∈ Y.s c, ∀ g₄ ∈ Y.s d,
    g₁ * g₂ * g₃⁻¹ * g₄⁻¹ ∈ B
  aligned a x y := ∀ g ∈ Y.s a, ∀ h ∈ Y.s x, ∀ k ∈ Y.s y, g * k * h⁻¹ ∈ B
  rev := Y.rev
  one := Y.one
  rev_rev := Y.rev_rev
  flat_first a b c d := by
    constructor
    · intro H g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄
      have h := hconj g₁ _ (hinv _ (H g₁⁻¹ ((Y.mem_rev _ _).2 (by rwa [inv_inv])) g₄ h₄ g₃⁻¹
        ((Y.mem_rev _ _).2 (by rwa [inv_inv])) g₂ h₂))
      convert h using 1
      group
    · intro H g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄
      have h := hconj g₁ _ (hinv _ (H g₁⁻¹ ((Y.mem_rev _ _).1 h₁) g₄ h₄ g₃⁻¹
        ((Y.mem_rev _ _).1 h₃) g₂ h₂))
      convert h using 1
      group
  flat_second a b c d := by
    constructor
    · intro H g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄
      have h := hconj g₄ _ (hinv _ (H g₃ h₃ g₂⁻¹ ((Y.mem_rev _ _).2 (by rwa [inv_inv])) g₁ h₁ g₄⁻¹
        ((Y.mem_rev _ _).2 (by rwa [inv_inv]))))
      convert h using 1
      group
    · intro H g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄
      have h := hconj g₄⁻¹⁻¹ _ (hinv _ (H g₃ h₃ g₂⁻¹ ((Y.mem_rev _ _).1 h₂) g₁ h₁ g₄⁻¹
        ((Y.mem_rev _ _).1 h₄)))
      convert h using 1
      group
  aligned_rev a x y := by
    constructor
    · intro H g h₁ h h₂ k h₃
      have h := hconj g _ (hinv _ (H g⁻¹ ((Y.mem_rev _ _).2 (by rwa [inv_inv])) k h₃ h h₂))
      convert h using 1
      group
    · intro H g h₁ h h₂ k h₃
      have h := hconj g _ (hinv _ (H g⁻¹ ((Y.mem_rev _ _).1 h₁) k h₃ h h₂))
      convert h using 1
      group
  flat_one := hflat
  aligned_one := haligned

omit [TopologicalSpace
  G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem nonempty_s (x : Y.X) : (Y.s x).Nonempty := by
  by_contra h
  have h1 := Y.lintegral x
  rw [lintegral_congr fun g ↦ not_not.1 fun h2 ↦ h ⟨g, Y.mem x g h2⟩, lintegral_zero] at h1
  exact zero_ne_one h1

open scoped Classical in
omit [TopologicalSpace
  G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- **The labels of the elements of a set** of the measure `m` are at most the part `m`. -/
theorem card_le {M : Set G} (hM : MeasurableSet M) :
    (#(univ.filter fun x ↦ Y.s x ⊆ M) : ℝ≥0∞) ≤ Fintype.card Y.X * μ M := by
  have h1 : ∀ x ∈ univ.filter fun x ↦ Y.s x ⊆ M, (1 : ℝ≥0∞) ≤ ∫⁻ g in M, Y.ρ x g ∂μ := fun x hx ↦ by
    rw [← Y.lintegral x, ← lintegral_indicator hM]
    refine lintegral_mono fun g ↦ ?_
    by_cases hg : Y.ρ x g = 0
    · rw [hg]; exact bot_le
    · rw [Set.indicator_of_mem ((mem_filter.1 hx).2 (Y.mem x g hg))]
  calc _ = ∑ x ∈ univ.filter fun x ↦ Y.s x ⊆ M, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ x ∈ univ.filter fun x ↦ Y.s x ⊆ M, ∫⁻ g in M, Y.ρ x g ∂μ := sum_le_sum h1
    _ ≤ ∑ x, ∫⁻ g in M, Y.ρ x g ∂μ := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by
      rw [← lintegral_finsetSum _ fun x _ ↦ Y.measurable x, lintegral_congr fun g ↦ Y.sum g,
        lintegral_const, Measure.restrict_apply_univ]

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [SecondCountableTopology G] in
/-- **A condition allows few labels** of each variable. -/
theorem isBounded (hB : MeasurableSet B) (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B)
    (hinv : ∀ g ∈ B, g⁻¹ ∈ B)
    (hflat : ∀ g₁ ∈ Y.s Y.one, ∀ g₂ ∈ Y.s Y.one, ∀ g₃ ∈ Y.s Y.one, ∀ g₄ ∈ Y.s Y.one,
      g₁ * g₂ * g₃⁻¹ * g₄⁻¹ ∈ B)
    (haligned : ∀ g ∈ Y.s Y.one, ∀ h ∈ Y.s Y.one, ∀ k ∈ Y.s Y.one, g * k * h⁻¹ ∈ B) :
    @SquareValues.IsBounded Y.X (Y.squareValues B hconj hinv hflat haligned) _
      ⌊Fintype.card Y.X * μ.real B⌋₊ := by
  classical
  let := Y.squareValues B hconj hinv hflat haligned
  have key : ∀ (x y : G) (p : Y.X → Prop), ((∀ a, p a → ∀ g ∈ Y.s a, x * g * y ∈ B) ∨
      ∀ a, p a → ∀ g ∈ Y.s a, x * g⁻¹ * y ∈ B) →
      #(univ.filter p) ≤ ⌊Fintype.card Y.X * μ.real B⌋₊ := fun x y p hp ↦ by
    obtain ⟨M, hM, hμ, hsub⟩ : ∃ M : Set G, MeasurableSet M ∧ μ M = μ B ∧
        ∀ a, p a → Y.s a ⊆ M := by
      rcases hp with hp | hp
      · exact ⟨{g | x * g * y ∈ B}, ((measurable_const_mul x).mul_const y) hB,
          measure_mul_mul_mem hB x y, fun a ha g hg ↦ hp a ha g hg⟩
      · exact ⟨{g | x * g⁻¹ * y ∈ B}, ((measurable_inv.const_mul x).mul_const y) hB,
          measure_mul_inv_mul_mem hB x y, fun a ha g hg ↦ hp a ha g hg⟩
    refine Nat.le_floor ?_
    have h1 := (Nat.cast_le (α := ℝ≥0∞).2 (card_le_card (s := univ.filter p)
      (t := univ.filter fun a ↦ Y.s a ⊆ M) fun a ha ↦ mem_filter.2 ⟨mem_univ _,
        hsub a (mem_filter.1 ha).2⟩)).trans (Y.card_le hM)
    rw [hμ] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (measure_ne_top _ _)) h1
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
  have hv := fun x ↦ (Y.nonempty_s x).some_mem
  set v := fun x ↦ (Y.nonempty_s x).some
  have h0 : ∀ b c d : Y.X, #(univ.filter fun a ↦ SquareValues.flat a b c d) ≤
      ⌊Fintype.card Y.X * μ.real B⌋₊ := fun b c d ↦
    key 1 (v b * (v c)⁻¹ * (v d)⁻¹) _ (.inl fun a ha g hg ↦ by
      simpa [mul_assoc] using ha g hg _ (hv b) _ (hv c) _ (hv d))
  refine ⟨?_, h0, fun a c d ↦ ?_, fun a b d ↦ ?_, fun a b c ↦ ?_, fun x y ↦ ?_, fun a y ↦ ?_,
    fun a x ↦ ?_⟩
  · refine le_trans ?_ (h0 Y.one Y.one Y.one)
    exact card_pos.2 ⟨Y.one, mem_filter.2 ⟨mem_univ _, SquareValues.flat_one⟩⟩
  · exact key (v a) ((v c)⁻¹ * (v d)⁻¹) _ (.inl fun b hb g hg ↦ by
      simpa [mul_assoc] using hb _ (hv a) g hg _ (hv c) _ (hv d))
  · exact key (v a * v b) (v d)⁻¹ _ (.inr fun c hc g hg ↦ by
      simpa [mul_assoc] using hc _ (hv a) _ (hv b) g hg _ (hv d))
  · exact key (v a * v b * (v c)⁻¹) 1 _ (.inr fun d hd g hg ↦ by
      simpa [mul_assoc] using hd _ (hv a) _ (hv b) _ (hv c) g hg)
  · exact key 1 (v y * (v x)⁻¹) _ (.inl fun a ha g hg ↦ by
      simpa [mul_assoc] using ha g hg _ (hv x) _ (hv y))
  · exact key (v a * v y) 1 _ (.inr fun x hx g hg ↦ by
      simpa [mul_assoc] using hx _ (hv a) g hg _ (hv y))
  · exact key (v a) (v x)⁻¹ _ (.inl fun y hy g hg ↦ by
      simpa [mul_assoc] using hy _ (hv a) _ (hv x) g hg)

end Labels

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A neighbourhood of one whose products with up to four factors are in a given one. -/
theorem exists_symm_nhds {W : Set G} (hW : W ∈ nhds 1) : ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧
    (∀ v ∈ V, v⁻¹ ∈ V) ∧ ∀ v ∈ V, ∀ w ∈ V, ∀ s ∈ V, ∀ t ∈ V, v * w * s * t ∈ W := by
  obtain ⟨V, hV, h1⟩ := exists_nhds_one_split4 hW
  have h2 : interior V ∩ (interior V)⁻¹ ⊆ V := fun v hv ↦ interior_subset hv.1
  refine ⟨interior V ∩ (interior V)⁻¹, isOpen_interior.inter isOpen_interior.inv,
    ⟨mem_interior_iff_mem_nhds.2 hV, by simpa using mem_interior_iff_mem_nhds.2 hV⟩,
    fun v hv ↦ ⟨hv.2, by simpa using hv.1⟩, fun v hv w hw s hs t ht ↦
      h1 (h2 hv) (h2 hw) (h2 hs) (h2 ht)⟩

open scoped Classical in
/-- **There are labels whose sets are small**, up to the part `ε` of the labels, and one of them is
near to one. Small sets are those inside of one of the open sets `O g`. -/
theorem exists_labels (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {O : G → Set G} (hO : ∀ g, IsOpen (O g)) (hmem : ∀ g, g ∈ O g) {W : Set G} (hW : W ∈ nhds 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ Y : Labels μ, Y.s Y.one ⊆ W ∧
      (#(univ.filter fun x ↦ ¬ ∃ g, Y.s x ⊆ O g) : ℝ) ≤ ε * Fintype.card Y.X := by
  obtain ⟨V, hVo, hV1, hVi, hV⟩ := exists_symm_nhds hW
  obtain ⟨n, C, hC, hd, hu, hCO⟩ := exists_cells
    (O := fun g ↦ (O g ∩ (O g⁻¹)⁻¹) ∩ {h | g⁻¹ * h ∈ V})
    (fun g ↦ ((hO g).inter (hO g⁻¹).inv).inter (hVo.preimage (continuous_const_mul _)))
    fun g ↦ ⟨⟨hmem g, by simpa using hmem g⁻¹⟩, by simpa using hV1⟩
  -- a set of positive measure near to one
  obtain ⟨j, hj, hjW⟩ : ∃ j, 0 < μ.real (C j) ∧ C j ⊆ W := by
    have h1 : μ V ≠ 0 := (hVo.measure_pos μ ⟨1, hV1⟩).ne'
    have h2 : ∃ j, μ (V ∩ C j) ≠ 0 := by
      by_contra! h
      refine h1 (measure_mono_null (t := ⋃ j, V ∩ C j) ?_ (measure_iUnion_null h))
      rw [← Set.inter_iUnion, hu, Set.inter_univ]
    obtain ⟨j, hj⟩ := h2
    refine ⟨j, ENNReal.toReal_pos (fun h ↦ hj (measure_mono_null Set.inter_subset_right h))
      (measure_ne_top _ _), fun x hx ↦ ?_⟩
    obtain ⟨y, hyV, hyC⟩ := nonempty_of_measure_ne_zero hj
    obtain ⟨g, hg⟩ := hCO j
    have h3 := hV y hyV _ (hVi _ (hg hyC).2) _ (hg hx).2 1 hV1
    convert h3 using 1
    group
  obtain ⟨M, hM⟩ := exists_nat_ge (max (1 / μ.real (C j)) ((n + 1) / ε))
  obtain ⟨X, _, c, ρ, hX, h1, h2, h3, h4, h5, h6⟩ := exists_cellLabels μ hC hd hu M
  obtain ⟨x₀, hx₀⟩ := h6 j ((div_le_iff₀ hj).1 ((le_max_left _ _).trans hM))
  have h0 := Measure.measurePreserving_inv μ
  set t : X → Set G := fun x ↦ (c x).elim Set.univ C with ht
  have htm : ∀ x g, ρ x g ≠ 0 → g ∈ t x := fun x g hg ↦ by
    rcases h : c x with _ | i
    · simp [ht, h]
    · simpa [ht, h] using h4 x i g h hg
  refine ⟨{
    X := X × Bool
    s := fun x ↦ {g | (if x.2 then g⁻¹ else g) ∈ t x.1}
    ρ := fun x g ↦ ρ x.1 (if x.2 then g⁻¹ else g)
    rev := fun x ↦ (x.1, !x.2)
    one := (x₀, false)
    measurable := fun ⟨x, i⟩ ↦ by
      cases i
      · exact h1 x
      · exact (h1 x).comp measurable_inv
    lintegral := fun ⟨x, i⟩ ↦ by
      cases i
      · exact h2 x
      · exact (h0.lintegral_comp (h1 x)).trans (h2 x)
    sum := fun g ↦ by
      rw [Fintype.sum_prod_type, sum_comm]
      simp [h3]
      ring
    mem := fun x g hg ↦ htm _ _ hg
    rev_rev := fun x ↦ by simp
    mem_rev := fun ⟨x, i⟩ g ↦ by cases i <;> simp
    density_rev := fun ⟨x, i⟩ g ↦ by cases i <;> simp }, ?_, ?_⟩
  · intro g hg
    exact hjW (by simpa [ht, hx₀] using hg)
  · have h7 : (univ.filter fun x : X × Bool ↦ ¬ ∃ g, {g | (if x.2 then g⁻¹ else g) ∈ t x.1} ⊆ O g) ⊆
        (univ.filter fun x ↦ c x = none) ×ˢ univ := fun ⟨x, i⟩ hx ↦ by
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩
      by_contra h
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 h
      obtain ⟨g, hg⟩ := hCO l
      refine (mem_filter.1 hx).2 ?_
      cases i
      · exact ⟨g, fun y hy ↦ (hg (by simpa [ht, hl] using hy)).1.1⟩
      · exact ⟨g⁻¹, fun y hy ↦ by
          simpa using (hg (show y⁻¹ ∈ C l by simpa [ht, hl] using hy)).1.2⟩
    have h8 := (card_le_card h7).trans_eq (card_product _ _)
    have h9 : (#(univ.filter fun x : X × Bool ↦
        ¬ ∃ g, {g | (if x.2 then g⁻¹ else g) ∈ t x.1} ⊆ O g) : ℝ) ≤ (n + 1) * 2 := by
      have h10 := h8.trans (Nat.mul_le_mul_right _ h5)
      simp only [card_univ, Fintype.card_bool] at h10
      exact_mod_cast h10
    refine h9.trans ?_
    have h11 : (n + 1 : ℝ) ≤ ε * (M + 1) := by
      have h12 := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hM)
      linarith
    simp only [Fintype.card_prod, Fintype.card_bool, hX]
    push_cast
    linarith

end LGT.CompactGroup

end
