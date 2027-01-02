/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.DensityGain
import LGTLean.Net.AverageOverlap

/-!
# Bounds of the lowest energy with the electric energy `1 - ν*`

Let `G` be a compact group, `ν ≤ C` a class density (`LGT.CompactGroup.IsClassDensity`) and `B ⊆ G`
a set that is invariant under conjugation, `μ(B)` its Haar measure.

`LGT.CompactGroup.lowestDensityEnergy_mem`: **the lowest energy in two fields with the electric
energy `1 - ν*` is between `(1 - 2 √(C μ(B))) m` and `m`**,
`m = min (a |E| + h |E|) (min (b |P| + h |E|) (a |E| + J |V|))`, as for `ν = 1` in
`LGTLean/Models/PureGauge/CompactTwoField.lean`. The operator `ν*` need not be positive.

*Proof.* A multiplication of a link with the law `ν` leads into the set of a flat holonomy, or of a
link in `B`, with a probability of at most `C μ(B)`. So `LGT.averageGain_add_le` applies. The upper
bound is from the constant function and the indicators of two sets.
-/

open MeasureTheory Function Finset
open scoped ENNReal

noncomputable section

namespace LGT.CompactGroup

open GroupElement (gaugeAct HasUniformLinks)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x : V, Λ.Path x x} {B : Set G} {ν : G → ℝ≥0∞} {C : ℝ≥0∞}

/-! ### The law of a multiplication -/

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [TopologicalSpace G] [Group G] in
theorem withDensity_le (hC : ∀ g, ν g ≤ C) {S : Set G} (hS : MeasurableSet S) :
    μ.withDensity ν S ≤ C * μ S := by
  rw [withDensity_apply _ hS]
  refine (lintegral_mono fun g ↦ hC g).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [TopologicalSpace G] in
theorem IsClassDensity.isProbabilityMeasure (h : IsClassDensity μ ν) :
    IsProbabilityMeasure (μ.withDensity ν) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, h.lintegral]⟩

omit [SecondCountableTopology G] in
/-- The law is invariant under the inversion. -/
theorem IsClassDensity.lintegral_inv (h : IsClassDensity μ ν) {φ : G → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ k, φ k⁻¹ ∂μ.withDensity ν = ∫⁻ k, φ k ∂μ.withDensity ν := by
  have hφ' : Measurable fun k ↦ φ k⁻¹ := hφ.comp measurable_inv
  rw [lintegral_withDensity_eq_lintegral_mul _ h.measurable hφ,
    lintegral_withDensity_eq_lintegral_mul _ h.measurable hφ',
    ← (Measure.measurePreserving_inv μ).lintegral_comp (h.measurable.mul hφ)]
  refine lintegral_congr fun k ↦ ?_
  simp [h.inv]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsMulLeftInvariant] in
/-- The uniform law. -/
theorem isClassDensity_one : IsClassDensity μ fun _ ↦ 1 :=
  ⟨measurable_const, by simp, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsMulLeftInvariant] in
/-- The upper bound of a density is at least one. -/
theorem IsClassDensity.one_le (h : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ C) : 1 ≤ C := by
  rw [← h.lintegral]
  exact (lintegral_mono hC).trans_eq (by simp)

/-! ### Two conditions that are nearly exclusive -/

variable {f : (E → G) → ℝ≥0∞}

/-- A multiplication of a link and a set of configurations. -/
theorem linkDensityGain_add_le (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ C) (hCt : C ≠ ∞) (e : E)
    {S : Set (E → G)} (hS : MeasurableSet S)
    (h : ∀ U : E → G, μ {k : G | Pi.mulSingle e k * U ∈ S} ≤ μ B) (hf : Measurable f)
    (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    (linkDensityGain μ ν e f).toReal + (∫⁻ U in S, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤
      (1 + 2 * √(C.toReal * μ.real B)) * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal := by
  have hact : ∀ k : G, MeasurePreserving (fun U : E → G ↦ Pi.mulSingle e k * U)
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := fun k ↦ measurePreserving_mul_left _ _
  have hm := measurable_linkAct (G := G) e
  have := hν.isProbabilityMeasure
  have hmk : ∀ U, MeasurableSet {k : G | Pi.mulSingle e k * U ∈ S} := fun U ↦
    (hm.comp (measurable_prodMk_right (y := U))) hS
  rw [linkDensityGain_eq μ hν.measurable e hf,
    densityAverageGain_eq_averageGain hν.measurable hm hf]
  have h1 := averageGain_add_le (κ := μ.withDensity ν) hact hm hS (θ := C * μ B)
    (fun U ↦ (withDensity_le hC (hmk U)).trans (mul_le_mul_right (h U) _))
    (averageSymm_of_inv hact hm (fun k U ↦ by
      rw [← mul_assoc, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, one_mul])
      hν.lintegral_inv) (ENNReal.mul_ne_top hCt (measure_ne_top _ _)) hf hN
  rwa [ENNReal.toReal_mul] at h1

omit [Fintype P] [DecidableEq V] [Fintype V] in
/-- **A link and a plaquette through it.** -/
theorem linkDensityGain_add_flat_le (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ C) (hCt : C ≠ ∞)
    (hB : MeasurableSet B) {p : P} {e : E} (hp : #(plaq p).2.links = (plaq p).2.length)
    (he : e ∈ (plaq p).2.links) (hf : Measurable f)
    (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    (linkDensityGain μ ν e f).toReal +
      (∫⁻ U in {U | (plaq p).2.holonomy U ∈ B}, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤
        (1 + 2 * √(C.toReal * μ.real B)) * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal := by
  refine linkDensityGain_add_le hν hC hCt e (measurable_holonomy _ hB) (fun U ↦ ?_) hf hN
  obtain ⟨x, y, h | h⟩ := Lattice.Path.exists_holonomy_update U (plaq p).2 hp he
  · refine le_trans (measure_mono fun k hk ↦ ?_) (measure_mul_mul_mem hB x (U e * y)).le
    change (plaq p).2.holonomy (Pi.mulSingle e k * U) ∈ B at hk
    rw [mulSingle_mul_eq_update, h] at hk
    exact show x * k * (U e * y) ∈ B by simpa only [mul_assoc] using hk
  · refine le_trans (measure_mono fun k hk ↦ ?_) (measure_mul_inv_mul_mem hB (x * (U e)⁻¹) y).le
    change (plaq p).2.holonomy (Pi.mulSingle e k * U) ∈ B at hk
    rw [mulSingle_mul_eq_update, h, _root_.mul_inv_rev] at hk
    exact show x * (U e)⁻¹ * k⁻¹ * y ∈ B by simpa only [mul_assoc] using hk

/-- **A link and its value.** -/
theorem linkDensityGain_add_aligned_le (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ C) (hCt : C ≠ ∞)
    (hB : MeasurableSet B) (e : E) (hf : Measurable f)
    (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    (linkDensityGain μ ν e f).toReal +
      (∫⁻ U in {U | U e ∈ B}, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤
        (1 + 2 * √(C.toReal * μ.real B)) * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal := by
  refine linkDensityGain_add_le hν hC hCt e (measurable_pi_apply e hB) (fun U ↦ ?_) hf hN
  have h := measure_mul_mul_mem (μ := μ) hB 1 (U e)
  simp only [one_mul] at h
  simpa using h.le

omit [Fintype V] [DecidableEq E] in
/-- **The source of a link and its value.** -/
theorem vertexGain_add_aligned_le (hB : MeasurableSet B) {e : E} (he : Λ.src e ≠ Λ.dst e)
    (hf : Measurable f) (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    (vertexGain μ Λ (Λ.src e) f).toReal +
      (∫⁻ U in {U | U e ∈ B}, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤
        (1 + 2 * √(μ.real B)) * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal := by
  have hact : ∀ k : G, MeasurePreserving (fun U : E → G ↦
      gaugeAct (Λ := Λ) (Pi.mulSingle (Λ.src e) k) U) (Measure.pi fun _ ↦ μ)
        (Measure.pi fun _ ↦ μ) := fun k ↦ measurePreserving_gaugeAct μ Λ _
  have hm := measurable_vertexAct (G := G) (Λ := Λ) (Λ.src e)
  exact averageGain_add_le (κ := μ) hact hm (measurable_pi_apply e hB) (θ := μ B) (fun U ↦ by
    have h := measure_mul_mul_mem (μ := μ) hB 1 (U e)
    simp only [one_mul] at h
    simpa [gaugeAct, Pi.mulSingle_eq_of_ne he.symm] using h.le)
    (averageSymm_of_inv hact hm (fun k U ↦ by
      rw [GroupElement.gaugeAct_gaugeAct, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one,
        GroupElement.gaugeAct_one])
      fun hφ ↦ (Measure.measurePreserving_inv μ).lintegral_comp hφ) (measure_ne_top _ _) hf hN

/-! ### The lower bound -/

variable {a b J h : ℝ}

/-- The part of the norm that a term does not give, as a mean over the terms. -/
theorem sum_deficit_eq {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ) {N : ℝ} (hN : N ≠ 0) :
    (Fintype.card ι : ℝ) * ((∑ i, (1 - g i / N)) / Fintype.card ι) * N =
      Fintype.card ι * N - ∑ i, g i := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mul_div_cancel₀ _ hc, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sub_mul, div_mul_cancel₀ _ hN]

open scoped Classical in
/-- **The lower bound for all functions.** -/
theorem densityLinksGain_le [Nonempty P] [Nonempty V] (hν : IsClassDensity μ ν)
    (hC : ∀ g, ν g ≤ C) (hCt : C ≠ ∞) (hB : MeasurableSet B) {r k δ : ℕ} (hr : 0 < r)
    (hlen : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hcard : ∀ p, #(plaq p).2.links = r)
    (haround : ∀ e, #{p | e ∈ (plaq p).2.links} = k) (HL : HasUniformLinks Λ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hf : Measurable f)
    (hN0 : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ 0)
    (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    densityLinksGain μ ν Λ plaq B a b J h f ≤ (totalWeight V E P a b J h -
      (1 - 2 * √(C.toReal * μ.real B)) * min (a * Fintype.card E + h * Fintype.card E)
        (min (b * Fintype.card P + h * Fintype.card E) (a * Fintype.card E + J * Fintype.card V))) *
          (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal := by
  obtain ⟨e₀, -⟩ := Finset.card_pos.1 (HL.card_out (Classical.arbitrary V) ▸ HL.pos)
  have : Nonempty E := ⟨e₀⟩
  set N := (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal with hNd
  have hNr : 0 < N := ENNReal.toReal_pos hN0 hN
  set η := 2 * √(C.toReal * μ.real B) with hη
  have hη1 : 2 * √(μ.real B) ≤ η := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) two_pos.le
    exact le_mul_of_one_le_left measureReal_nonneg
      (by simpa using ENNReal.toReal_mono hCt (hν.one_le hC))
  have hle : ∀ x : ℝ≥0∞, x ≤ ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) → 0 ≤ 1 - x.toReal / N :=
    fun x hx ↦ sub_nonneg.2 ((div_le_one hNr).2 (ENNReal.toReal_mono hN hx))
  have hpair : ∀ {x y c : ℝ}, x + y ≤ (1 + c) * N → c ≤ η → 1 - η ≤ (1 - x / N) + (1 - y / N) :=
    fun {x y c} h1 h2 ↦ by
      have h3 : (x + y) / N ≤ 1 + c := (div_le_iff₀ hNr).2 h1
      rw [add_div] at h3
      linarith
  set xl : E → ℝ := fun e ↦ 1 - (linkDensityGain μ ν e f).toReal / N with hxl
  set xp : P → ℝ := fun p ↦ 1 - (∫⁻ U in {U | (plaq p).2.holonomy U ∈ B}, f U ^ 2
    ∂Measure.pi fun _ ↦ μ).toReal / N with hxp
  set xv : V → ℝ := fun v ↦ 1 - (vertexGain μ Λ v f).toReal / N with hxv
  set xa : E → ℝ := fun e ↦ 1 - (∫⁻ U in {U | U e ∈ B}, f U ^ 2
    ∂Measure.pi fun _ ↦ μ).toReal / N with hxa
  have h1 := le_mean_add_mean (x := xl) (y := xp) (S := fun p ↦ (plaq p).2.links) hr hcard
    (fun e ↦ by convert haround e) fun p e he ↦ hpair
      (linkDensityGain_add_flat_le hν hC hCt hB (hlen p) he hf hN) le_rfl
  have h2 := le_mean_add_mean (x := xl) (y := xa) (S := fun e : E ↦ {e}) (k := 1) one_pos
    (fun _ ↦ card_singleton _)
    (fun e ↦ card_eq_one.2 ⟨e, by ext; simp [eq_comm]⟩) fun e' e he ↦ by
      rw [mem_singleton.1 he]
      exact hpair (linkDensityGain_add_aligned_le hν hC hCt hB e' hf hN) le_rfl
  have h3 := le_mean_add_mean (x := xa) (y := xv) 
    (S := fun v ↦ univ.filter fun e ↦ Λ.src e = v) (k := 1) HL.pos
    (fun v ↦ by convert HL.card_out v)
    (fun e ↦ card_eq_one.2 ⟨Λ.src e, by ext; simp [eq_comm]⟩) fun v e he ↦ by
      rw [← (mem_filter.1 he).2, add_comm]
      exact hpair (vertexGain_add_aligned_le hB (HL.src_ne_dst e) hf hN) hη1
  rw [add_comm] at h3
  have h4 := le_chain (A := a * Fintype.card E) (B := b * Fintype.card P) (C := J * Fintype.card V)
    (D := h * Fintype.card E) (z := (∑ v, xv v) / Fintype.card V) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (div_nonneg (sum_nonneg fun e _ ↦ hle _ (linkDensityGain_le μ hν e hf)) (Nat.cast_nonneg _))
    (div_nonneg (sum_nonneg fun p _ ↦ hle _ (setLIntegral_le_lintegral _ _)) (Nat.cast_nonneg _))
    (div_nonneg (sum_nonneg fun v _ ↦ hle _ ((isAveraging_vertex μ Λ v).averageGain_le hf))
      (Nat.cast_nonneg _))
    (div_nonneg (sum_nonneg fun e _ ↦ hle _ (setLIntegral_le_lintegral _ _)) (Nat.cast_nonneg _))
    h1 h2 h3
  have h5 := mul_le_mul_of_nonneg_right h4 hNr.le
  have e1 : (Fintype.card E : ℝ) * ((∑ e, xl e) / Fintype.card E) * N = Fintype.card E * N -
      ∑ e, (linkDensityGain μ ν e f).toReal := sum_deficit_eq _ hNr.ne'
  have e2 : (Fintype.card P : ℝ) * ((∑ p, xp p) / Fintype.card P) * N = Fintype.card P * N -
      ∑ p, (∫⁻ U in {U | (plaq p).2.holonomy U ∈ B}, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal :=
    sum_deficit_eq _ hNr.ne'
  have e3 : (Fintype.card V : ℝ) * ((∑ v, xv v) / Fintype.card V) * N = Fintype.card V * N -
      ∑ v, (vertexGain μ Λ v f).toReal := sum_deficit_eq _ hNr.ne'
  have e4 : (Fintype.card E : ℝ) * ((∑ e, xa e) / Fintype.card E) * N = Fintype.card E * N -
      ∑ e, (∫⁻ U in {U | U e ∈ B}, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal :=
    sum_deficit_eq _ hNr.ne'
  rw [densityLinksGain, totalGain, totalWeight, sub_mul]
  refine le_sub_iff_add_le.2 ?_
  refine (add_le_add le_rfl h5).trans (le_of_eq ?_)
  linear_combination a * e1 + b * e2 + J * e3 + h * e4

/-! ### The upper bound -/

theorem sum_toReal_nonneg {ι : Type*} [Fintype ι] (g : ι → ℝ≥0∞) : 0 ≤ ∑ i, (g i).toReal :=
  sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [DecidableEq E] in
/-- The gain of an indicator for a condition that holds on its set. -/
theorem setLIntegral_indicator_eq {S T : Set (E → G)} (hS : MeasurableSet S) (h : S ⊆ T) :
    ∫⁻ U in T, S.indicator (1 : (E → G) → ℝ≥0∞) U ^ 2 ∂(Measure.pi fun _ ↦ μ) =
      (Measure.pi fun _ ↦ μ) S := by
  have h1 : ∀ U, S.indicator (1 : (E → G) → ℝ≥0∞) U ^ 2 = S.indicator 1 U := fun U ↦ by
    by_cases hU : U ∈ S <;> simp [hU]
  simp only [h1]
  rw [lintegral_indicator_one hS, Measure.restrict_apply hS, Set.inter_eq_left.2 h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsMulLeftInvariant] [DecidableEq E] [Fintype V] in
/-- The gain of a gauge-invariant set for the gauge transformations at a vertex. -/
theorem vertexGain_indicator {S : Set (E → G)} (hS : MeasurableSet S)
    (h : ∀ (k : V → G) U, gaugeAct (Λ := Λ) k U ∈ S ↔ U ∈ S) (v : V) :
    vertexGain μ Λ v (S.indicator 1) = (Measure.pi fun _ ↦ μ) S := by
  have h1 : ∀ (k : G) U, S.indicator (1 : (E → G) → ℝ≥0∞) U *
      S.indicator 1 (gaugeAct (Λ := Λ) (Pi.mulSingle v k) U) = S.indicator 1 U := fun k U ↦ by
    by_cases hU : U ∈ S <;> simp [hU, h]
  rw [vertexGain, averageGain]
  simp only [h1, lintegral_indicator_one hS, lintegral_const, measure_univ, mul_one]

/-- **The upper bound**, from three functions. -/
theorem lowestDensityEnergy_le (hν : IsClassDensity μ ν) (hB : MeasurableSet B) (hB1 : B ∈ nhds 1)
    (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    lowestDensityEnergy μ ν Λ plaq B a b J h ≤
      min (a * Fintype.card E + h * Fintype.card E)
        (min (b * Fintype.card P + h * Fintype.card E)
          (a * Fintype.card E + J * Fintype.card V)) := by
  have hflat : MeasurableSet (flatSet plaq B) := by
    have : flatSet plaq B = ⋂ p, {U | (plaq p).2.holonomy U ∈ B} := by ext U; simp [flatSet]
    rw [this]
    exact MeasurableSet.iInter fun p ↦ measurable_holonomy _ hB
  have hall : MeasurableSet {U : E → G | ∀ e, U e ∈ B} := by
    have : {U : E → G | ∀ e, U e ∈ B} = ⋂ e, {U | U e ∈ B} := by ext U; simp
    rw [this]
    exact MeasurableSet.iInter fun e ↦ measurable_pi_apply e hB
  have hnhds := eventually_mem (plaq := plaq) hB1
  have hpos : ∀ {S : Set (E → G)}, S ∈ nhds 1 → (Measure.pi fun _ : E ↦ μ) S ≠ 0 := fun hS ↦
    (Measure.measure_pos_of_mem_nhds _ hS).ne'
  have hinv : ∀ (k : V → G) U, gaugeAct (Λ := Λ) k U ∈ flatSet plaq B ↔ U ∈ flatSet plaq B := by
    have h1 : ∀ (k : V → G) U, U ∈ flatSet plaq B → gaugeAct (Λ := Λ) k U ∈ flatSet plaq B :=
      fun k U hU p ↦ by
        rw [GroupElement.holonomy_gaugeAct]
        exact hconj _ _ (hU p)
    refine fun k U ↦ ⟨fun hU ↦ ?_, h1 k U⟩
    have h2 := h1 k⁻¹ _ hU
    rwa [GroupElement.gaugeAct_gaugeAct, inv_mul_cancel, GroupElement.gaugeAct_one] at h2
  -- the energy of an indicator from a lower bound of its gain
  have key : ∀ {S : Set (E → G)}, MeasurableSet S → (Measure.pi fun _ : E ↦ μ) S ≠ 0 → ∀ m : ℝ,
      (totalWeight V E P a b J h - m) * ((Measure.pi fun _ : E ↦ μ) S).toReal ≤
        densityLinksGain μ ν Λ plaq B a b J h (S.indicator 1) →
          lowestDensityEnergy μ ν Λ plaq B a b J h ≤ m := fun {S} hS hS0 m hm ↦ by
    have hN : ∫⁻ U, S.indicator (1 : (E → G) → ℝ≥0∞) U ^ 2 ∂(Measure.pi fun _ ↦ μ) =
        (Measure.pi fun _ ↦ μ) S := by
      rw [← setLIntegral_univ]
      exact setLIntegral_indicator_eq hS (Set.subset_univ _)
    have h1 := lowestDensityEnergy_mul_le (Λ := Λ) (plaq := plaq) hν hB ha hb hJ hh
      (measurable_one.indicator hS) (by rw [hN]; exact measure_ne_top _ _)
    rw [hN] at h1
    refine le_of_mul_le_mul_right ?_ (ENNReal.toReal_pos hS0 (measure_ne_top _ _))
    linarith
  refine le_min (key hflat (hpos (hnhds.mono fun U h ↦ h.1)) _ ?_)
    (le_min (key MeasurableSet.univ (by simp) _ ?_) (key (hflat.inter hall) (hpos hnhds) _ ?_))
  · have h0 : ∀ p, ∫⁻ U in {U | (plaq p).2.holonomy U ∈ B}, (flatSet plaq B).indicator
        (1 : (E → G) → ℝ≥0∞) U ^ 2 ∂(Measure.pi fun _ ↦ μ) =
          (Measure.pi fun _ ↦ μ) (flatSet plaq B) := fun p ↦
      setLIntegral_indicator_eq hflat fun U hU ↦ hU p
    rw [densityLinksGain, totalGain]
    simp only [h0, vertexGain_indicator hflat hinv, sum_const, card_univ, nsmul_eq_mul]
    have h1 := mul_nonneg ha (sum_toReal_nonneg fun e ↦
      linkDensityGain μ ν e ((flatSet plaq B).indicator 1))
    have h2 := mul_nonneg hh (sum_toReal_nonneg fun e ↦ ∫⁻ U in {U : E → G | U e ∈ B},
      (flatSet plaq B).indicator (1 : (E → G) → ℝ≥0∞) U ^ 2 ∂Measure.pi fun _ ↦ μ)
    rw [totalWeight]
    linarith
  · have h0 : ∀ e : E, linkDensityGain μ ν e (Set.univ.indicator 1) = 1 := fun e ↦ by
      simp [linkDensityGain, hν.lintegral]
    have h0' : ∀ v : V, vertexGain μ Λ v (Set.univ.indicator 1) = 1 := fun v ↦
      (vertexGain_indicator MeasurableSet.univ (fun _ _ ↦ by simp) v).trans measure_univ
    rw [densityLinksGain, totalGain]
    simp only [h0, h0', measure_univ,
      ENNReal.toReal_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h1 := mul_nonneg hb (sum_toReal_nonneg fun p ↦ ∫⁻ U in {U | (plaq p).2.holonomy U ∈ B},
      Set.univ.indicator (1 : (E → G) → ℝ≥0∞) U ^ 2 ∂Measure.pi fun _ ↦ μ)
    have h2 := mul_nonneg hh (sum_toReal_nonneg fun e ↦ ∫⁻ U in {U : E → G | U e ∈ B},
      Set.univ.indicator (1 : (E → G) → ℝ≥0∞) U ^ 2 ∂Measure.pi fun _ ↦ μ)
    rw [totalWeight]
    linarith
  · have h0 : ∀ p, ∫⁻ U in {U | (plaq p).2.holonomy U ∈ B},
        (flatSet plaq B ∩ {U | ∀ e, U e ∈ B}).indicator (1 : (E → G) → ℝ≥0∞) U ^ 2
          ∂(Measure.pi fun _ ↦ μ) =
            (Measure.pi fun _ ↦ μ) (flatSet plaq B ∩ {U | ∀ e, U e ∈ B}) := fun p ↦
      setLIntegral_indicator_eq (hflat.inter hall) fun U hU ↦ hU.1 p
    have h0' : ∀ e, ∫⁻ U in {U : E → G | U e ∈ B},
        (flatSet plaq B ∩ {U | ∀ e, U e ∈ B}).indicator (1 : (E → G) → ℝ≥0∞) U ^ 2
          ∂(Measure.pi fun _ ↦ μ) =
            (Measure.pi fun _ ↦ μ) (flatSet plaq B ∩ {U | ∀ e, U e ∈ B}) := fun e ↦
      setLIntegral_indicator_eq (hflat.inter hall) fun U hU ↦ hU.2 e
    rw [densityLinksGain, totalGain]
    simp only [h0, h0', sum_const, card_univ, nsmul_eq_mul]
    have h1 := mul_nonneg ha (sum_toReal_nonneg fun e ↦ linkDensityGain μ ν e
      ((flatSet plaq B ∩ {U | ∀ e, U e ∈ B}).indicator 1))
    have h2 := mul_nonneg hJ (sum_toReal_nonneg fun v ↦ vertexGain μ Λ v
      ((flatSet plaq B ∩ {U | ∀ e, U e ∈ B}).indicator 1))
    rw [totalWeight]
    linarith

open scoped Classical in
/-- **The lowest energy in two fields with the electric energy `1 - ν*`.** See the module
docstring. -/
theorem lowestDensityEnergy_mem [Nonempty P] [Nonempty V] (hν : IsClassDensity μ ν)
    (hC : ∀ g, ν g ≤ C) (hCt : C ≠ ∞) (hB : MeasurableSet B) (hB1 : B ∈ nhds 1)
    (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) {r k δ : ℕ} (hr : 0 < r)
    (hlen : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hcard : ∀ p, #(plaq p).2.links = r)
    (haround : ∀ e, #{p | e ∈ (plaq p).2.links} = k) (HL : HasUniformLinks Λ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    let m := min (a * Fintype.card E + h * Fintype.card E)
      (min (b * Fintype.card P + h * Fintype.card E) (a * Fintype.card E + J * Fintype.card V))
    (1 - 2 * √(C.toReal * μ.real B)) * m ≤ lowestDensityEnergy μ ν Λ plaq B a b J h ∧
      lowestDensityEnergy μ ν Λ plaq B a b J h ≤ m := by
  refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, lowestDensityEnergy_le hν hB hB1 hconj ha hb hJ hh⟩
  obtain ⟨f, hf, hN0, hN, h1⟩ := exists_densityLinksGain_ge (Λ := Λ) (plaq := plaq) hν hB ha hb hJ
    hh hε
  have h2 := densityLinksGain_le (Λ := Λ) (plaq := plaq) hν hC hCt hB hr hlen hcard haround HL ha
    hb hJ hh hf hN0 hN
  have h3 := le_of_mul_le_mul_right (h1.trans h2) (ENNReal.toReal_pos hN0 hN)
  linarith

end LGT.CompactGroup

end
