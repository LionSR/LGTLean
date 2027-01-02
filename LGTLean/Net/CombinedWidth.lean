/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EnergyWidth

/-!
# The energy width of a finite sum of measures

For a finite measure `μ` on `ℝ` and `η > 0`, the energy width `ManyBody.UnitaryFlow.energyWidth μ η`
is the infimum of the lengths `|A|` of the measurable sets `A` of finite length with `μ(Aᶜ) < η`. In
the applications `μ` is the spectral measure of a vector.

For finitely many finite measures `μ_q`, `q ∈ Q`, the union of sets that almost carry the members
almost carries the sum, hence `energyWidth (∑ μ_q) (∑ η_q) ≤ ∑ energyWidth μ_q η_q`. Conversely, if
`μ` dominates a multiple of the length on a set `I`, then `energyWidth μ η` is bounded below. The
combination gives a lower bound for the width of at least one `μ_q` from a density bound on the sum
alone, with no information on how the mass is distributed over the members.

## Main results

* `ManyBody.UnitaryFlow.energyWidth_sum_le`: subadditivity of the width.
* `ManyBody.UnitaryFlow.density_le_loss_add_width`: a lower density bound bounds the width below.
* `ManyBody.UnitaryFlow.exists_energyWidth_lower_of_density`: some member has a large width.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace ManyBody.UnitaryFlow

variable {Q : Type*} [Fintype Q] [Nonempty Q]

/-- For finite measures `μ q` and losses `η q > 0`,
`energyWidth (∑ q, μ q) (∑ q, η q) ≤ ∑ q, energyWidth (μ q) (η q)`. -/
theorem energyWidth_sum_le (μ : Q → Measure ℝ) [∀ q, IsFiniteMeasure (μ q)]
    (η : Q → ℝ) (hη : ∀ q, 0 < η q) :
    energyWidth (∑ q, μ q) (∑ q, η q) ≤ ∑ q, energyWidth (μ q) (η q) := by
  let w (q : Q) := energyWidth (μ q) (η q)
  by_contra! h
  let δ := (energyWidth (∑ q, μ q) (∑ q, η q) - ∑ q, w q) / Fintype.card Q
  have hn : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < δ := div_pos (sub_pos.mpr h) hn
  choose A ha hf he hw using fun q ↦ exists_set_of_energyWidth_lt (μ := μ q)
    (hη q) (show w q < w q + δ from lt_add_of_pos_right _ hd)
  let U := ⋃ q ∈ Finset.univ, A q
  have hu : MeasurableSet U := MeasurableSet.biUnion Finset.univ.countable_toSet fun q _ ↦ ha q
  have hu' : volume U ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr fun q _ ↦ hf q) (measure_biUnion_finset_le _ _)
  have he' : (∑ q, μ q).real Uᶜ < ∑ q, η q := by
    rw [Measure.real_def, sum_apply, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ ?_
    have hs : A q ⊆ U := subset_iUnion₂_of_subset q (Finset.mem_univ q) Subset.rfl
    exact (measureReal_mono (compl_subset_compl.mpr hs)).trans_lt (he q)
  have hl := (energyWidth_le hu hu' he').trans (measureReal_biUnion_finset_le _ _)
  have ht := hl.trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun q _ ↦ hw q))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    show Fintype.card Q * δ = _ from mul_div_cancel₀ _ hn.ne'] at ht
  linarith

/-- Let `I` have finite length, `a > 0`, `b ≥ 0`, `η > 0`, and suppose `a |A ∩ I| ≤ b μ(A)` for all
measurable `A`. Then `a |I| ≤ b η + a energyWidth μ η`. -/
theorem density_le_loss_add_width {μ : Measure ℝ} [IsFiniteMeasure μ]
    {I : Set ℝ} (hf : volume I ≠ ∞) {a b η : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hη : 0 < η) (h : ∀ A : Set ℝ, MeasurableSet A → a * volume.real (A ∩ I) ≤ b * μ.real A) :
    a * volume.real I ≤ b * η + a * energyWidth μ η := by
  by_contra! h'
  obtain ⟨A, hA, hfA, he, hw⟩ := exists_set_of_energyWidth_lt hη
    (show energyWidth μ η < (a * volume.real I - b * η) / a from
      (lt_div_iff₀ ha).mpr (by linarith))
  have hl := (h Aᶜ hA.compl).trans (mul_le_mul_of_nonneg_left he.le hb)
  have ht := measureReal_mono (μ := volume) (show I ∩ A ⊆ A from inter_subset_right) hfA
  have hd : volume.real (I ∩ A) + volume.real (Aᶜ ∩ I) = volume.real I := by
    rw [inter_comm Aᶜ, ← sdiff_eq]
    exact measureReal_inter_add_sdiff hA hf
  linarith [mul_le_mul_of_nonneg_left ht ha.le, (lt_div_iff₀ ha).mp hw,
    congrArg (fun r ↦ a * r) hd]

/-- Let `I` have finite length `|I| ≥ 2 w`, and suppose `a |A ∩ I| ≤ b ∑ q, μ q A` for all
measurable `A`, where `a > 0` and `b ≥ 0`. If `b |Q| η ≤ a w` with `η > 0`, then
`energyWidth (μ q) η ≥ w / |Q|` for some `q`. -/
theorem exists_energyWidth_lower_of_density (μ : Q → Measure ℝ)
    [∀ q, IsFiniteMeasure (μ q)] {I : Set ℝ} (hf : volume I ≠ ∞)
    {w a b η : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hη : 0 < η) (hw : 2 * w ≤ volume.real I)
    (h : ∀ A : Set ℝ, MeasurableSet A →
      a * volume.real (A ∩ I) ≤ b * (∑ q, μ q).real A)
    (he : b * (Fintype.card Q * η) ≤ a * w) :
    ∃ q, w ≤ Fintype.card Q * energyWidth (μ q) η := by
  have hn : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  have : IsFiniteMeasure (∑ q, μ q) := ⟨by
    rw [sum_apply]
    exact lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)⟩
  have ht := density_le_loss_add_width hf ha hb (mul_pos hn hη) h
  have hu := energyWidth_sum_le μ (fun _ ↦ η) (fun _ ↦ hη)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hu
  have hs : w ≤ ∑ q, energyWidth (μ q) η := by
    apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonneg_left hu ha.le, mul_le_mul_of_nonneg_left hw ha.le]
  by_contra! h'
  have hl := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun q _ ↦ h' q)
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hl
  exact hl.not_ge (mul_le_mul_of_nonneg_left hs hn.le)

end ManyBody.UnitaryFlow
