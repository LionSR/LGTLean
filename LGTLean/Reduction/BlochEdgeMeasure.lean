/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochEdge
import LGTLean.Reduction.BlochAtoms

/-!
# Multiplicity at the lower edge of a Bloch band

At a simple quadratic minimum there is a fixed energy interval
in which only the last member of the nonincreasing list contributes.
In particular the full measure there has the same volume asymptotic
as that one level. Absolute continuity holds up to the value of
the least level at any chosen momentum, since a flat energy must
be at least this large.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace LGT

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
  {M : (Fin D → ℂ) → Matrix Q Q ℂ} {E : (Fin D → ℝ) → ℝ} {c₁ c₂ : ℝ}
  {F : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

/-- The bottom level has index independent of momentum. Every
other index is separated from the global minimum. -/
theorem HasQuadraticMinimum.exists_bottom_level (h : HasQuadraticMinimum M E c₁ c₂)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F) :
    ∃ i, (∀ k, F k i = E k) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ k j, F k j ≤ E 0 + ε → j = i := by
  obtain ⟨i₀, -⟩ := (hF.mem_iff 0 _).1 (h.mem 0)
  have hn : 0 < Fintype.card Q := Nat.zero_lt_of_lt i₀.isLt
  have hn' : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast hn
  let i : Fin (Fintype.card Q) := ⟨_, Nat.sub_lt hn Nat.one_pos⟩
  have hi (j : Fin (Fintype.card Q)) : j ≤ i := Fin.le_def.2 (Nat.le_sub_one_of_lt j.isLt)
  have hmem (k) (j) := (hF.mem_iff k (F k j : ℂ)).2 ⟨j, rfl⟩
  have hle (k) (j) : E k ≤ F k j := (h.least k _ (hmem k j)).2
  have he (k) : F k i = E k := by
    obtain ⟨j, hj⟩ := (hF.mem_iff k _).1 (h.mem k)
    exact le_antisymm ((hF.ordered k (hi j)).trans_eq (Complex.ofReal_injective hj)) (hle k i)
  have hc := h.lower_pos
  have hd := h.upper_pos
  refine ⟨i, he, Min.min ((Fintype.card Q : ℝ) * c₁ / 2)
    ((Fintype.card Q : ℝ) * c₁ * c₁ / (2 * c₂)), by positivity, fun k j hj ↦ ?_⟩
  have hz : 2 * c₂ * momentumWeight k ≤ Fintype.card Q * c₁ := by
    have hu := (h.lower k).trans ((sub_le_iff_le_add'.2 ((hle k j).trans hj)).trans
      (min_le_right _ _))
    apply le_of_mul_le_mul_right _ hc
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * c₂)).1 hu]
  obtain ⟨hm, hg⟩ := h.isolated k hz
  have hej : F k j = E k := by
    by_contra hne
    have hb := hg _ (hmem k j) (Complex.ofReal_injective.ne hne)
    rw [Complex.ofReal_re] at hb
    linarith only [hb, h.min k, hj.trans (add_le_add_right (min_le_left _ _) _), mul_pos hn' hc]
  rw [hF.rootMultiplicity_eq_sum, ← Finset.card_filter] at hm
  by_contra hnij
  have hsub : ({j, i} : Finset _) ⊆ Finset.univ.filter (fun l ↦ F k l = E k) := by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hej⟩
    · rw [Finset.mem_singleton.1 hl]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he k⟩
  have hcard := Finset.card_le_card hsub
  simp [hm, hnij] at hcard

/-- The full measure equals the pushforward of the bottom
level in a fixed neighbourhood of the minimum. -/
theorem HasQuadraticMinimum.exists_blochEnergyMeasure_eq (h : HasQuadraticMinimum M E c₁ c₂)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : Set ℝ, MeasurableSet s → s ⊆ Iic (E 0 + ε) →
      blochEnergyMeasure F s = blochLevelMeasure E s := by
  obtain ⟨i, hi, ε, hε, hu⟩ := h.exists_bottom_level hF
  refine ⟨ε, hε, fun s hs hsub ↦ ?_⟩
  rw [blochEnergyMeasure, sum_apply, Finset.sum_eq_single i]
  · simp_rw [hi]
  · intro j _ hji
    have he : (fun k ↦ F k j) ⁻¹' s = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun k hk ↦ hji (hu k j (hsub hk))
    have hm : Measurable fun k ↦ F k j := ((continuous_apply j).comp hF.continuous).measurable
    rw [blochLevelMeasure, Measure.map_apply hm hs, he, measure_empty]
  · simp

/-- No flat energy can lie below the value of the lowest level
at even one momentum. -/
theorem HasQuadraticMinimum.blochEnergyMeasure_absolutelyContinuous
    (h : HasQuadraticMinimum M E c₁ c₂)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (k : Fin D → ℝ) :
    (blochEnergyMeasure F).restrict (Iio (E k)) ≪ volume := by
  refine (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono ?_ le_rfl)).trans (hF.blochEnergyMeasure_absolutelyContinuous hM)
  exact fun z hz hf ↦ not_le_of_gt hz (h.least k _ (hf k)).2

/-- The integrated density of states at a simple quadratic
minimum, including all levels with their multiplicities. -/
theorem HasQuadraticMinimum.tendsto_blochEnergyMeasure_edge
    (h : HasQuadraticMinimum M E c₁ c₂)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (hp : ∀ k (n : Fin D → ℤ), M (fun i ↦ k i + 2 * Real.pi * n i) = M k) :
    Tendsto (fun r : ℝ ↦ (blochEnergyMeasure F).real (Iic (E 0 + r ^ 2)) / r ^ D)
      (𝓝[>] 0) (𝓝 (blochEdgeVolume E)) := by
  obtain ⟨i, hi, -⟩ := h.exists_bottom_level hF
  have hc : Continuous E := (funext hi : (fun k ↦ F k i) = E) ▸
    ((continuous_apply i).comp hF.continuous)
  have he (k : Fin D → ℝ) (n : Fin D → ℤ) :
      E (fun j ↦ k j + 2 * Real.pi * n j) = E k := by
    rw [← hi, ← hi k]
    apply congrFun (hF.eq_of_charpoly_eq _)
    apply congrArg Matrix.charpoly
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_intCast] using hp (fun j ↦ k j) n
  obtain ⟨ε, hε, hsub⟩ := h.exists_blochEnergyMeasure_eq hF
  refine (h.tendsto_blochLevelMeasure_edge hM hc.measurable he).congr' ?_
  have hl : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ ↦ r ^ 2) by fun_prop).continuousWithinAt.tendsto
      (s := Ioi (0 : ℝ)) (x := 0)
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with r hr
  rw [Measure.real_def, Measure.real_def,
    hsub _ measurableSet_Iic (Iic_subset_Iic.2 (add_le_add_right (le_of_lt hr) _))]

end LGT
