/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralOrbitRate
import LGTLean.Net.ZeroEnergyWidth

/-!
# When finitely many levels suffice

If the mass outside a finite set of energies is at most the squared
tolerance, one vector for each of those levels suffices for all times.
If the law is absolutely continuous outside a finite set, this gives the
bounded alternative in a dichotomy between bounded and linear growth.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem energyPart_finset (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Finset ℝ) (t : ℝ) :
    energyPart μ s.measurableSet t =
      ∑ e ∈ s, energyPhase t e • energyPart μ (measurableSet_singleton e) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hd : Disjoint {e} (s : Set ℝ) := Set.disjoint_singleton_left.mpr he
    have hu : energyPart μ (measurableSet_singleton e) t =
        energyPhase t e • energyPart μ (measurableSet_singleton e) 0 := by
      apply Lp.ext
      refine (coe_energyPart μ _ _).trans (EventuallyEq.symm ?_)
      apply (Lp.coeFn_smul _ _).trans
      filter_upwards [coe_energyPart μ (measurableSet_singleton e) 0] with x hx
      by_cases h : x = e
      · subst x
        simp [hx, energyPhase]
      · simp [hx, h]
    rw [Finset.sum_insert he, ← ih, ← hu]
    simpa only [Finset.coe_insert, singleton_union] using
      energyPart_union μ (measurableSet_singleton e) s.measurableSet hd t

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {U : UnitaryFlow K} {x : K} {ε : ℝ} {F : Set ℝ}

/-- The approximating space can be fixed for all real times, and has
dimension at most the number of retained energies. -/
theorem exists_span_of_finite_energies
    (hx : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t)) (hε : 0 ≤ ε)
    (hf : F.Finite) (he : μ.real Fᶜ ≤ ε ^ 2) :
    ∃ S : Submodule ℂ K, FiniteDimensional ℂ S ∧ Module.finrank ℂ S ≤ F.ncard ∧
      ∀ t : ℝ, ∃ z ∈ S, ‖U t x - z‖ ≤ ε := by
  classical
  have hg (s t : ℝ) : ⟪U s x, U t x⟫_ℂ = charFun μ (s - t) := by
    rw [U.inner_apply_left, ← U.map_add, hx]
    congr 1
    ring
  obtain ⟨V, hV, hVy⟩ := exists_orbit_contraction (le_refl μ)
    (inner_energyWave μ) (v := fun t ↦ U t x) hg
  let f (e : ℝ) := V (energyPart μ (measurableSet_singleton e) 0)
  let s := hf.toFinset.image f
  let S := Submodule.span ℂ (s : Set K)
  refine ⟨S, inferInstance, ?_, fun t ↦ ⟨V (energyPart μ hf.measurableSet t), ?_, ?_⟩⟩
  · rw [Set.ncard_eq_toFinset_card _ hf]
    exact (finrank_span_finset_le_card s).trans Finset.card_image_le
  · have h := energyPart_finset μ hf.toFinset t
    simp only [hf.coe_toFinset] at h
    rw [h, map_sum]
    refine S.sum_mem fun i hi ↦ ?_
    rw [map_smul]
    exact S.smul_mem _ (Submodule.subset_span (Finset.mem_image_of_mem f hi))
  · rw [← hVy, ← map_sub]
    apply (V.le_opNorm _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hV).trans
    nlinarith [norm_sq_sub_energyPart μ hf.measurableSet t]

/-- For a law that is absolutely continuous away from a null set, the
critical squared error for sublinear growth equals the mass outside it. -/
theorem tendsto_orbitDimension_zero_iff_of_restrict
    (hx : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t)) (hε : 0 < ε)
    (hf : MeasurableSet F) (h₀ : volume F = 0) (ha : μ.restrict Fᶜ ≪ volume) :
    Tendsto (fun T : ℝ ↦ (U.orbitDimension x T ε : ℝ) / T) atTop (𝓝 0) ↔
      μ.real Fᶜ ≤ ε ^ 2 := by
  rw [← energyWidth_eq_zero_iff_of_restrict (by positivity) hf h₀ ha]
  have ht := tendsto_orbitDimension_of_energyLaw hx hε
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [h] using ht⟩
  have he := tendsto_nhds_unique ht h
  exact (div_eq_zero_iff.mp he).resolve_right (by positivity)

/-- If there are only finitely many exceptional energies, sublinear growth
already gives a uniform bound at every horizon, including at the threshold. -/
theorem fixed_span_of_tendsto_orbitDimension_zero
    (hx : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t)) (hε : 0 < ε)
    (hf : F.Finite) (ha : μ.restrict Fᶜ ≪ volume)
    (h : Tendsto (fun T : ℝ ↦ (U.orbitDimension x T ε : ℝ) / T) atTop (𝓝 0)) :
    ∃ S : Submodule ℂ K, FiniteDimensional ℂ S ∧ Module.finrank ℂ S ≤ F.ncard ∧
      ∀ t : ℝ, ∃ z ∈ S, ‖U t x - z‖ ≤ ε :=
  exists_span_of_finite_energies hx hε.le hf
    ((tendsto_orbitDimension_zero_iff_of_restrict hx hε hf.measurableSet
      (hf.measure_zero _) ha).mp h)

end ManyBody.UnitaryFlow
