/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralOrbitRate
import LGTLean.Net.ZeroEnergyWidth

/-!
# Orbits that stay near a space of finite dimension

Let `U_t = e^{-itH}` be a strongly continuous unitary group and `x` a vector with the spectral
measure `μ`, which enters through `⟪x, U_t x⟫ = ∫ e^{-ite} dμ(e)`.
`UnitaryFlow.orbitDimension x T ε` is the smallest dimension of a space that contains, for every
time `t ∈ [0, T]`, a vector within `ε` of `U_t x`.

Let `ε > 0`. If `μ(Fᶜ) ≤ ε²` for a finite set `F` of energies, then a space of dimension at most
`|F|`, spanned by the components of `x` at these energies, approximates the orbit within `ε` at all
times. Suppose conversely that `μ` is absolutely continuous outside a null set `F`. Then the
dimension grows sublinearly in `T` if and only if `μ(Fᶜ) ≤ ε²`. Hence, when `F` is finite, the
dimension either grows linearly or is bounded by `|F|`.

## Main results

* `ManyBody.UnitaryFlow.exists_span_of_finite_energies`: the space for a finite set of energies.
* `ManyBody.UnitaryFlow.tendsto_orbitDimension_zero_iff_of_restrict`: the criterion for sublinear
  growth.
* `ManyBody.UnitaryFlow.fixed_span_of_tendsto_orbitDimension_zero`: sublinear growth implies a
  bounded dimension.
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

/-- Let `μ` be the spectral measure of `x`, `ε ≥ 0`, and `F` a finite set of energies with
`μ(Fᶜ) ≤ ε²`. There is a subspace `S` of dimension at most `|F|` such that for every real `t` some
`z ∈ S` satisfies `‖U_t x - z‖ ≤ ε`. -/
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

/-- Let the spectral measure `μ` of `x` be absolutely continuous outside a measurable null set `F`,
and let `ε > 0`. Then `orbitDimension x T ε / T → 0` as `T → ∞` if and only if `μ(Fᶜ) ≤ ε²`. -/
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

/-- Let the spectral measure of `x` be absolutely continuous outside a finite set `F`, and let
`ε > 0`. If `orbitDimension x T ε / T → 0` as `T → ∞`, then a single subspace of dimension at most
`|F|` approximates `U_t x` within `ε` for all real `t`. -/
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
