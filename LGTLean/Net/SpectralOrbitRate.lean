/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EnergyGrid
import LGTLean.Net.EnergyPart
import LGTLean.Net.OrbitWidth

/-!
# Exact rate for representing a time orbit by one subspace

At any fixed positive error, the dimension per unit time is the least
total energy width at loss equal to the squared error, divided by `2π`.
The result holds for every finite spectral law. For the upper bound we
choose finitely many disjoint cells, approximate the part on each cell by
a bounded interval of its own grid samples, and add the resulting spaces.
The lower bound holds already at each finite horizon.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

theorem measurableSet_energyGrid (s : Finset ℤ) (w : ℝ) :
    MeasurableSet (⋃ i ∈ s, energyCell w i) :=
  MeasurableSet.biUnion s.countable_toSet fun i _ ↦ measurableSet_energyCell w i

/-- On a finite collection of disjoint cells, the upper bound depends on
their total length. The intervening gaps contribute no term linear in `T`. -/
theorem exists_span_of_energyGrid (μ : Measure ℝ) [IsFiniteMeasure μ]
    (s : Finset ℤ) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T → ∃ S : Submodule ℂ (Lp ℂ 2 μ),
      FiniteDimensional ℂ S ∧ (Module.finrank ℂ S : ℝ) ≤ T * (s.card * w / (2 * π)) + C ∧
        ∀ t ∈ Icc 0 T, ∃ z ∈ S, ‖energyPart μ (measurableSet_energyGrid s w) t - z‖ < ε := by
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨0, fun T _ ↦ ⟨⊥, inferInstance, by simp, fun t _ ↦ ⟨0, Submodule.zero_mem _, ?_⟩⟩⟩
    simpa using hε
  | @insert i s hi ih =>
    let A := ⋃ j ∈ s, energyCell w j
    have ha := measurableSet_energyGrid s w
    have hb := measurableSet_energyCell w i
    have hd : Disjoint (energyCell w i) A :=
      disjoint_iUnion₂_right.mpr fun j hj ↦ energyCell_pairwiseDisjoint hw
        (by rintro rfl; exact hi hj)
    have he (t : ℝ) :
        energyPart μ (measurableSet_energyGrid (insert i s) w) t =
        energyPart μ hb t + energyPart μ ha t := by
      simp only [Finset.set_biUnion_insert]
      exact energyPart_union μ hb ha hd t
    obtain ⟨c, hc⟩ := ih (half_pos hε)
    obtain ⟨d, hg⟩ := exists_span_of_ae_interval (a := i * w) hw (ae_restrict_mem hb)
      (inner_energyPart μ hb) (half_pos hε)
    refine ⟨c + d, fun T hT ↦ ?_⟩
    obtain ⟨S, hS, hdim, h⟩ := hc T hT
    obtain ⟨V, hV, hdim', h'⟩ := hg T hT
    refine ⟨V ⊔ S, inferInstance, ?_, fun t ht ↦ ?_⟩
    · apply (Nat.cast_le.mpr (V.finrank_add_le_finrank_add_finrank S)).trans
      rw [Nat.cast_add, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact (add_le_add hdim' hdim).trans_eq (by ring)
    · obtain ⟨y, hy, hey⟩ := h' t ht
      obtain ⟨z, hz, hez⟩ := h t ht
      refine ⟨y + z, Submodule.mem_sup.mpr ⟨y, hy, z, hz, rfl⟩, ?_⟩
      rw [he, add_sub_add_comm]
      exact (norm_add_le _ _).trans_lt ((add_lt_add hey hez).trans_eq (add_halves ε))

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {U : UnitaryFlow K} {x : K} {ε r : ℝ}

/-- Any length strictly above the width gives an upper estimate with an
additive constant independent of the observation time. -/
theorem orbitDimension_upper_of_energyWidth
    (hx : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t)) (hε : 0 < ε)
    (hr : energyWidth μ (ε ^ 2) < r) :
    ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T →
      (U.orbitDimension x T ε : ℝ) ≤ T * (r / (2 * π)) + C := by
  obtain ⟨s, w, hw, hsw, hA⟩ := exists_energyGrid (by positivity) hr
  let A := ⋃ i ∈ s, energyCell w i
  have ha := measurableSet_energyGrid s w
  have hδ : √(μ.real Aᶜ) < ε := (Real.sqrt_lt' hε).mpr hA
  have hg (s t : ℝ) : ⟪U s x, U t x⟫_ℂ = charFun μ (s - t) := by
    rw [U.inner_apply_left, ← U.map_add, hx]
    congr 1
    ring
  obtain ⟨V, hV, hVy⟩ := exists_orbit_contraction (le_refl μ)
    (inner_energyWave μ) (v := fun t ↦ U t x) hg
  obtain ⟨C, hC⟩ := exists_span_of_energyGrid μ s hw (sub_pos.mpr hδ)
  refine ⟨C, fun T hT ↦ ?_⟩
  obtain ⟨S, hS, hdim, h⟩ := hC T hT
  have hv : U.ApproximatesOrbit x T ε (S.map V.toLinearMap) := by
    intro t ht
    obtain ⟨z, hz, he⟩ := h t ht
    refine ⟨V z, ⟨z, hz, rfl⟩, ?_⟩
    rw [← hVy, ← map_sub]
    apply (V.le_opNorm _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hV).trans
    rw [← sub_add_sub_cancel (energyWave μ t) (energyPart μ ha t) z]
    apply (norm_add_le _ _).trans
    have heq : ‖energyWave μ t - energyPart μ ha t‖ = √(μ.real Aᶜ) := by
      rw [← norm_sq_sub_energyPart μ ha t, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact (lt_sub_iff_add_lt'.mp he).le
  apply (Nat.cast_le.mpr (hv.dimension_le.trans (Submodule.finrank_map_le _ _))).trans
  apply hdim.trans
  gcongr

/-- **Exact limiting orbit dimension for an arbitrary finite spectral law.**
The loss parameter is the square of the Hilbert norm error. The subspace
can be chosen anew at each horizon but must work at all times in it. -/
theorem tendsto_orbitDimension_of_energyLaw
    (hx : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t)) (hε : 0 < ε) :
    Tendsto (fun T : ℝ ↦ (U.orbitDimension x T ε : ℝ) / T) atTop
      (𝓝 (energyWidth μ (ε ^ 2) / (2 * π))) := by
  have hp : 0 < 2 * π := by positivity
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    apply hb.trans_le
    rw [div_le_div_iff₀ hp hT, mul_comm, mul_comm _ (2 * π)]
    exact orbitDimension_lower_of_energyWidth hx hε hT.le
  · obtain ⟨r, hr, hr'⟩ := exists_between ((div_lt_iff₀ hp).mp hb)
    obtain ⟨C, hC⟩ := orbitDimension_upper_of_energyWidth hx hε hr
    have hrb : r / (2 * π) < b := (div_lt_iff₀ hp).mpr hr'
    have hlim : Tendsto (fun T : ℝ ↦ C / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds
      (sub_pos.mpr hrb))] with T hT h
    apply (div_le_div_of_nonneg_right (hC T hT.le) hT.le).trans_lt
    rw [add_div, mul_div_cancel_left₀ _ hT.ne']
    linarith

end ManyBody.UnitaryFlow
