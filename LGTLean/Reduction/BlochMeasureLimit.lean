/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.MomentumSum
import LGTLean.Reduction.BlochReturn

/-!
# Convergence to the Bloch density of states

Convergence of each level along converging grid points gives the
limit for any bounded measurable test function continuous almost
everywhere with respect to the density of states. Only the sum
of the measures of the levels is needed in this hypothesis.
-/

open Filter MeasureTheory Real Set Topology

noncomputable section

namespace LGT

variable {D n : ℕ} {P : ℕ → ℕ} [∀ i, NeZero (P i)]

/-- The factor on the finite sum is the volume of a momentum
cell. Each level has total weight `(2π)^D`. -/
theorem tendsto_sum_blochEnergyMeasure (hP : Tendsto P atTop atTop)
    {A : ∀ i, (Fin D → Fin (P i)) → Fin n → ℝ} {F : (Fin D → ℝ) → Fin n → ℝ}
    (hF : Continuous F)
    (ht : ∀ (k : Fin D → ℝ) (p : ∀ i, Fin D → Fin (P i)),
      Tendsto (fun i ↦ gridMomentum (p i)) atTop (𝓝 k) →
        ∀ j, Tendsto (fun i ↦ A i (p i) j) atTop (𝓝 (F k j)))
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (hc : ∀ᵐ x ∂blochEnergyMeasure F, ContinuousAt f x) :
    Tendsto (fun i ↦ (2 * π / P i) ^ D * ∑ p, ∑ j, f (A i p j)) atTop
      (𝓝 (∫ x, f x ∂blochEnergyMeasure F)) := by
  let μ := fun j ↦ blochLevelMeasure (fun k ↦ F k j)
  have hi (j) : Integrable f (μ j) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  rw [blochEnergyMeasure, integral_finsetSum_measure (fun j _ ↦ hi j)]
  have hsum (i) : (2 * π / P i) ^ D * ∑ p, ∑ j, f (A i p j) =
      ∑ j, (2 * π / P i) ^ D * ∑ p, f (A i p j) := by
    rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [hsum]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  have hmeas : Measurable (fun k ↦ F k j) := ((continuous_apply j).comp hF).measurable
  unfold μ blochLevelMeasure
  rw [integral_map hmeas.aemeasurable hf.aestronglyMeasurable]
  refine tendsto_sum_gridMomentum hP (fun i p ↦ hb _) ?_
  have hle : μ j ≤ blochEnergyMeasure F := by
    exact Finset.single_le_sum (f := μ) (fun _ _ ↦ Measure.zero_le _) (Finset.mem_univ _)
  have hcont : ∀ᵐ x ∂μ j, ContinuousAt f x := hc.filter_mono (ae_mono hle)
  filter_upwards [ae_of_ae_map hmeas.aemeasurable hcont] with k hk
  exact fun p hp ↦ hk.tendsto.comp (ht k p hp j)

/-- A finite measure obtained from energy lists by testing against bounded
measurable functions whose discontinuity set is null for the limit. -/
def IsEnergyMeasureLimit {m : ℕ → ℕ} (w : ℕ → ℝ) (E : ∀ i, Fin (m i) → ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Prop :=
  ∀ {f : ℝ → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, ‖f x‖ ≤ C) →
    (∀ᵐ x ∂ν, ContinuousAt f x) →
      Tendsto (fun i ↦ w i * ∑ j, f (E i j)) atTop (𝓝 (∫ x, f x ∂ν))

/-- The window may contain atoms in its interior. -/
theorem IsEnergyMeasureLimit.count {m : ℕ → ℕ} {w : ℕ → ℝ} {E : ∀ i, Fin (m i) → ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] (h : IsEnergyMeasureLimit w E ν)
    {s : Set ℝ} (hs : MeasurableSet s) (h₀ : ν (frontier s) = 0) :
    Tendsto (fun i ↦ w i * {j | E i j ∈ s}.ncard) atTop (𝓝 (ν.real s)) := by
  classical
  have hc : ∀ᵐ x ∂ν, ContinuousAt (s.indicator (1 : ℝ → ℝ)) x := by
    have hne : ∀ᵐ x ∂ν, x ∉ frontier s := by simpa [ae_iff] using h₀
    filter_upwards [hne] with x hx
    by_cases hxs : x ∈ s
    · have hmem := mem_interior_iff_mem_nhds.1 ((mem_interior_iff_notMem_frontier hxs).2 hx)
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with y hy
      exact indicator_of_mem hy _
    · have hn : x ∉ frontier sᶜ := by rwa [frontier_compl]
      have hmem := mem_interior_iff_mem_nhds.1
        ((mem_interior_iff_notMem_frontier (show x ∈ sᶜ from hxs)).2 hn)
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with y hy
      exact indicator_of_notMem hy _
  have ht := h (measurable_one.indicator hs)
    (C := 1) (fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]) hc
  rw [integral_indicator_one hs] at ht
  refine ht.congr fun i ↦ ?_
  rw [← Set.fintypeCard_eq_ncard]
  simp [Set.indicator, Finset.sum_boole, Fintype.card_subtype]

end LGT
