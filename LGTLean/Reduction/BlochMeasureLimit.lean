/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.MomentumSum
import LGTLean.Reduction.BlochReturn

/-!
# Convergence of the energies on growing tori to the density of states

Let `P i → ∞`, let `A i p j` be the level `j` at the momentum `gridMomentum p = 2π p / P i` of the
torus of period `P i`, and let `F : ℝ^D → ℝⁿ` be continuous with `A i (p i) j → F k j` whenever
`gridMomentum (p i) → k`. Let `ν = blochEnergyMeasure F` be the sum over the levels of the images of
the Lebesgue measure on `[0, 2π]^D`. For every bounded measurable `f` that is continuous `ν`-almost
everywhere,

    (2π / P i)^D ∑_p ∑_j f (A i p j) → ∫ f dν.

The condition on `f` concerns only the sum of the measures of the levels. The file also defines this
type of convergence for arbitrary weighted lists of numbers and deduces the convergence of the
numbers of entries in a set whose boundary is null.

## Main definitions

* `LGT.IsEnergyMeasureLimit`.

## Main results

* `LGT.tendsto_sum_blochEnergyMeasure`, `LGT.IsEnergyMeasureLimit.count`.
-/

open Filter MeasureTheory Real Set Topology

noncomputable section

namespace LGT

variable {D n : ℕ} {P : ℕ → ℕ} [∀ i, NeZero (P i)]

/-- **Convergence to the density of states.** If the levels on the tori of period `P i → ∞` converge
to the continuous levels `F` along converging momenta, then `(2π / P i)^D ∑_p ∑_j f (A i p j)`
converges to the integral of `f` over `blochEnergyMeasure F`, for every bounded measurable `f` that
is continuous almost everywhere for this measure. -/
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

/-- The lists `E i` with the weights `w i` converge to the finite measure `ν`:
`w i ∑_j f (E i j) → ∫ f dν` for every bounded measurable `f` that is continuous `ν`-almost
everywhere. -/
def IsEnergyMeasureLimit {m : ℕ → ℕ} (w : ℕ → ℝ) (E : ∀ i, Fin (m i) → ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Prop :=
  ∀ {f : ℝ → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, ‖f x‖ ≤ C) →
    (∀ᵐ x ∂ν, ContinuousAt f x) →
      Tendsto (fun i ↦ w i * ∑ j, f (E i j)) atTop (𝓝 (∫ x, f x ∂ν))

/-- If the boundary of the measurable set `s` is null for `ν`, the weighted number of entries in `s`
converges to `ν s`. The set may contain atoms of `ν` in its interior. -/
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
