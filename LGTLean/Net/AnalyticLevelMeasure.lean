/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticLevels
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measures of roots of analytic equations

Let `F(k)` be any measurable choice of a root of `P(k,z) = 0`,
where `P` is real analytic in the line parameter and the energy
on each line in momentum space. The pushforward of momentum
volume is absolutely continuous away from energies which are
roots at every momentum.

For each fixed `q`, first exclude the roots at `q`. On the line
`q + t k` one can now use `volume_fst_image_analytic_zero`.
Fubini's theorem and the change of variables `k ↦ q + t k`
give the conclusion. A countable family of choices of `q` suffices.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace LGT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure]

/-- A measurable set in a finite dimensional space is null if it
is null on every line through some fixed point. -/
theorem measure_zero_of_lines (q : X) {A : Set X} (hm : MeasurableSet A)
    (h : ∀ k : X, volume ((fun t : ℝ ↦ q + t • k) ⁻¹' A) = 0) : μ A = 0 := by
  let T := (fun p : X × ℝ ↦ q + p.2 • p.1) ⁻¹' A
  have ht : MeasurableSet T :=
    (measurable_const.add (measurable_snd.smul measurable_fst)) hm
  have hv : (μ.prod volume) T = 0 :=
    Measure.measure_prod_null_of_ae_null ht (Eventually.of_forall h)
  have hw : (volume.prod μ) (Prod.swap ⁻¹' T) = 0 := by
    rwa [Measure.measurePreserving_swap.measure_preimage ht.nullMeasurableSet]
  have h₀ : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t, hne, hnull⟩ := (h₀.and (Measure.measure_ae_null_of_prod_null hw)).exists
  change μ ((fun k : X ↦ t • k) ⁻¹' ((fun k ↦ q + k) ⁻¹' A)) = 0 at hnull
  rw [Measure.addHaar_preimage_smul μ hne, measure_preimage_add] at hnull
  exact (mul_eq_zero.1 hnull).resolve_left (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : X → ℝ → E} {F : X → ℝ}

/-- The preimage of a null set of energies is null if each energy
is absent from the equation at some momentum. No regularity of
the chosen root beyond measurability is required. -/
theorem measure_preimage_analytic_level
    (ha : ∀ q k : X, ∀ p : ℝ × ℝ, AnalyticAt ℝ (fun u : ℝ × ℝ ↦ P (q + u.1 • k) u.2) p)
    (hm : Measurable F) (hr : ∀ k, P k (F k) = 0)
    {s : Set ℝ} (hs : MeasurableSet s) (h₀ : volume s = 0)
    (hn : ∀ z ∈ s, ∃ q, P q z ≠ 0) :
    μ (F ⁻¹' s) = 0 := by
  let U (q : X) := {z | P q z ≠ 0}
  have hu (q : X) : IsOpen (U q) := by
    refine isOpen_ne_fun (f := P q) (g := fun _ ↦ 0) ?_ continuous_const
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    have h := (ha q 0 (0, z)).continuousAt.comp
      (f := fun u : ℝ ↦ (0, u)) (x := z) (continuousAt_const.prodMk continuousAt_id)
    simpa [Function.comp_def] using h
  obtain ⟨T, hc, he⟩ := TopologicalSpace.isOpen_iUnion_countable U hu
  have hi : s ⊆ ⋃ q ∈ T, U q := by
    rw [he]
    exact fun z hz ↦ mem_iUnion.2 (hn z hz)
  have hj : F ⁻¹' s ⊆ ⋃ q ∈ T, F ⁻¹' (s ∩ U q) := by
    intro k hk
    obtain ⟨q, hq, huq⟩ := mem_iUnion₂.1 (hi hk)
    exact mem_iUnion₂.2 ⟨q, hq, hk, huq⟩
  refine measure_mono_null hj ((measure_biUnion_null_iff hc).2 fun q _ ↦
    measure_zero_of_lines q (hm (hs.inter (hu q).measurableSet)) fun k ↦ ?_)
  have hv := volume_fst_image_analytic_zero (ha q k)
    (measure_mono_null (inter_subset_left (t := U q)) h₀)
    (fun z hz ↦ ⟨0, by simpa [U] using hz.2⟩)
  refine measure_mono_null (fun t ht ↦ ?_) hv
  exact ⟨(t, F (q + t • k)), ⟨ht, hr _⟩, rfl⟩

/-- The measure of a measurable root on a momentum region `W` is
absolutely continuous on any Borel set of energies `B` which
contains no root common to all momenta. -/
theorem absolutelyContinuous_analytic_level
    (ha : ∀ q k : X, ∀ p : ℝ × ℝ, AnalyticAt ℝ (fun u : ℝ × ℝ ↦ P (q + u.1 • k) u.2) p)
    (hm : Measurable F) (hr : ∀ k, P k (F k) = 0)
    (W : Set X) {B : Set ℝ} (hb : MeasurableSet B) (hn : ∀ z ∈ B, ∃ q, P q z ≠ 0) :
    (Measure.map F (μ.restrict W)).restrict B ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h₀ ↦ ?_
  rw [Measure.restrict_apply hs, Measure.map_apply hm (hs.inter hb)]
  exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq
    (measure_preimage_analytic_level ha hm hr (hs.inter hb)
      (measure_mono_null inter_subset_left h₀) (fun z hz ↦ hn z hz.2)))

end LGT
