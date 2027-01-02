/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.GroupLabels
import LGTLean.Net.FiniteGain
import LGTLean.Net.LabelConvergence
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The labels of a compact group and its elements

For a system of labels of a compact group (`LGT.CompactGroup.Labels`) let `toGroup x` be the law of
the elements with the label `x`, and `toLabels g` the law of the labels of `g`. Their means are the
Haar measure and the uniform measure on the labels (`LGT.CompactGroup.Labels.bind_toGroup`,
`LGT.CompactGroup.Labels.bind_toLabels`).

`LGT.CompactGroup.exists_fine_labels`: **a compact group with a countable base has a sequence of
systems of labels for which the mean of every open condition converges from below.**
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

namespace Labels

variable {μ : Measure G} (Y : Labels μ)

instance : MeasurableSpace Y.X := ⊤

instance : DiscreteMeasurableSpace Y.X := ⟨fun _ ↦ trivial⟩

instance : Nonempty Y.X := ⟨Y.one⟩

/-- The law of the elements with a label. -/
def toGroup (x : Y.X) : Measure G := μ.withDensity (Y.ρ x)

instance (x : Y.X) : IsProbabilityMeasure (Y.toGroup x) := ⟨by
  rw [toGroup, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, Y.lintegral]⟩

omit [TopologicalSpace
  G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem ae_toGroup (x : Y.X) : ∀ᵐ g ∂Y.toGroup x, g ∈ Y.s x :=
  (ae_withDensity_iff (Y.measurable x)).2 (.of_forall fun g ↦ Y.mem x g)

omit [TopologicalSpace
  G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem bind_toGroup : (uniform Y.X).bind Y.toGroup = μ := by
  refine Measure.ext fun S hS ↦ ?_
  have hq : (Fintype.card Y.X : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Measure.bind_apply hS Measurable.of_discrete.aemeasurable, lintegral_uniform]
  simp only [toGroup, withDensity_apply _ hS]
  rw [← lintegral_finsetSum _ fun x _ ↦ Y.measurable x, lintegral_congr fun g ↦ Y.sum g,
    lintegral_const, Measure.restrict_apply_univ, ← mul_assoc,
    ENNReal.inv_mul_cancel hq (ENNReal.natCast_ne_top _), one_mul]

/-- The law of the labels of an element. -/
def toLabels (g : G) : Measure Y.X :=
  ∑ x, ((Fintype.card Y.X : ℝ≥0∞)⁻¹ * Y.ρ x g) • Measure.dirac x

omit [TopologicalSpace
  G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem toLabels_apply (g : G) (S : Set Y.X) : Y.toLabels g S =
    ∑ x, (Fintype.card Y.X : ℝ≥0∞)⁻¹ * Y.ρ x g * S.indicator 1 x := by
  simp only [toLabels, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet S)]

instance (g : G) : IsProbabilityMeasure (Y.toLabels g) := ⟨by
  have hq : (Fintype.card Y.X : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [toLabels_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← mul_sum, Y.sum, ENNReal.inv_mul_cancel hq (ENNReal.natCast_ne_top _)]⟩

theorem measurable_toLabels : Measurable Y.toLabels := by
  refine Measure.measurable_of_measurable_coe _ fun S _ ↦ ?_
  simp only [toLabels_apply]
  exact Finset.measurable_sum _ fun x _ ↦ ((Y.measurable x).const_mul _).mul_const _

theorem ae_toLabels (g : G) : ∀ᵐ x ∂Y.toLabels g, g ∈ Y.s x := by
  rw [ae_iff, toLabels_apply]
  refine sum_eq_zero fun x _ ↦ ?_
  by_cases h : Y.ρ x g = 0
  · rw [h, mul_zero, zero_mul]
  · have h1 : x ∉ {a | g ∉ Y.s a} := fun h' ↦ absurd (Y.mem x g h) h'
    rw [Set.indicator_of_notMem h1, mul_zero]

theorem bind_toLabels : μ.bind Y.toLabels = uniform Y.X := by
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.bind_apply hS Y.measurable_toLabels.aemeasurable]
  simp only [toLabels_apply]
  rw [lintegral_finsetSum _ fun x _ ↦ ((Y.measurable x).const_mul _).mul_const _,
    ← lintegral_indicator_one hS, lintegral_uniform, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [lintegral_mul_const _ ((Y.measurable x).const_mul _), lintegral_const_mul _ (Y.measurable x),
    Y.lintegral, mul_one]

end Labels

/-- A set with the properties of a ball around one. -/
structure IsBall (B : Set G) : Prop where
  isOpen : IsOpen B
  one_mem : 1 ∈ B
  conj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B
  inv : ∀ g ∈ B, g⁻¹ ∈ B

/-- The label `one` is near to one. -/
structure Labels.IsNear {μ : Measure G} (Y : Labels μ) (B : Set G) : Prop where
  flat : ∀ g₁ ∈ Y.s Y.one, ∀ g₂ ∈ Y.s Y.one, ∀ g₃ ∈ Y.s Y.one, ∀ g₄ ∈ Y.s Y.one,
    g₁ * g₂ * g₃⁻¹ * g₄⁻¹ ∈ B
  aligned : ∀ g ∈ Y.s Y.one, ∀ h ∈ Y.s Y.one, ∀ k ∈ Y.s Y.one, g * k * h⁻¹ ∈ B

/-- **The labels become fine**: the means of open conditions converge from below. -/
def IsFine {μ : Measure G} (Y : ℕ → Labels μ) : Prop :=
  ∀ {I : Type} [Fintype I] {F : (I → G) → ℝ≥0∞}, Measurable F →
    ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞ → ∀ {r : ℕ} (u : Fin r → I)
    {A : Set (Fin r → G)}, IsOpen A → ∀ {ε : ℝ≥0∞}, ε ≠ 0 → ∀ᶠ k in atTop,
      ∫⁻ U in {U | U ∘ u ∈ A}, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≤
        ∫⁻ x in {x | ∀ v : Fin r → G, (∀ i, v i ∈ (Y k).s (x (u i))) → v ∈ A},
          condRoot (Y k).toGroup F x ^ 2 ∂(Measure.pi fun _ ↦ uniform (Y k).X) + ε

/-- **Labels for which the means of open conditions converge.** -/
theorem exists_fine_labels (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {B : Set G} (hB : IsBall B) :
    ∃ Y : ℕ → Labels μ, (∀ k, (Y k).IsNear B) ∧ IsFine Y := by
  classical
  obtain ⟨V, hVo, hV1, hVi, hV⟩ := exists_symm_nhds (hB.isOpen.mem_nhds hB.one_mem)
  let : PseudoMetricSpace G := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ by positivity
  choose Y hY hYs using fun k : ℕ ↦ exists_labels μ (O := fun g ↦ Metric.ball g (1 / (k + 1)))
    (fun g ↦ Metric.isOpen_ball) (fun g ↦ Metric.mem_ball_self (hpos k)) (hVo.mem_nhds hV1) (hpos k)
  refine ⟨Y, fun k ↦ ⟨fun g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ ↦ hV _ (hY k h₁) _ (hY k h₂) _ (hVi _ (hY k h₃))
    _ (hVi _ (hY k h₄)), fun g h₁ h h₂ m h₃ ↦ ?_⟩, fun {I _ F} hF hN r u A hA ε hε ↦ ?_⟩
  · simpa using hV _ (hY k h₁) _ (hY k h₃) _ (hVi _ (hY k h₂)) 1 hV1
  · obtain ⟨δ₀, hδ₀, H⟩ := exists_setLIntegral_le hF hN u hA hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (ge_mem_nhds hδ₀)] with k hk
    refine H _ (hpos k) hk (Y k).X (uniform (Y k).X) (Y k).toGroup (Y k).bind_toGroup (Y k).s
      (Y k).ae_toGroup ?_
    have hq : (0 : ℝ) < Fintype.card (Y k).X := Nat.cast_pos.2 Fintype.card_pos
    rw [uniform_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hq, mul_comm]
    exact hYs k

end LGT.CompactGroup

end
