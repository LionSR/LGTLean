/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.ClassDensity
import LGTLean.Models.PureGauge.LabelKernels
import LGTLean.Net.DensityConvergence

/-!
# The kernel of a class density for finitely many labels

Let `ν` be a probability density on a compact group that is invariant under conjugation and
inversion (`LGT.CompactGroup.IsClassDensity`), and let `X` be a system of labels
(`LGT.CompactGroup.Labels`). The mean of `ν(h g⁻¹)` over the elements `g` with the label `x` and `h`
with the label `y` is a matrix `K̃(x, y)` (`LGT.CompactGroup.Labels.density`), and
`K = K̃ / |X|` (`LGT.CompactGroup.Labels.kernel`) is a stochastic matrix.

* `LGT.CompactGroup.Labels.kernel_symm`, `LGT.CompactGroup.Labels.kernel_nonneg`,
  `LGT.CompactGroup.Labels.sum_kernel`, `LGT.CompactGroup.Labels.kernel_le`,
  `LGT.CompactGroup.Labels.kernel_rev`: **`K` is symmetric and stochastic, its entries are at most
  `C / |X|` if `ν ≤ C`, and it does not change if both labels are inverted.**
* `LGT.CompactGroup.toReal_densityGain`: the gain with `K̃` as a sum with `K`.
* `LGT.CompactGroup.exists_density_fine_labels`: **there is a sequence of systems of labels for
  which the gains converge from below**, for all bounded densities, and the means of the open
  conditions as well.
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

namespace Labels

variable {μ : Measure G} (Y : Labels μ) {ν : G → ℝ≥0∞}

/-- **The elements and the labels are coupled.** -/
theorem isCoupled : IsCoupled (uniform Y.X) μ Y.toGroup Y.toLabels where
  measurable := .of_discrete
  measurable' := Y.measurable_toLabels
  swap s s' hs hs' := by
    classical
    rw [← lintegral_indicator hs, lintegral_uniform]
    simp only [toLabels_apply]
    rw [lintegral_finsetSum _ fun x _ ↦ ((Y.measurable x).const_mul _).mul_const _, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [lintegral_mul_const _ ((Y.measurable x).const_mul _),
      lintegral_const_mul _ (Y.measurable x)]
    by_cases hx : x ∈ s
    · simp [hx, toGroup, withDensity_apply _ hs']
    · simp [hx]

/-- The mean of the density between two labels. -/
def density (ν : G → ℝ≥0∞) : Y.X → Y.X → ℝ≥0∞ := liftDensity Y.toGroup (moveDensity ν)

/-- **The stochastic matrix of the labels** for a density. -/
def kernel (ν : G → ℝ≥0∞) (x y : Y.X) : ℝ := (Fintype.card Y.X : ℝ)⁻¹ * (Y.density ν x y).toReal

omit [TopologicalSpace
  G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem kernel_nonneg (x y : Y.X) : 0 ≤ Y.kernel ν x y := by unfold kernel; positivity

omit [TopologicalSpace
  G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem density_le {C : ℝ≥0∞} (hC : ∀ g, ν g ≤ C) (x y : Y.X) : Y.density ν x y ≤ C :=
  liftDensity_le (fun _ _ ↦ hC _) x y

omit [TopologicalSpace
  G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- **The entries are small.** -/
theorem kernel_le {C : ℝ≥0∞} (hCt : C ≠ ∞) (hC : ∀ g, ν g ≤ C) (x y : Y.X) :
    Y.kernel ν x y ≤ C.toReal / Fintype.card Y.X := by
  rw [kernel, inv_mul_eq_div]
  gcongr
  exact Y.density_le hC x y

omit [SecondCountableTopology G] in
/-- The law of the elements with the inverse label. -/
theorem lintegral_toGroup_rev [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (x : Y.X)
    {u : G → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ g, u g ∂Y.toGroup (Y.rev x) = ∫⁻ g, u g⁻¹ ∂Y.toGroup x := by
  have hu' : Measurable fun g ↦ u g⁻¹ := hu.comp measurable_inv
  rw [toGroup, toGroup, lintegral_withDensity_eq_lintegral_mul _ (Y.measurable _) hu,
    lintegral_withDensity_eq_lintegral_mul _ (Y.measurable _) hu',
    ← (Measure.measurePreserving_inv μ).lintegral_comp ((Y.measurable _).mul hu)]
  refine lintegral_congr fun g ↦ ?_
  simp [Y.density_rev]

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem isDensity (h : IsClassDensity μ ν) : IsDensity (uniform Y.X) (Y.density ν) :=
  h.isDensity.lift .of_discrete Y.bind_toGroup

/-- **The matrix is symmetric.** -/
theorem kernel_symm (h : IsClassDensity μ ν) (x y : Y.X) : Y.kernel ν x y = Y.kernel ν y x := by
  rw [kernel, kernel, (Y.isDensity h).symm]

theorem density_ne_top (h : IsClassDensity μ ν) (x y : Y.X) : Y.density ν x y ≠ ∞ := fun hx ↦ by
  have h1 := (Y.isDensity h).lintegral x
  have hq : (Fintype.card Y.X : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  rw [lintegral_uniform, ENNReal.sum_eq_top.2 ⟨y, mem_univ _, hx⟩, ENNReal.mul_top hq] at h1
  exact ENNReal.top_ne_one h1

/-- **The sums of the rows are one.** -/
theorem sum_kernel (h : IsClassDensity μ ν) (x : Y.X) : ∑ y, Y.kernel ν x y = 1 := by
  have h1 := (Y.isDensity h).lintegral x
  rw [lintegral_uniform] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun y _ ↦ Y.density_ne_top h x y, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_one] at h2
  simpa only [kernel, ← mul_sum] using h2

/-- The density between the inverse labels. -/
theorem density_rev_rev (h : IsClassDensity μ ν) (x y : Y.X) :
    Y.density ν (Y.rev x) (Y.rev y) = Y.density ν x y := by
  have hm : Measurable (uncurry (moveDensity ν)) := h.isDensity.measurable
  have h1 : Measurable fun g ↦ ∫⁻ k, moveDensity ν g k ∂Y.toGroup (Y.rev y) :=
    hm.lintegral_prod_right'
  rw [density, liftDensity, Y.lintegral_toGroup_rev x h1]
  refine lintegral_congr fun g ↦ ?_
  have h2 : Measurable (moveDensity ν g⁻¹) := hm.comp measurable_prodMk_left
  rw [Y.lintegral_toGroup_rev y h2]
  refine lintegral_congr fun k ↦ ?_
  rw [moveDensity, moveDensity, ← h.inv, ← h.conj g]
  congr 1
  group

/-- **The matrix does not change if both labels are inverted.** -/
theorem kernel_rev (h : IsClassDensity μ ν) (x y : Y.X) :
    Y.kernel ν (Y.rev x) (Y.rev y) = Y.kernel ν x y := by
  rw [kernel, kernel, Y.density_rev_rev h]

end Labels

/-- **The gain as a sum**, for a function of finitely many values. -/
theorem toReal_densityGain {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {f : (I → X) → ℝ} (hf : ∀ x, 0 ≤ f x)
    {w : X → X → ℝ≥0∞} (hw : ∀ x y, w x y ≠ ∞) (i : I) :
    (densityGain (uniform X) w i fun x ↦ ENNReal.ofReal (f x)).toReal = configWeight I X *
      ∑ x, f x * ∑ t, (Fintype.card X : ℝ)⁻¹ * (w (x i) t).toReal * f (update x i t) := by
  have hq : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have h0 : ∀ x t, 0 ≤ (Fintype.card X : ℝ)⁻¹ * (w (x i) t).toReal * f (update x i t) := fun x t ↦
    mul_nonneg (by positivity) (hf _)
  rw [← toReal_lintegral_pi fun x ↦ mul_nonneg (hf x) (sum_nonneg fun t _ ↦ h0 x t), densityGain]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_uniform, ENNReal.ofReal_mul (hf x), ENNReal.ofReal_sum_of_nonneg fun t _ ↦ h0 x t,
    mul_sum, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hq, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (hw _ _)]
  ring

/-- **The labels become fine for a density**: the gains converge from below. -/
def IsDensityFine {μ : Measure G} (Y : ℕ → Labels μ) (ν : G → ℝ≥0∞) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {F : (I → G) → ℝ≥0∞}, Measurable F →
    ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞ → ∀ {ε : ℝ≥0∞}, ε ≠ 0 → ∀ᶠ k in atTop, ∀ i,
      densityGain μ (moveDensity ν) i F ≤
        densityGain (uniform (Y k).X) ((Y k).density ν) i (condRoot (Y k).toGroup F) + ε

/-- **Labels for which the gains of all bounded densities converge**, and the means of the open
conditions. -/
theorem exists_density_fine_labels (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {B : Set G} (hB : IsBall B) :
    ∃ Y : ℕ → Labels μ, (∀ k, (Y k).IsNear B) ∧ IsFine Y ∧
      ∀ (ν : G → ℝ≥0∞) (C : ℝ≥0∞), Measurable ν → C ≠ ∞ → (∀ g, ν g ≤ C) → IsDensityFine Y ν := by
  classical
  obtain ⟨V, hVo, hV1, hVi, hV⟩ := exists_symm_nhds (hB.isOpen.mem_nhds hB.one_mem)
  let : PseudoMetricSpace G := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ by positivity
  choose Y hY hYs using fun k : ℕ ↦ exists_labels μ (O := fun g ↦ Metric.ball g (1 / (k + 1)))
    (fun g ↦ Metric.isOpen_ball) (fun g ↦ Metric.mem_ball_self (hpos k)) (hVo.mem_nhds hV1) (hpos k)
  have hmesh : ∀ k, uniform (Y k).X {x | ¬ ∃ y, (Y k).s x ⊆ Metric.ball y (1 / (k + 1))} ≤
      ENNReal.ofReal (1 / (k + 1)) := fun k ↦ by
    have hq : (0 : ℝ) < Fintype.card (Y k).X := Nat.cast_pos.2 Fintype.card_pos
    rw [uniform_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hq, mul_comm]
    exact hYs k
  refine ⟨Y, fun k ↦ ⟨fun g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ ↦ hV _ (hY k h₁) _ (hY k h₂) _ (hVi _ (hY k h₃))
    _ (hVi _ (hY k h₄)), fun g h₁ h h₂ m h₃ ↦ ?_⟩, fun {I _ F} hF hN r u A hA ε hε ↦ ?_,
      fun ν C hν hCt hC {I _ _ F} hF hN ε hε ↦ ?_⟩
  · simpa using hV _ (hY k h₁) _ (hY k h₃) _ (hVi _ (hY k h₂)) 1 hV1
  · obtain ⟨δ₀, hδ₀, H⟩ := exists_setLIntegral_le hF hN u hA hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (ge_mem_nhds hδ₀)] with k hk
    exact H _ (hpos k) hk (Y k).X (uniform (Y k).X) (Y k).toGroup (Y k).bind_toGroup (Y k).s
      (Y k).ae_toGroup (hmesh k)
  · obtain ⟨δ₀, hδ₀, H⟩ := exists_densityGain_le hF hN (w := moveDensity ν)
      (hν.comp (measurable_snd.mul measurable_fst.inv)) hCt (fun _ _ ↦ hC _) hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (ge_mem_nhds hδ₀)] with k hk
    exact H _ (hpos k) hk (Y k).X (uniform (Y k).X) (Y k).toGroup (Y k).bind_toGroup (Y k).s
      (Y k).ae_toGroup (hmesh k)

end LGT.CompactGroup

end
