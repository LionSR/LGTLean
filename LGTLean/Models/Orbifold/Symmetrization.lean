/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianUpper

/-!
# Averages over a compact group of isometries

Let a compact group `G` act by linear isometries `ρ` on families of matrices. For a test function
`ψ` let `f` be the square root of the average of `ψ²` over `G`
(`LGT.Orbifold.symmetrize`, in a `C¹` approximation). It is invariant, and the derivative of `f` in
a direction is controlled by the derivatives of `ψ` in the transported directions
(`LGT.Orbifold.fderiv_symmetrize_le`).
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (P : Measure G) [IsProbabilityMeasure P]
  (ρ : G →* ((L → Matrix n n ℂ) ≃ₗᵢ[ℝ] (L → Matrix n n ℂ)))
  {ψ : (L → Matrix n n ℂ) → ℝ}

/-- The average of `g` over the action `ρ` of a group. -/
def groupMean (g : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) : ℝ := ∫ k, g (ρ k Y) ∂P

/-- A `C¹` approximation of the square root of the average of `ψ²`. -/
def symmetrize (η : ℝ) (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  √(groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y + η ^ 2) - η

theorem groupMean_sq_nonneg (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) :
    0 ≤ groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y := integral_nonneg fun _ ↦ sq_nonneg _

theorem symmetrize_sq_bounds {η : ℝ} (hη : 0 < η) (ψ : (L → Matrix n n ℂ) → ℝ)
    (Y : L → Matrix n n ℂ) :
    symmetrize P ρ η ψ Y ^ 2 ≤ groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y ∧
      groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y - 2 * η * √(groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y) ≤
        symmetrize P ρ η ψ Y ^ 2 := by
  have hA := groupMean_sq_nonneg P ρ ψ Y
  rw [symmetrize]
  set A := groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y
  set s := √(A + η ^ 2)
  set r := √A
  have h1 : s ^ 2 = A + η ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : r ^ 2 = A := Real.sq_sqrt hA
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h3 : η ≤ s := by nlinarith
  have h4 : s ≤ r + η := by nlinarith
  constructor <;> nlinarith

theorem groupMean_apply [P.IsHaarMeasure] (g : (L → Matrix n n ℂ) → ℝ) (k : G)
    (Y : L → Matrix n n ℂ) : groupMean P ρ g (ρ k Y) = groupMean P ρ g Y := by
  have hright : P.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace _
  rw [groupMean, groupMean, ← integral_mul_right_eq_self (μ := P) (fun u ↦ g (ρ u Y)) k]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [map_mul]
  rfl

/-- The symmetrized function is invariant. -/
theorem symmetrize_apply [P.IsHaarMeasure] (η : ℝ) (ψ : (L → Matrix n n ℂ) → ℝ) (k : G)
    (Y : L → Matrix n n ℂ) : symmetrize P ρ η ψ (ρ k Y) = symmetrize P ρ η ψ Y := by
  rw [symmetrize, symmetrize, groupMean_apply]

theorem hasCompactSupport_groupMean {g : (L → Matrix n n ℂ) → ℝ} (hs : HasCompactSupport g) :
    HasCompactSupport (groupMean P ρ g) := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : L → Matrix n n ℂ) R) fun Y hY ↦ ?_
  have h0 : ∀ k : G, g (ρ k Y) = 0 := fun k ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hY (by
      have h2 := hR h'
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] at h2
      exact mem_closedBall_zero_iff.2 h2)
  simp [groupMean, h0]

variable (hρ : Continuous fun p : G × (L → Matrix n n ℂ) ↦ ρ p.1 p.2)

include hρ

theorem integrable_groupMean {g : (L → Matrix n n ℂ) → ℝ} (hg : Continuous g)
    (Y : L → Matrix n n ℂ) : Integrable (fun k ↦ g (ρ k Y)) P :=
  (hg.comp (hρ.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The average has the same integral. -/
theorem integral_groupMean {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure]
    {g : (L → Matrix n n ℂ) → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (groupMean P ρ g) μ ∧ ∫ Y, groupMean P ρ g Y ∂μ = ∫ Y, g Y ∂μ := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hg
  have hB : Integrable ((Metric.closedBall (0 : L → Matrix n n ℂ) R).indicator fun _ ↦ C) μ :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have h := integral_average_mul μ P ρ hρ hg (w := fun _ ↦ 1)
    continuous_const (fun _ _ ↦ rfl) hB fun k Y ↦ by
      rw [mul_one]
      by_cases hY : Y ∈ Metric.closedBall (0 : L → Matrix n n ℂ) R
      · rw [indicator_of_mem hY]; exact hC _
      · have h0 : g (ρ k Y) = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hY (by
          have h2 := hR h'
          rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] at h2
          exact mem_closedBall_zero_iff.2 h2)
        rw [indicator_of_notMem hY, h0, norm_zero]
  simp only [mul_one] at h
  exact h

/-- The average of a `C¹` function is `C¹`. -/
theorem contDiff_groupMean (h : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (groupMean P ρ ψ) := by
  let E := L → Matrix n n ℂ
  let j : G → (E →L[ℝ] E) := fun k ↦ ((ρ k).toContinuousLinearEquiv : E →L[ℝ] E)
  have hj : Continuous j := continuous_clm_apply.2 fun Y ↦
    hρ.comp (continuous_id.prodMk continuous_const)
  let g : E → (E →L[ℝ] E) → ℝ := fun Y A ↦ ψ (A Y)
  have hg : ContDiff ℝ (1 : ℕ∞) (Function.uncurry g) :=
    h.comp (contDiff_snd.clm_apply contDiff_fst)
  have h' := hg.parametric_integral (μ := P.map j)
    (isCompact_range hj) (Set.Subset.refl _) (measure_ne_top _ _)
  have hr : (P.map j).restrict (Set.range j) = P.map j := by
    rw [Measure.restrict_map hj.measurable (isCompact_range hj).measurableSet]
    simp
  have he : groupMean P ρ ψ = fun Y ↦
      ∫ A in Set.range j, g Y A ∂(P.map j) := by
    funext Y
    have hc : Continuous (g Y) := h.continuous.comp
      (continuous_id.clm_apply continuous_const)
    rw [hr, integral_map hj.measurable.aemeasurable hc.aestronglyMeasurable]
    rfl
  rw [he]
  exact h'

/-- The average of `ψ²` is `C¹`. -/
theorem contDiff_groupMean_sq (h : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (groupMean P ρ fun Y ↦ ψ Y ^ 2) := contDiff_groupMean P ρ hρ (h.pow 2)

theorem isTest_symmetrize {η : ℝ} (hη : 0 < η) (hψ : IsTest ψ) :
    IsTest (symmetrize P ρ η ψ) where
  contDiff := (((contDiff_groupMean_sq P ρ hρ hψ.contDiff).add contDiff_const).sqrt fun Y ↦
    (add_pos_of_nonneg_of_pos (groupMean_sq_nonneg P ρ ψ Y) (by positivity)).ne').sub
      contDiff_const
  hasCompactSupport :=
    (hasCompactSupport_groupMean P ρ (hasCompactSupport_sq hψ.hasCompactSupport)).mono
      fun Y hY h' ↦ hY (by simp [symmetrize, h', Real.sqrt_sq hη.le])

theorem continuous_groupMean_deriv (h : ContDiff ℝ 1 ψ) (Y W : L → Matrix n n ℂ) :
    Continuous fun k : G ↦ 2 * (ψ (ρ k Y) * fderiv ℝ ψ (ρ k Y) (ρ k W)) := by
  have hY : ∀ Y, Continuous fun k : G ↦ ρ k Y := fun Y ↦
    hρ.comp (continuous_id.prodMk continuous_const)
  exact continuous_const.mul ((h.continuous.comp (hY Y)).mul
    (((h.continuous_fderiv one_ne_zero).comp (hY Y)).clm_apply (hY W)))

/-- The derivative of the average of `ψ²`. -/
theorem fderiv_groupMean_sq (h : IsTest ψ) (Y W : L → Matrix n n ℂ) :
    fderiv ℝ (groupMean P ρ fun Y ↦ ψ Y ^ 2) Y W =
      ∫ k, 2 * (ψ (ρ k Y) * fderiv ℝ ψ (ρ k Y) (ρ k W)) ∂P := by
  obtain ⟨A, hA⟩ := h.hasCompactSupport.exists_bound_of_continuous h.contDiff.continuous
  obtain ⟨B, hB⟩ := (h.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (h.contDiff.continuous_fderiv one_ne_zero)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  let F : ℝ → G → ℝ := fun s k ↦ ψ (ρ k (Y + s • W)) ^ 2
  let F' : ℝ → G → ℝ := fun s k ↦
    2 * (ψ (ρ k (Y + s • W)) * fderiv ℝ ψ (ρ k (Y + s • W)) (ρ k W))
  have h1 : ∀ s, Integrable (F s) P := fun s ↦
    integrable_groupMean P ρ hρ (g := fun Y ↦ ψ Y ^ 2) (h.contDiff.continuous.pow 2) (Y + s • W)
  have h2 : AEStronglyMeasurable (F' 0) P :=
    (continuous_groupMean_deriv ρ hρ h.contDiff (Y + (0 : ℝ) • W) W).aestronglyMeasurable
  have h3 : ∀ s k, ‖F' s k‖ ≤ 2 * (A * (B * ‖W‖)) := fun s k ↦ by
    simp only [F']
    rw [norm_mul, norm_mul, Real.norm_two]
    have h1 : ‖fderiv ℝ ψ (ρ k (Y + s • W)) (ρ k W)‖ ≤ B * ‖W‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    gcongr
    exact hA _
  have h4 : ∀ s k, HasDerivAt (fun s ↦ F s k) (F' s k) s := fun s k ↦ by
    have e1 : HasDerivAt (fun s : ℝ ↦ ρ k (Y + s • W)) (ρ k W) s := by
      simp only [map_add, map_smul]
      have h2 := ((hasDerivAt_id s).smul_const (ρ k W)).const_add (ρ k Y)
      rw [one_smul] at h2
      exact h2
    have e2 := (h.contDiff.differentiable one_ne_zero (ρ k (Y + s • W))).hasFDerivAt
    refine ((e2.comp_hasDerivAt s e1).pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp, F']
    ring
  have h5 := hasDerivAt_integral_of_bounded (P := P) (G := F) (G' := F')
    (C := 2 * (A * (B * ‖W‖))) h1 h2 h3 h4
  have h6 : F' 0 = fun k ↦ 2 * (ψ (ρ k Y) * fderiv ℝ ψ (ρ k Y) (ρ k W)) := by
    funext k
    simp only [F', zero_smul, add_zero]
  rw [h6] at h5
  exact fderiv_eq_of_hasDerivAt (contDiff_groupMean_sq P ρ hρ h.contDiff) h5

/-- **The diamagnetic inequality for the average over a group**, in one direction `W`. -/
theorem fderiv_symmetrize_le {η : ℝ} (hη : 0 < η) (hψ : IsTest ψ) (Y W : L → Matrix n n ℂ)
    {g : (L → Matrix n n ℂ) → ℝ} (hg : Continuous g) (hg0 : ∀ Y, 0 ≤ g Y)
    (hx : 0 ≤ fderiv ℝ (symmetrize P ρ η ψ) Y W)
    (hW : ∀ k, fderiv ℝ ψ (ρ k Y) (ρ k W) ^ 2 ≤
      fderiv ℝ (symmetrize P ρ η ψ) Y W * g (ρ k Y)) :
    fderiv ℝ (symmetrize P ρ η ψ) Y W ≤ groupMean P ρ g Y := by
  set x := fderiv ℝ (symmetrize P ρ η ψ) Y W with hxdef
  set A := groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y with hA
  have hA0 : 0 ≤ A := groupMean_sq_nonneg P ρ ψ Y
  set N := √(A + η ^ 2) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hN2 : N ^ 2 = A + η ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : x = (∫ k, 2 * (ψ (ρ k Y) * fderiv ℝ ψ (ρ k Y) (ρ k W)) ∂P) / (2 * N) := by
    have hpos : groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y + η ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos hA0 (by positivity)).ne'
    have h1 := ((((contDiff_groupMean_sq P ρ hρ hψ.contDiff).differentiable one_ne_zero
      Y).hasFDerivAt.add_const (η ^ 2)).sqrt hpos).sub_const η
    have h2 : fderiv ℝ (symmetrize P ρ η ψ) Y = _ := h1.fderiv
    rw [hxdef, h2, _root_.smul_apply, smul_eq_mul, fderiv_groupMean_sq P ρ hρ hψ]
    ring
  have hi1 := integrable_groupMean P ρ hρ (g := fun Y ↦ ψ Y ^ 2) (hψ.contDiff.continuous.pow 2) Y
  have hi2 := integrable_groupMean P ρ hρ hg Y
  have h2 : (∫ k, 2 * (ψ (ρ k Y) * fderiv ℝ ψ (ρ k Y) (ρ k W)) ∂P) ≤
      x / N * A + N * groupMean P ρ g Y := by
    rw [hA, groupMean, groupMean, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
    exact integral_mono ((continuous_groupMean_deriv ρ hρ hψ.contDiff Y
      W).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hi1.const_mul _).add (hi2.const_mul _))
      fun k ↦ two_mul_le_of_sq_le hN0 hx (hg0 _) (hW k)
  have h3 : x * (2 * N) ≤ x / N * A + N * groupMean P ρ g Y := by
    rw [eq_div_iff (by positivity)] at h1
    rw [h1]; exact h2
  have h4 : x / N * A ≤ x * N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg η] : A ≤ N ^ 2) hx]
  have h5 : N * x ≤ N * groupMean P ρ g Y := by linarith
  exact le_of_mul_le_mul_left h5 hN0

/-- The norm of the symmetrized function tends to the norm of `ψ`. -/
theorem exists_normSqF_symmetrize {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure]
    (hψ : IsTest ψ) : ∃ I : ℝ, 0 ≤ I ∧ ∀ η : ℝ, 0 < η →
      normSqF μ ψ - 2 * η * I ≤ normSqF μ (symmetrize P ρ η ψ) := by
  have hsq := integral_groupMean P ρ hρ (μ := μ) (g := fun Y ↦ ψ Y ^ 2)
    (hψ.contDiff.continuous.pow 2) (hasCompactSupport_sq hψ.hasCompactSupport)
  have hi : Integrable (fun Y ↦ √(groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y)) μ :=
    ((contDiff_groupMean_sq P ρ hρ hψ.contDiff).continuous.sqrt).integrable_of_hasCompactSupport
      ((hasCompactSupport_groupMean P ρ (hasCompactSupport_sq hψ.hasCompactSupport)).mono
        fun Y hY h' ↦ hY (by simp [h']))
  refine ⟨∫ Y, √(groupMean P ρ (fun Y ↦ ψ Y ^ 2) Y) ∂μ,
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _, fun η hη ↦ ?_⟩
  rw [normSqF, normSqF, ← hsq.2, ← integral_const_mul, ← integral_sub hsq.1 (hi.const_mul _)]
  exact integral_mono (hsq.1.sub (hi.const_mul _)) (isTest_symmetrize P ρ hρ hη hψ).integrable_sq
    fun Y ↦ (symmetrize_sq_bounds P ρ hη ψ Y).2

end LGT.Orbifold
