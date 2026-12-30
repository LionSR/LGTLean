/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.MomentumGrid
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sums over torus momenta with changing integrands

The values on each momentum grid may depend on the side length.
We require a common bound and convergence along grid points
approaching almost every point of the momentum cube. This permits
indicator functions of energy windows with null boundary weight.
-/

open Filter MeasureTheory Real Set Topology

noncomputable section

namespace LGT

variable {D L : ℕ}

private def momentumCell (p : Fin D → Fin L) : Set (Fin D → ℝ) :=
  univ.pi (fun i ↦ Ico (gridMomentum p i) (gridMomentum p i + 2 * π / L))

private theorem measurableSet_momentumCell (p : Fin D → Fin L) :
    MeasurableSet (momentumCell p) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ico

private theorem momentumCell_subset (p : Fin D → Fin L) :
    momentumCell p ⊆ Icc 0 (fun _ ↦ 2 * π) := by
  intro k hk
  rw [momentumCell, mem_univ_pi] at hk
  have hh (i : Fin D) : gridMomentum p i + 2 * π / L ≤ 2 * π := by
    have hl := (p i).isLt
    have hn : (0 : ℝ) < L := by exact_mod_cast Nat.zero_lt_of_lt hl
    have he : ((p i).val : ℝ) + 1 ≤ L := by exact_mod_cast hl
    rw [gridMomentum, ← mul_add_one]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * π / L)).trans_eq
      (div_mul_cancel₀ _ hn.ne')
  exact ⟨fun i ↦ le_trans (by unfold gridMomentum; positivity) (hk i).1,
    fun i ↦ (hk i).2.le.trans (hh i)⟩

private theorem momentumCell_unique [NeZero L] {k : Fin D → ℝ}
    {p q : Fin D → Fin L} (hp : k ∈ momentumCell p) (hq : k ∈ momentumCell q) : p = q := by
  have hL : 0 < L := NeZero.pos L
  have hd : 0 < 2 * π / L := by positivity
  have he (m : Fin D → Fin L) (hm : k ∈ momentumCell m) (i : Fin D) :
      ⌊k i / (2 * π / L)⌋₊ = (m i).val := by
    have hk := mem_univ_pi.1 hm i
    have hk₀ := (momentumCell_subset m hm).1 i
    rw [Nat.floor_eq_iff (div_nonneg hk₀ hd.le), le_div_iff₀ hd, div_lt_iff₀ hd,
      mul_comm _ (2 * π / L), add_mul, one_mul]
    simpa [gridMomentum, mul_comm] using hk
  exact funext fun i ↦ Fin.ext ((he p hp i).symm.trans (he q hq i))

private theorem exists_momentumCell (L : ℕ) [NeZero L] {k : Fin D → ℝ}
    (hk : k ∈ univ.pi (fun _ ↦ Ico 0 (2 * π))) :
    ∃ p : Fin D → Fin L, k ∈ momentumCell p := by
  have hL : 0 < L := NeZero.pos L
  have hd : 0 < 2 * π / L := by positivity
  rw [mem_univ_pi] at hk
  have h (i : Fin D) : ⌊k i / (2 * π / L)⌋₊ < L := by
    rw [Nat.floor_lt (div_nonneg (hk i).1 hd.le), div_lt_iff₀ hd,
      mul_div_cancel₀ _ (by positivity : (L : ℝ) ≠ 0)]
    exact (hk i).2
  refine ⟨fun i ↦ ⟨_, h i⟩, mem_univ_pi.2 fun i ↦ ?_⟩
  have hf := (Nat.floor_eq_iff (n := ⌊k i / (2 * π / L)⌋₊)
    (div_nonneg (hk i).1 hd.le)).1 rfl
  rw [le_div_iff₀ hd, div_lt_iff₀ hd, add_mul, one_mul] at hf
  simpa [gridMomentum, mul_comm] using hf

private theorem dist_gridMomentum_le {k : Fin D → ℝ} {p : Fin D → Fin L}
    (hp : k ∈ momentumCell p) : dist (gridMomentum p) k ≤ 2 * π / L := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * π / L)]
  intro i
  have h := mem_univ_pi.1 hp i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 h.1)]
  linarith only [h.2]

private def momentumStep (a : (Fin D → Fin L) → ℝ) (k : Fin D → ℝ) : ℝ :=
  ∑ p, (momentumCell p).indicator (fun _ ↦ a p) k

private theorem momentumStep_eq [NeZero L] (a : (Fin D → Fin L) → ℝ)
    {k : Fin D → ℝ} {p : Fin D → Fin L} (hp : k ∈ momentumCell p) :
    momentumStep a k = a p := by
  rw [momentumStep, Finset.sum_eq_single p, indicator_of_mem hp]
  · exact fun q _ hq ↦ indicator_of_notMem (fun h ↦ hq (momentumCell_unique h hp)) _
  · simp

private theorem integral_momentumStep (a : (Fin D → Fin L) → ℝ) :
    ∫ k in Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * π), momentumStep a k =
      (2 * π / L) ^ D * ∑ p, a p := by
  let μ := volume.restrict (Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * π))
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hi (p) : Integrable ((momentumCell p).indicator (fun _ ↦ a p)) μ :=
    (integrable_const _).indicator (measurableSet_momentumCell p)
  unfold momentumStep
  rw [integral_finsetSum _ (fun p _ ↦ hi p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_momentumCell p),
    Measure.real_def, Measure.restrict_apply (measurableSet_momentumCell p),
    inter_eq_left.2 (momentumCell_subset p)]
  have he : gridMomentum p ≤ (fun i ↦ gridMomentum p i + 2 * π / L) :=
    fun i ↦ le_add_of_nonneg_right (by positivity)
  rw [momentumCell, Real.volume_pi_Ico_toReal he, smul_eq_mul]
  simp [div_pow]

/-- Dominated convergence for sums on the complete torus grid.
Only convergence at almost every limiting momentum is needed. -/
theorem tendsto_sum_gridMomentum {P : ℕ → ℕ} [∀ n, NeZero (P n)] (hP : Tendsto P atTop atTop)
    {a : ∀ n, (Fin D → Fin (P n)) → ℝ} {F : (Fin D → ℝ) → ℝ} {C : ℝ}
    (hb : ∀ n p, ‖a n p‖ ≤ C)
    (ht : ∀ᵐ k ∂volume.restrict (Icc 0 (fun _ ↦ 2 * π)),
      ∀ p : ∀ n, Fin D → Fin (P n), Tendsto (fun n ↦ gridMomentum (p n)) atTop (𝓝 k) →
        Tendsto (fun n ↦ a n (p n)) atTop (𝓝 (F k))) :
    Tendsto (fun n ↦ (2 * π / P n) ^ D * ∑ p, a n p) atTop
      (𝓝 (∫ k in Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * π), F k)) := by
  let μ := volume.restrict (Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * π))
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hk : ∀ᵐ k ∂μ, k ∈ univ.pi (fun _ ↦ Ico 0 (2 * π)) := by
    have hg : univ.pi (fun _ ↦ Ico 0 (2 * π)) =ᵐ[volume]
        Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * π) :=
      Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ ↦ volume)
    unfold μ
    rw [← Measure.restrict_congr_set hg]
    exact ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ico)
  simp_rw [← integral_momentumStep]
  refine tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ C) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ ?_) ?_
  · exact (Finset.measurable_fun_sum _ fun p _ ↦ measurable_const.indicator
      (measurableSet_momentumCell p)).aestronglyMeasurable
  · filter_upwards [hk] with k hk
    obtain ⟨p, hp⟩ := exists_momentumCell (P n) hk
    rw [momentumStep_eq _ hp]
    exact hb n p
  · filter_upwards [ht, hk] with k ht hk
    choose p hp using fun n ↦ exists_momentumCell (P n) hk
    have hl : Tendsto (fun n ↦ 2 * π / (P n : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hP).const_div_atTop _
    have hg : Tendsto (fun n ↦ gridMomentum (p n)) atTop (𝓝 k) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ dist_gridMomentum_le (hp n)) hl)
    exact (ht p hg).congr fun n ↦ (momentumStep_eq _ (hp n)).symm

end LGT
