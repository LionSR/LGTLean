/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.MomentumCenter
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sums over torus momenta with changing integrands

The values on each momentum grid may depend on the side length.
We require a common bound and convergence along grid points
approaching almost every point of the momentum cube. This permits
indicator functions of energy windows with null boundary weight.

For shrinking windows we instead dilate the centred grid by
an increasing factor. We assume that the mesh after dilation
tends to zero and the supports remain bounded.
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

private def rescaledMomentumStep (a : (Fin D → Fin L) → ℝ) (r : ℝ) (v : Fin D → ℝ) : ℝ :=
  momentumStep a (r • v + fun _ ↦ momentumCenter L)

private theorem integral_rescaledMomentumStep (a : (Fin D → Fin L) → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ v, rescaledMomentumStep a r v = (2 * π / (L * r)) ^ D * ∑ p, a p := by
  let c : Fin D → ℝ := fun _ ↦ momentumCenter L
  have he : ∫ k, momentumStep a k = (2 * π / L) ^ D * ∑ p, a p := by
    refine Eq.trans ?_ (integral_momentumStep a)
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk ↦ ?_
    exact Finset.sum_eq_zero fun p _ ↦
      indicator_of_notMem (fun hp ↦ hk (momentumCell_subset p hp)) _
  rw [show rescaledMomentumStep a r = fun v ↦ momentumStep a (r • v + c) from rfl,
    Measure.integral_comp_smul_of_nonneg volume (fun v ↦ momentumStep a (v + c)) r (hR := hr.le),
    integral_add_right_eq_self (momentumStep a) c, he, Module.finrank_pi, Fintype.card_fin,
    smul_eq_mul, ← div_div, div_pow (2 * π / L) r, div_eq_mul_inv _ (r ^ D)]
  ring

private theorem rescaledMomentumStep_dist {v : Fin D → ℝ} {r : ℝ} (hr : 0 < r)
    {p : Fin D → Fin L} (hp : r • v + (fun _ ↦ momentumCenter L) ∈ momentumCell p) :
    dist (r⁻¹ • centeredMomentum p) v ≤ 2 * π / (L * r) := by
  have he : r⁻¹ • centeredMomentum p - v =
      r⁻¹ • (gridMomentum p - (r • v + fun _ ↦ momentumCenter L)) := by
    rw [add_comm, ← sub_sub, smul_sub, inv_smul_smul₀ hr.ne']
    rfl
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, ← dist_eq_norm,
    ← div_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (dist_gridMomentum_le hp) (by positivity)

private theorem rescaledMomentumStep_zero {v : Fin D → ℝ}
    (a : (Fin D → Fin L) → ℝ) {r : ℝ}
    (h : ∀ p : Fin D → Fin L, r • v + (fun _ ↦ momentumCenter L) ∉ momentumCell p) :
    rescaledMomentumStep a r v = 0 :=
  Finset.sum_eq_zero fun p _ ↦ indicator_of_notMem (h p) _

private theorem integrable_and_tendsto {A : ℕ → (Fin D → ℝ) → ℝ}
    {F b : (Fin D → ℝ) → ℝ} (hb : Integrable b volume)
    (hm : ∀ i, AEStronglyMeasurable (A i) volume)
    (hd : ∀ᶠ i in atTop, ∀ v, ‖A i v‖ ≤ b v)
    (ht : ∀ᵐ v ∂volume, Tendsto (fun i ↦ A i v) atTop (𝓝 (F v))) :
    Integrable F volume ∧ Tendsto (fun i ↦ ∫ v, A i v) atTop (𝓝 (∫ v, F v)) := by
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae _ hm ht) ?_,
    tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall hm)
      (hd.mono fun _ h ↦ ae_of_all _ h) hb ht⟩
  filter_upwards [ht] with v hv
  exact le_of_tendsto hv.norm (hd.mono fun _ h ↦ h v)

/-- **Momentum sums on shrinking scales.** The spacing after
dilation by `1 / r n` tends to zero. Uniform boundedness,
bounded support after dilation, and convergence at almost
every limiting direction suffice. -/
theorem tendsto_sum_centeredMomentum {P : ℕ → ℕ} [∀ n, NeZero (P n)]
    (hP : Tendsto P atTop atTop) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    (hm : Tendsto (fun n ↦ P n * r n) atTop atTop)
    {a : ∀ n, (Fin D → Fin (P n)) → ℝ} {F : (Fin D → ℝ) → ℝ} {B C : ℝ}
    (hb : ∀ n p, ‖a n p‖ ≤ C)
    (hs : ∀ᶠ n in atTop, ∀ p, a n p ≠ 0 → ‖centeredMomentum p‖ ≤ r n * B)
    (ht : ∀ᵐ v ∂volume, ∀ p : ∀ n, Fin D → Fin (P n),
      Tendsto (fun n ↦ (r n)⁻¹ • centeredMomentum (p n)) atTop (𝓝 v) →
        Tendsto (fun n ↦ a n (p n)) atTop (𝓝 (F v))) :
    Integrable F volume ∧
      Tendsto (fun n ↦ (2 * π / (P n * r n)) ^ D * ∑ p, a n p) atTop (𝓝 (∫ v, F v)) := by
  classical
  let K := Metric.closedBall (0 : Fin D → ℝ) (B + 1)
  have he : Integrable (K.indicator fun _ ↦ |C|) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hmesh := hm.const_div_atTop (2 * π)
  obtain ⟨hr₀, hr'⟩ := tendsto_nhdsWithin_iff.mp hr
  have hh : Integrable F volume ∧ Tendsto (fun n ↦ ∫ v, rescaledMomentumStep (a n) (r n) v)
      atTop (𝓝 (∫ v, F v)) := by
    refine integrable_and_tendsto he ?_ ?_ ?_
    · have hstep (n) : Measurable (momentumStep (a n)) :=
        Finset.measurable_fun_sum _ fun p _ ↦ measurable_const.indicator
          (measurableSet_momentumCell p)
      have hc (n : ℕ) : Measurable (fun v : Fin D → ℝ ↦
          r n • v + (fun _ ↦ momentumCenter (P n))) := by fun_prop
      exact fun n ↦ ((hstep n).comp (hc n)).aestronglyMeasurable
    · filter_upwards [hr', hs, hmesh.eventually_le_const zero_lt_one] with n hn hn' hd
      change 0 < r n at hn
      intro v
      by_cases hp : ∃ p : Fin D → Fin (P n),
          r n • v + (fun _ ↦ momentumCenter (P n)) ∈ momentumCell p
      · obtain ⟨p, hp⟩ := hp
        rw [rescaledMomentumStep, momentumStep_eq _ hp]
        by_cases hz : a n p = 0
        · rw [hz, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
        have hk : v ∈ K := by
          have h₁ : ‖(r n)⁻¹ • centeredMomentum p‖ ≤ B := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_le_iff₀ hn]
            exact hn' p hz
          have h₂ := (rescaledMomentumStep_dist hn hp).trans hd
          rw [Metric.mem_closedBall]
          rw [dist_comm] at h₂
          rw [← dist_zero_right] at h₁
          exact (dist_triangle v ((r n)⁻¹ • centeredMomentum p) 0).trans
            (by linarith only [h₁, h₂])
        rw [indicator_of_mem hk]
        exact (hb n p).trans (le_abs_self _)
      · rw [rescaledMomentumStep_zero _ (not_exists.mp hp), norm_zero]
        exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
    · filter_upwards [ht] with v hv
      let k (n : ℕ) := r n • v + fun _ ↦ momentumCenter (P n)
      let U : Set (Fin D → ℝ) := univ.pi (fun _ ↦ Ico 0 (2 * π))
      have hc : Tendsto k atTop (𝓝 (fun _ ↦ π)) := by
        have h₀ : Tendsto (fun n ↦ fun _ : Fin D ↦ momentumCenter (P n)) atTop (𝓝 fun _ ↦ π) :=
          tendsto_pi_nhds.mpr fun _ ↦ tendsto_momentumCenter.comp hP
        simpa using (hr₀.smul_const v).add h₀
      have hk : ∀ᶠ n in atTop, k n ∈ U := by
        refine hc.eventually ?_
        exact set_pi_mem_nhds (Set.finite_univ) fun i _ ↦
          Ico_mem_nhds pi_pos (by linarith [pi_pos])
      have hex (n) : ∃ p : Fin D → Fin (P n), k n ∈ U → k n ∈ momentumCell p := by
        by_cases hu : k n ∈ U
        · obtain ⟨p, hp⟩ := exists_momentumCell (P n) hu
          exact ⟨p, fun _ ↦ hp⟩
        · exact ⟨0, fun h ↦ (hu h).elim⟩
      choose p hp using hex
      have hp' : Tendsto (fun n ↦ (r n)⁻¹ • centeredMomentum (p n)) atTop (𝓝 v) := by
        refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hmesh)
        filter_upwards [hk, hr'] with n hn hn'
        exact rescaledMomentumStep_dist hn' (hp n hn)
      exact (hv p hp').congr' (hk.mono fun n hn ↦ (momentumStep_eq _ (hp n hn)).symm)
  exact ⟨hh.1, hh.2.congr' (hr'.mono fun n hn ↦ integral_rescaledMomentumStep _ hn)⟩

end LGT
