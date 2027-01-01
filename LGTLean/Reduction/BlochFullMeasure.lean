/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMeasure

/-!
# Every positive-measure subset of the range of a Lipschitz band is seen

Suppose a set of energies has null preimage. For any direction,
almost every parallel line meets that preimage in a null set. The
restriction to a line is Lipschitz, so the set of energies on that
line in the given set is null. A line through two momenta can be
translated slightly without losing any fixed energy strictly
between their values. This proves the claim on an open interval.
Its endpoints are null.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace LGT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

private theorem ae_null_parallel_lines {μ : Measure X} [μ.IsAddHaarMeasure]
    {A : Set X} (hm : MeasurableSet A) (h₀ : μ A = 0) (v : X) :
    ∀ᵐ k ∂μ, volume ((fun t : ℝ ↦ k + t • v) ⁻¹' A) = 0 := by
  let T := (fun p : ℝ × X ↦ p.2 + p.1 • v) ⁻¹' A
  have ht : MeasurableSet T :=
    (measurable_snd.add (measurable_fst.smul measurable_const)) hm
  have hv : (volume.prod μ) T = 0 := by
    refine Measure.measure_prod_null_of_ae_null ht (Eventually.of_forall fun t ↦ ?_)
    exact (measure_preimage_add_right μ (t • v) A).trans h₀
  have hw : (μ.prod volume) (Prod.swap ⁻¹' T) = 0 := by
    rwa [Measure.measurePreserving_swap.measure_preimage ht.nullMeasurableSet]
  exact Measure.measure_ae_null_of_prod_null hw

/-- A Lipschitz function sends volume to a measure which sees
every positive-measure set between two of its values. -/
theorem volume_inter_Icc_eq_zero_of_preimage {μ : Measure X} [μ.IsAddHaarMeasure]
    {F : X → ℝ} {H : ℝ≥0} (hl : LipschitzWith H F) (p q : X)
    {s : Set ℝ} (hs : MeasurableSet s) (h₀ : μ (F ⁻¹' s) = 0) :
    volume (s ∩ Icc (F p) (F q)) = 0 := by
  rw [← measure_congr (ae_eq_set_inter (show s =ᵐ[volume] s from .rfl)
    (Ioo_ae_eq_Icc (a := F p) (b := F q)))]
  refine measure_null_of_locally_null _ fun e he ↦ ?_
  let v := q - p
  let U := {k | F k < e ∧ e < F (k + (1 : ℝ) • v)}
  have hu : U ∈ 𝓝 p := by
    have hc : Continuous (fun k ↦ F (k + (1 : ℝ) • v)) :=
      hl.continuous.comp (continuous_id.add continuous_const)
    exact inter_mem (hl.continuous.continuousAt.eventually (gt_mem_nhds he.2.1))
      (hc.continuousAt.eventually (lt_mem_nhds (by simpa [v] using he.2.2)))
  obtain ⟨k, hk, hk'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ.measure_pos_of_mem_nhds hu).ne'
    (ae_restrict_of_ae (ae_null_parallel_lines (hl.continuous.measurable hs) h₀ v))
  let g := fun t : ℝ ↦ F (k + t • v)
  have hg : LipschitzWith (H * ‖v‖₊) g := by
    refine hl.comp (g := fun t : ℝ ↦ k + t • v) (lipschitzWith_iff_dist_le_mul.2 fun t u ↦ ?_)
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm, coe_nnNorm, mul_comm]
  have hi : e ∈ Ioo (g 0) (g 1) := ⟨by simpa [g] using hk.1, hk.2⟩
  refine ⟨_, inter_mem_nhdsWithin _ (isOpen_Ioo.mem_nhds hi), ?_⟩
  have ha := hg.hausdorffMeasure_image_le (d := 1) zero_le_one (g ⁻¹' s)
  rw [hausdorffMeasure_real, show volume (g ⁻¹' s) = 0 from hk', mul_zero] at ha
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.1 ha)
  rintro z ⟨⟨hz, _⟩, hzl, hzu⟩
  obtain ⟨t, rfl⟩ := intermediate_value_univ 0 1 hg.continuous ⟨hzl.le, hzu.le⟩
  exact ⟨t, hz, rfl⟩

variable {D : ℕ} {F : (Fin D → ℝ) → ℝ}

/-- For a periodic level, a null preimage in one period cube is null
in the whole momentum space. -/
theorem volume_preimage_eq_zero_of_blochLevelMeasure
    (hf : Measurable F) (hp : ∀ k (n : Fin D → ℤ), F (fun i ↦ k i + 2 * Real.pi * n i) = F k)
    {s : Set ℝ} (hs : MeasurableSet s) (h₀ : blochLevelMeasure F s = 0) :
    volume (F ⁻¹' s) = 0 := by
  let W := F ⁻¹' s ∩ Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * Real.pi)
  let a := fun (n : Fin D → ℤ) i ↦ -(2 * Real.pi * n i)
  rw [blochLevelMeasure, Measure.map_apply hf hs, Measure.restrict_apply (hf hs)] at h₀
  have ht (n : Fin D → ℤ) : volume ((fun k ↦ k + a n) ⁻¹' W) = 0 :=
    (measure_preimage_add_right volume _ W).trans h₀
  refine measure_mono_null (fun k hk ↦ ?_) (measure_iUnion_null ht)
  choose n hn using fun i ↦
    (existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) (k i) 0).exists
  have he : (fun i ↦ (k + a n) i + 2 * Real.pi * n i) = k := by
    ext; simp [a]
  have hu := hp (k + a n) n
  rw [he] at hu
  have hv (i) : (k + a n) i ∈ Ico 0 (2 * Real.pi) := by
    simpa [a, zsmul_eq_mul, sub_eq_add_neg, mul_comm (2 * Real.pi)] using hn i
  exact mem_iUnion.2 ⟨n, show F (k + a n) ∈ s by rw [← hu]; exact hk,
    fun i ↦ (hv i).1, fun i ↦ (hv i).2.le⟩

/-- Reverse absolute continuity on any interval spanned by the level. -/
theorem absolutelyContinuous_blochLevelMeasure_of_interval {H : ℝ≥0}
    (hl : LipschitzWith H F)
    (hp : ∀ k (n : Fin D → ℤ), F (fun i ↦ k i + 2 * Real.pi * n i) = F k)
    (p q : Fin D → ℝ) :
    volume.restrict (Icc (F p) (F q)) ≪ blochLevelMeasure F := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h₀ ↦ ?_
  rw [Measure.restrict_apply hs]
  exact volume_inter_Icc_eq_zero_of_preimage hl p q hs
    (volume_preimage_eq_zero_of_blochLevelMeasure hl.continuous.measurable hp hs h₀)

end LGT
