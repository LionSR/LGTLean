/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochGrid
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# An interval in the measure of a Bloch level

Let an energy rise by at least `4 δ` along the diagonal from zero
to the opposite corner of the Brillouin zone. If the level is
`H`-Lipschitz in the maximum norm, its momentum measure dominates
`(δ / H)^(D-1) / H` times Lebesgue measure on the middle interval.
The bound holds for every Borel set. There may be other contributions
to the measure of this same energy level.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace LGT

variable {D : ℕ}

/-- The measure of an energy level, with Lebesgue measure in a
period cube before the pushforward. For measurable `F` the mass is `(2π)^D`. -/
def blochLevelMeasure (F : (Fin D → ℝ) → ℝ) : Measure ℝ :=
  Measure.map F (volume.restrict (Icc 0 (fun _ ↦ 2 * Real.pi)))

private theorem measurePreserving_diagonal (i : Fin D) :
    MeasurePreserving (fun x : (Fin D → ℝ) × ℝ ↦
      (x.1 + (fun _ ↦ x.2), x.1 i)) (volume.prod volume) (volume.prod volume) := by
  let μ : Measure (Fin D → ℝ) := volume
  let ν : Measure ℝ := volume
  have ha : MeasurePreserving
      (fun x : ℝ × (Fin D → ℝ) ↦ (x.1, x.2 + (fun _ ↦ x.1))) (ν.prod μ) (ν.prod μ) := by
    refine (MeasurePreserving.id ν).skew_product (g := fun s k ↦ k + fun _ ↦ s)
      ?_ (Filter.Eventually.of_forall fun s ↦ (measurePreserving_add_right μ _).map_eq)
    exact measurable_snd.add (Measurable.of_eval fun _ ↦ measurable_fst)
  have hb : MeasurePreserving
      (fun x : (Fin D → ℝ) × ℝ ↦ (x.1, x.1 i - x.2)) (μ.prod ν) (μ.prod ν) := by
    refine (MeasurePreserving.id μ).skew_product (g := fun k s ↦ k i - s)
      (((measurable_pi_apply i).comp measurable_fst).sub measurable_snd) ?_
    exact Filter.Eventually.of_forall fun k ↦ by
      simpa only [Function.comp_def, sub_eq_add_neg] using
        ((measurePreserving_add_left ν (k i)).comp (Measure.measurePreserving_neg ν)).map_eq
  have h := hb.comp (Measure.measurePreserving_swap.comp (ha.comp Measure.measurePreserving_swap))
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, Pi.add_apply,
    add_sub_cancel_right] using h

private theorem measure_le_diagonal_preimage
    {F : (Fin D → ℝ) → ℝ} {H δ : ℝ} (hH : 0 < H)
    (hl : ∀ p q, |F p - F q| ≤ H * dist p q)
    (hr : 4 * δ ≤ F (fun _ ↦ Real.pi) - F 0)
    {k : Fin D → ℝ} (hk : H * ‖k‖ ≤ δ)
    (s : Set ℝ) :
    volume (s ∩ Icc (F 0 + δ) (F 0 + 3 * δ)) ≤
      ENNReal.ofReal H * volume ((fun u : ℝ ↦ F (k + fun _ ↦ u)) ⁻¹' s ∩ Icc 0 Real.pi) := by
  let f := fun u : ℝ ↦ F (k + fun _ ↦ u)
  let C : ℝ≥0 := ⟨H, hH.le⟩
  have hf : LipschitzWith C f := by
    refine lipschitzWith_iff_dist_le_mul.2 (fun p q ↦ ?_)
    rw [Real.dist_eq]
    refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hH.le)
    rw [dist_eq_norm, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ ↦ by simp
  have hi : s ∩ Icc (F 0 + δ) (F 0 + 3 * δ) ⊆ f '' (f ⁻¹' s ∩ Icc 0 Real.pi) := by
    rintro e ⟨he, he'⟩
    obtain ⟨u, hu, rfl⟩ := exists_diagonal_crossing hH hl hr hk he'
    exact ⟨u, ⟨he, hu⟩, rfl⟩
  refine (measure_mono hi).trans ?_
  have h := hf.hausdorffMeasure_image_le (d := 1) zero_le_one (f ⁻¹' s ∩ Icc 0 Real.pi)
  rw [hausdorffMeasure_real, ENNReal.rpow_one, ENNReal.coe_nnreal_eq] at h
  exact h

/-- A rise between opposite corners forces a lower bound for the
momentum measure on the intervening energies. The extra integration
variable parametrises the diagonal. Keeping the initial first
coordinate as well makes the change of variables measure preserving. -/
theorem le_blochLevelMeasure [NeZero D] {F : (Fin D → ℝ) → ℝ} {H δ : ℝ}
    (hH : 0 < H) (hδ : 0 < δ)
    (hl : ∀ p q, |F p - F q| ≤ H * dist p q)
    (hr : 4 * δ ≤ F (fun _ ↦ Real.pi) - F 0) :
    ENNReal.ofReal (δ / H) ^ (D - 1) • volume.restrict (Icc (F 0 + δ) (F 0 + 3 * δ)) ≤
      ENNReal.ofReal H • blochLevelMeasure F := by
  let b := δ / H
  have hb : 0 < b := div_pos hδ hH
  have hπ : b ≤ Real.pi := (div_le_iff₀' hH).2
    ((by linarith : δ ≤ 4 * δ).trans (four_mul_le_mul_pi_of_rise hH hl hr))
  have hf : Measurable F := by
    have hu : LipschitzWith ⟨H, hH.le⟩ F :=
      lipschitzWith_iff_dist_le_mul.2 fun p q ↦ by rw [Real.dist_eq]; exact hl p q
    exact hu.continuous.measurable
  refine Measure.le_iff.2 fun s hs ↦ ?_
  let μ : Measure (Fin D → ℝ) := volume
  let ν : Measure ℝ := volume
  let K := Icc (0 : Fin D → ℝ) (fun _ ↦ b)
  let W := F ⁻¹' s ∩ Icc 0 (fun _ ↦ 2 * Real.pi)
  let T := (fun x : (Fin D → ℝ) × ℝ ↦
    (x.1 + (fun _ ↦ x.2), x.1 0)) ⁻¹' (W ×ˢ Icc 0 b)
  let w := volume (s ∩ Icc (F 0 + δ) (F 0 + 3 * δ))
  have hp := measurePreserving_diagonal (0 : Fin D)
  have hw : MeasurableSet W := (hf hs).inter measurableSet_Icc
  have hm : MeasurableSet T := hp.measurable (hw.prod measurableSet_Icc)
  have hslice (k : Fin D → ℝ) (hk : k ∈ K) :
      w ≤ ENNReal.ofReal H * ν (Prod.mk k ⁻¹' T) := by
    have hn : H * ‖k‖ ≤ δ :=
      (le_div_iff₀' hH).1 ((pi_norm_le_iff_of_nonneg hb.le).2 fun i ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hk.1 i)]
        exact hk.2 i)
    refine (measure_le_diagonal_preimage hH hl hr hn s).trans
      (mul_le_mul_right (measure_mono ?_) _)
    rintro u ⟨hu, hlu, hhu⟩
    refine ⟨⟨hu, fun i ↦ add_nonneg (hk.1 i) hlu, fun i ↦ ?_⟩, hk.1 0, hk.2 0⟩
    exact (add_le_add ((hk.2 i).trans hπ) hhu).trans_eq (two_mul _).symm
  have hk : μ K = ENNReal.ofReal b ^ D := by
    simp [μ, K, Real.volume_Icc_pi]
  have ht : (μ.prod ν) T = μ W * ENNReal.ofReal b := by
    rw [show (μ.prod ν) T = (μ.prod ν) (W ×ˢ Icc 0 b) from
        hp.measure_preimage (hw.prod measurableSet_Icc).nullMeasurableSet,
      Measure.prod_prod, show ν (Icc 0 b) = ENNReal.ofReal b by simp [ν]]
  rw [smul_apply, smul_apply, Measure.restrict_apply hs, blochLevelMeasure,
    Measure.map_apply hf hs, Measure.restrict_apply (hf hs), smul_eq_mul, smul_eq_mul]
  apply (ENNReal.mul_le_mul_iff_left
    (show ENNReal.ofReal b ≠ 0 by positivity) ENNReal.ofReal_ne_top).1
  have hd : D - 1 + 1 = D := Nat.sub_add_cancel (NeZero.pos D)
  calc
    _ = w * μ K := by
        change ENNReal.ofReal b ^ (D - 1) * w * ENNReal.ofReal b = _
        rw [hk, mul_comm _ w, mul_assoc, ← pow_succ, hd]
    _ = ∫⁻ k, K.indicator (fun _ ↦ w) k ∂μ := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    _ ≤ ∫⁻ k, ENNReal.ofReal H * ν (Prod.mk k ⁻¹' T) ∂μ := by
        apply lintegral_mono
        intro k
        by_cases h : k ∈ K
        · rw [indicator_of_mem h]; exact hslice k h
        · rw [indicator_of_notMem h]; exact zero_le
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Measure.prod_apply hm, ht,
          ← mul_assoc]

end LGT
