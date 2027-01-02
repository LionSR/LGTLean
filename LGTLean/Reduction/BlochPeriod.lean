/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMeasure

/-!
# The distribution of a periodic function over a centred cube

For a measurable function `F` on `ℝ^D` with the period `2π` in every variable, the image of the
Lebesgue measure on `[0, 2π]^D`, called `blochLevelMeasure F`, is also the image of the Lebesgue
measure on `[-π, π]^D`. With the centred cube, a neighbourhood of zero momentum lies in the
interior. The proof adds `2π` to the negative coordinates, which preserves the measure.
-/

open MeasureTheory Set Real

noncomputable section

namespace LGT

private def wrapMomentum (x : ℝ) : ℝ := if x < 0 then x + 2 * π else x

private theorem measurable_wrapMomentum : Measurable wrapMomentum :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add measurable_const) measurable_id

private theorem map_wrapMomentum :
    (volume.restrict (Icc (-π) π)).map wrapMomentum =
      volume.restrict (Icc (0 : ℝ) (2 * π)) := by
  have h₀ : Disjoint (Ico (-π) 0) (Icc 0 π) :=
    Set.disjoint_left.2 fun _ hx hy ↦ hx.2.not_ge hy.1
  have h₁ : Disjoint (Ico (0 : ℝ) π) (Icc π (2 * π)) :=
    Set.disjoint_left.2 fun _ hx hy ↦ hx.2.not_ge hy.1
  have h₂ : (volume.restrict (Ico (-π) 0)).map wrapMomentum =
      volume.restrict (Icc π (2 * π)) := by
    have e : (fun x : ℝ ↦ x + 2 * π) ⁻¹' Icc π (2 * π) = Icc (-π) 0 := by
      ext x
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
    have h := Measure.restrict_map (μ := (volume : Measure ℝ))
      (measurable_id.add_const (2 * π)) (measurableSet_Icc (a := π) (b := 2 * π))
    change (volume.map (fun x : ℝ ↦ x + 2 * π)).restrict _ =
      (volume.restrict ((fun x : ℝ ↦ x + 2 * π) ⁻¹' Icc π (2 * π))).map
        (fun x : ℝ ↦ x + 2 * π) at h
    rw [map_add_right_eq_self, e, ← restrict_Ico_eq_restrict_Icc (b := (0 : ℝ))] at h
    rw [h]
    exact Measure.map_congr ((ae_restrict_mem measurableSet_Ico).mono fun x hx ↦
      ite_eq_left hx.2)
  have h₃ : (volume.restrict (Icc (0 : ℝ) π)).map wrapMomentum =
      volume.restrict (Icc (0 : ℝ) π) := by
    refine Eq.trans ?_ Measure.map_id
    exact Measure.map_congr ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦
      ite_eq_right (not_lt.mpr hx.1))
  rw [← Ico_union_Icc_eq_Icc (neg_nonpos.mpr pi_pos.le) pi_pos.le,
    ← Ico_union_Icc_eq_Icc pi_pos.le (by linarith [pi_pos] : π ≤ 2 * π),
    Measure.restrict_union h₀ measurableSet_Icc, Measure.restrict_union h₁ measurableSet_Icc,
    Measure.map_add _ _ measurable_wrapMomentum, h₂, h₃, restrict_Ico_eq_restrict_Icc,
    add_comm]

/-- For a measurable periodic `F`, the image of the Lebesgue measure on `[0, 2π]^D` under `F` is the
image of that on `[-π, π]^D`. -/
theorem blochLevelMeasure_eq_map_centered {D : ℕ} {F : (Fin D → ℝ) → ℝ}
    (hf : Measurable F) (hp : ∀ k (n : Fin D → ℤ), F (fun i ↦ k i + 2 * π * n i) = F k) :
    blochLevelMeasure F =
      (volume.restrict (Icc (fun _ ↦ -π) (fun _ ↦ π))).map F := by
  let w := fun (k : Fin D → ℝ) i ↦ wrapMomentum (k i)
  have hw : Measurable w := Measurable.of_eval fun i ↦
    measurable_wrapMomentum.comp (measurable_pi_apply i)
  have hwp : F ∘ w = F := by
    funext k
    let n := fun i ↦ if k i < 0 then (1 : ℤ) else 0
    have e : w k = fun i ↦ k i + 2 * π * n i := by
      ext i
      by_cases h : k i < 0 <;> simp [w, wrapMomentum, n, h]
    rw [Function.comp_apply, e, hp]
  have h : (volume.restrict (Icc (fun _ ↦ -π) (fun _ ↦ π))).map w =
      volume.restrict (Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * π)) := by
    rw [← pi_univ_Icc, ← pi_univ_Icc (0 : Fin D → ℝ), volume_pi,
      Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    have : IsFiniteMeasure (volume.restrict (Icc (-π) π)) :=
      isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
    have : IsFiniteMeasure ((volume.restrict (Icc (-π) π)).map wrapMomentum) :=
      Measure.isFiniteMeasure_map _ _
    rw [Measure.pi_map_pi (f := fun _ ↦ wrapMomentum)
      (fun _ ↦ measurable_wrapMomentum.aemeasurable)]
    simp only [map_wrapMomentum, Pi.zero_apply]
  rw [blochLevelMeasure, ← h, Measure.map_map hf hw, hwp]

end LGT
