/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochLevels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Positive speeds of ordered levels

A rise of the sum of the energies between two momenta gives an
individual level with a positive mean slope. If the levels have a
common Lipschitz bound, this slope persists on a family of parallel
segments. On each segment we bound the length of the set where the
derivative is large. We allow all crossings.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

/-- A Lipschitz function cannot obtain its entire rise from a set
of arbitrarily small measure. -/
theorem sub_le_mul_add_measure_deriv {f : ℝ → ℝ} {a b C v : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hv : 0 ≤ v)
    (hf : ∀ x y, |f x - f y| ≤ C * dist x y) :
    f b - f a ≤ (b - a) * v + volume.real ({s | v < deriv f s} ∩ Set.Ioc a b) * C := by
  let S := {s | v < deriv f s}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (measurable_deriv f)
  have hl : LipschitzWith ⟨C, hC⟩ f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]
    exact hf x y
  have ha : AbsolutelyContinuousOnInterval f a b :=
    hl.lipschitzOnWith.absolutelyContinuousOnInterval
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 ha.intervalIntegrable_deriv
  have hj : IntegrableOn (fun _ ↦ v) (Set.Ioc a b) := integrableOn_const measure_Ioc_lt_top.ne
  have hk : IntegrableOn (S.indicator fun _ ↦ C) (Set.Ioc a b) :=
    IntegrableOn.indicator (integrableOn_const measure_Ioc_lt_top.ne) hs
  rw [← ha.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab]
  refine (integral_mono hi (hj.add hk) ?_).trans (le_of_eq ?_)
  · intro s
    change deriv f s ≤ v + S.indicator (fun _ ↦ C) s
    by_cases h : s ∈ S
    · rw [Set.indicator_of_mem h]
      have hd : DifferentiableAt ℝ f s := by
        by_contra hn
        change v < deriv f s at h
        rw [deriv_zero_of_not_differentiableAt hn] at h
        exact (not_lt_of_ge hv) h
      have hu : |deriv f s| ≤ C := hd.hasDerivAt.le_of_lipschitz hl
      exact (le_of_abs_le hu).trans (le_add_of_nonneg_left hv)
    · rw [Set.indicator_of_notMem h, add_zero]
      exact le_of_not_gt h
  · simp only [Pi.add_def, integral_add hj hk, integral_indicator hs, setIntegral_const,
      measureReal_restrict_apply hs, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab),
      smul_eq_mul, S]

/-- **Positive directional speeds on parallel segments.** A trace rise
by `4 δ r` per level along a unit direction guarantees one ordered level
with speed above `δ r / π` on a set of length at least `δ / C`. It is
the same level for all nearby starting points. Since the threshold is
positive, every point counted has a derivative along the line. -/
theorem IsOrderedBlochSpectrum.exists_measure_deriv_ge {D : ℕ} {Q : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {M : (Fin D → ℝ) → Matrix Q Q ℂ}
    {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ} (h : IsOrderedBlochSpectrum M E)
    {r C δ : ℝ} (hr : 0 < r) (hC : 0 < C) (hδ : 0 < δ)
    (hl : ∀ k k' i, |E k i - E k' i| ≤ C * r * dist k k')
    {v : Fin D → ℝ} (hv : ‖v‖ = 1)
    (ht : Fintype.card Q * (4 * δ * r) ≤ (M (Real.pi • v)).trace.re - (M 0).trace.re) :
    ∃ i, ∀ k : Fin D → ℝ, ‖k‖ ≤ δ / C →
      δ / C ≤ volume.real ({s | δ * r / Real.pi < deriv (fun u : ℝ ↦ E (k + u • v) i) s} ∩
        Set.Ioc 0 Real.pi) := by
  obtain ⟨i, hi, -⟩ := h.exists_interval 0 (Real.pi • v)
  have he := le_of_mul_le_mul_left (ht.trans hi) (Nat.cast_pos.2 (Fintype.card_pos (α := Q)))
  refine ⟨i, fun k hk ↦ ?_⟩
  let f (s : ℝ) := E (k + s • v) i
  have hf (x y : ℝ) : |f x - f y| ≤ C * r * dist x y := by
    refine (hl _ _ i).trans (le_of_eq ?_)
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, dist_eq_norm]
  have hk' : C * r * ‖k‖ ≤ δ * r := by
    rw [mul_right_comm, mul_comm C ‖k‖]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).1 hk) hr.le
  have h₁ : E k i - E 0 i ≤ δ * r := (le_of_abs_le (hl _ _ i)).trans (by
    rwa [dist_zero_right])
  have h₂ : E (Real.pi • v) i - E (k + Real.pi • v) i ≤ δ * r := by
    refine (le_of_abs_le (hl _ _ i)).trans ?_
    rwa [dist_comm, dist_eq_norm, add_sub_cancel_right]
  have hm : 2 * δ * r ≤ f Real.pi - f 0 := by
    simp only [f, zero_smul, add_zero]
    linarith only [he, h₁, h₂]
  have hm' := hm.trans (sub_le_mul_add_measure_deriv Real.pi_pos.le
    (mul_pos hC hr).le (div_pos (mul_pos hδ hr) Real.pi_pos).le hf)
  rw [sub_zero, mul_div_cancel₀ _ Real.pi_pos.ne'] at hm'
  rw [div_le_iff₀ hC]
  apply le_of_mul_le_mul_right _ hr
  rw [mul_assoc]
  linarith only [hm']

end LGT
