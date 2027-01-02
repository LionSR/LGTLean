/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FourierMoment
import LGTLean.Reduction.AnalyticDispersion
import LGTLean.Reduction.BlochLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Absolute continuity of the distributions of energy and velocity

Let `E` be a real function on the torus `𝕋^D` of momenta and `v` its derivative in the direction `j`
with respect to the angle (`IsGroupVelocity E j v`, `LGTLean/Net/FourierMoment.lean`). If along
every circle `r ↦ t + momentumShift j r` the function `E` is real analytic and `v` is not constant,
then the images of the Haar measure under `E` and under `v` are absolutely continuous with respect
to the Lebesgue measure.

On one circle this holds because a nonconstant real analytic function on `ℝ` pulls back null sets to
null sets (`LGTLean/Reduction/AnalyticDispersion.lean`); Fubini's theorem and the invariance of the
Haar measure give the statement on the torus. The file also verifies the two hypotheses: `E` is
analytic if it is the real part of a periodic function holomorphic in the strip
`momentumStrip (1/16)`, and `v` is not constant if `|v - a sin k_j| ≤ C < a`.

## Main results

* `LGT.IsGroupVelocity.quasiMeasurePreserving`.
* `LGT.analyticOnNhd_shift`, `LGT.nonconstant_velocity_of_sin`.
-/

open Filter ManyBody MeasureTheory Set Topology UnitAddTorus

noncomputable section

namespace LGT

/-- If `F` is holomorphic in the strip and `v` is an entire curve that maps `ℝ` into the strip, then
`x ↦ Re F(v x)` is real analytic on `ℝ`. -/
theorem analyticOnNhd_dispersion_line {D : ℕ} {F : (Fin D → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (momentumStrip (1 / 16))) {v : ℂ → Fin D → ℂ}
    (hv : Differentiable ℂ v) (hr : ∀ x : ℝ, v x ∈ momentumStrip (1 / 16)) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ (F (v x)).re) univ := by
  intro x _
  refine AnalyticAt.re_ofReal (f := F ∘ v) (Complex.analyticAt_iff_eventually_differentiableAt.2 ?_)
  filter_upwards [hv.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_momentumStrip _).mem_nhds (hr x))] with z hz
  exact (hF.differentiableAt ((isOpen_momentumStrip _).mem_nhds hz)).comp _ (hv z)

/-- If along every circle in the direction `j` the measurable function `f` pulls back Lebesgue null
sets to null sets, then it pulls them back to null sets of the Haar measure on the torus. -/
theorem quasiMeasurePreserving_of_orbits {D : ℕ} {f : UnitAddTorus (Fin D) → ℝ}
    (hf : Measurable f) (j : Fin D)
    (h : ∀ t, QuasiMeasurePreserving (fun r ↦ f (t + momentumShift j r)) volume volume) :
    QuasiMeasurePreserving f (momentumMeasure D) volume := by
  refine ⟨hf.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h₀ ↦ ?_⟩
  have hm := (continuous_momentumShift j).measurable
  let A := (fun p : UnitAddTorus (Fin D) × ℝ ↦ f (p.1 + momentumShift j p.2)) ⁻¹' s
  have hA : MeasurableSet A := (hf.comp (measurable_fst.add (hm.comp measurable_snd))) hs
  have h₁ : ((momentumMeasure D).prod volume) A = 0 :=
    Measure.measure_prod_null_of_ae_null hA (Eventually.of_forall fun t ↦ (h t).preimage_null h₀)
  have he (r : ℝ) : momentumMeasure D ((fun t ↦ (t, r)) ⁻¹' A) =
      momentumMeasure D (f ⁻¹' s) :=
    (measurePreserving_add_right (momentumMeasure D) (momentumShift j r)).measure_preimage
      (hf hs).nullMeasurableSet
  rw [Measure.prod_apply_symm hA] at h₁
  simp_rw [he] at h₁
  rw [lintegral_const] at h₁
  rw [Measure.map_apply hf hs]
  exact (mul_eq_zero.mp h₁).resolve_right (NeZero.ne _)

/-- For a periodic function `F` holomorphic in the strip, `r ↦ Re F` along the circle in the
direction `j` through any point is real analytic. -/
theorem analyticOnNhd_shift {D : ℕ} {F : (Fin D → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (momentumStrip (1 / 16)))
    (hp : ∀ k (n : Fin D → ℤ), F (fun i ↦ k i + 2 * Real.pi * n i) = F k)
    (t : UnitAddTorus (Fin D)) (j : Fin D) :
    AnalyticOnNhd ℝ (fun r ↦ (F fun i ↦ physicalMomentum (t + momentumShift j r) i).re) univ := by
  let w := fun z : ℂ ↦ (fun i ↦ (physicalMomentum t i : ℂ)) + Pi.single j z
  have hd : Differentiable ℂ w := by
    refine differentiable_pi.mpr fun i ↦ ?_
    by_cases hi : i = j
    · subst i
      simp only [w, Pi.add_apply, Pi.single_eq_same]
      fun_prop
    · simp [w, Pi.single_eq_of_ne hi]
  have hr (r : ℝ) : w r = fun i ↦ ((physicalMomentum t + (Pi.single j r : Fin D → ℝ)) i : ℂ) := by
    ext i
    by_cases hi : i = j <;> simp [w, hi]
  have he (r : ℝ) : (F fun i ↦ physicalMomentum (t + momentumShift j r) i).re = (F (w r)).re := by
    obtain ⟨n, hn⟩ := physicalMomentum_add_shift t j r
    rw [funext hn, hr]
    push_cast
    rw [hp]
  simp_rw [he]
  exact analyticOnNhd_dispersion_line hF hd (fun r ↦ (hr r).symm ▸ ofReal_mem_momentumStrip _)

/-- **Absolute continuity of energy and velocity.** If `E` is real analytic and its angular
derivative `v` is not constant along every circle in the direction `j`, then `E` and `v` pull back
Lebesgue null sets to null sets of the Haar measure. -/
theorem IsGroupVelocity.quasiMeasurePreserving {D : ℕ} {E v : UnitAddTorus (Fin D) → ℝ}
    {j : Fin D} (h : IsGroupVelocity E j v)
    (ha : ∀ t, AnalyticOnNhd ℝ (fun r ↦ E (t + momentumShift j r)) univ)
    (hne : ∀ t, ∃ a b, v (t + momentumShift j a) ≠ v (t + momentumShift j b)) :
    QuasiMeasurePreserving E (momentumMeasure D) volume ∧
      QuasiMeasurePreserving v (momentumMeasure D) volume := by
  constructor
  · apply quasiMeasurePreserving_of_orbits h.measurable j
    intro t
    obtain ⟨a, b, hab⟩ := hne t
    obtain ⟨x, y, hxy⟩ : ∃ x y, E (t + momentumShift j x) ≠ E (t + momentumShift j y) := by
      by_contra! hf
      have hz (r) : v (t + momentumShift j r) = 0 := by
        rw [← (h.deriv t r).deriv, funext (fun u ↦ hf u 0), deriv_const]
      exact hab ((hz _).trans (hz _).symm)
    exact quasiMeasurePreserving_of_analytic (ha t) hxy
  · apply quasiMeasurePreserving_of_orbits h.measurable_deriv j
    intro t
    obtain ⟨a, b, hab⟩ := hne t
    have hv : AnalyticOnNhd ℝ (fun r ↦ v (t + momentumShift j r)) univ := by
      rw [← funext fun r ↦ (h.deriv t r).deriv]
      exact (ha t).deriv
    exact quasiMeasurePreserving_of_analytic hv hab

/-- If `|v t - A sin k_j| ≤ C` with `C < A`, then `v` takes two different values on every circle in
the direction `j`. -/
theorem nonconstant_velocity_of_sin {D : ℕ} {v : UnitAddTorus (Fin D) → ℝ} {A C : ℝ}
    {j : Fin D} (hc : C < A) (he : ∀ t, |v t - A * Real.sin (physicalMomentum t j)| ≤ C)
    (t : UnitAddTorus (Fin D)) :
    ∃ a b, v (t + momentumShift j a) ≠ v (t + momentumShift j b) := by
  have h (x : ℝ) : |v (t + momentumShift j (x - physicalMomentum t j)) - A * Real.sin x| ≤ C := by
    have h₁ := he (t + momentumShift j (x - physicalMomentum t j))
    obtain ⟨n, hn⟩ := physicalMomentum_add_shift t j (x - physicalMomentum t j)
    rwa [hn, Pi.add_apply, Pi.single_eq_same, add_sub_cancel, mul_comm _ (n j : ℝ),
      Real.sin_add_int_mul_two_pi] at h₁
  have hp := (abs_le.mp (h (Real.pi / 2))).1
  have hm := (abs_le.mp (h (-(Real.pi / 2)))).2
  rw [Real.sin_pi_div_two, mul_one] at hp
  rw [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at hm
  exact ⟨_, _, ne_of_gt (show v (t + momentumShift j (Real.pi / 2 - physicalMomentum t j)) >
    v (t + momentumShift j (-(Real.pi / 2) - physicalMomentum t j)) by linarith)⟩

end LGT

end
