/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FourierMoment
import LGTLean.Reduction.DispersionError

/-!
# The group velocity of a dispersion relation close to two cosines

Let `F` be a `2π`-periodic function of two complex momenta, complex differentiable at the real ones,
let `h ≥ 0`, and suppose that `G(k) = Re F(k) + 2h (cos k₀ + cos k₁)` (`hoppingRemainder F h`)
satisfies `|G(x) - G(y)| ≤ C ‖x - y‖`. The group velocity `v = ∂_j Re F`, with the derivative with
respect to the angle `k_j`, then satisfies

    |v - 2h sin k_j| ≤ C,    |(∫ v²)^{1/2} - √2 h| ≤ C,

where the integral is over the Haar probability measure on the torus of momenta. On this torus,
whose points `t` are represented by `physicalMomentum t ∈ [0, 2π)²`, the derivative is taken along
the translations `momentumShift j`.

## Main definitions

* `LGT.angularDerivative`.

## Main results

* `LGT.exists_groupVelocity`: the velocity and the two bounds.
* `LGT.exists_rms_velocity`: the second bound follows from the first.
-/

open Filter ManyBody MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace

noncomputable section

namespace LGT

/-- The partial derivative of a function of two angles in the direction `j`. -/
def angularDerivative (G : (Fin 2 → ℝ) → ℝ) (j : Fin 2) (k : Fin 2 → ℝ) : ℝ :=
  deriv (fun u : ℝ ↦ G (k + Pi.single j u)) 0

/-- A differentiable function has the derivative `angularDerivative G j k` along the coordinate `j`.
-/
theorem hasDerivAt_angle {G : (Fin 2 → ℝ) → ℝ} (hG : Differentiable ℝ G)
    (j : Fin 2) (k : Fin 2 → ℝ) :
    HasDerivAt (fun u : ℝ ↦ G (k + Pi.single j u)) (angularDerivative G j k) 0 := by
  have hd : Differentiable ℝ (fun r : ℝ ↦ k + Pi.single j r) := by
    refine differentiable_pi.mpr fun i ↦ ?_
    by_cases hi : i = j
    · subst i
      simp only [Pi.add_apply, Pi.single_eq_same]
      fun_prop
    · simp [Pi.single_eq_of_ne hi]
  exact (hG.comp hd 0).hasDerivAt

theorem measurable_angularDerivative {G : (Fin 2 → ℝ) → ℝ} (hG : Differentiable ℝ G) (j : Fin 2) :
    Measurable (angularDerivative G j) := by
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ))
    (f := fun r k ↦ r⁻¹ * (G (k + Pi.single j r) - G k)) (fun r ↦ ?_) ?_
  · exact measurable_const.mul ((hG.continuous.measurable.comp
      (measurable_id.add_const _)).sub hG.continuous.measurable)
  · apply tendsto_pi_nhds.mpr
    intro k
    simpa using (hasDerivAt_angle hG j k).tendsto_slope_zero_right

/-- For a differentiable periodic function `G`, the function `G ∘ physicalMomentum` on the torus is
differentiable along the translations in the direction `j`, also where the representative in
`[0, 2π)²` jumps. -/
theorem hasDerivAt_shift {G : (Fin 2 → ℝ) → ℝ} (hG : Differentiable ℝ G)
    (hp : ∀ k (n : Fin 2 → ℤ), G (fun i ↦ k i + 2 * Real.pi * n i) = G k)
    (j : Fin 2) (t : UnitAddTorus (Fin 2)) (r : ℝ) :
    HasDerivAt (fun s ↦ G (physicalMomentum (t + momentumShift j s)))
      (angularDerivative G j (physicalMomentum (t + momentumShift j r))) r := by
  have h₁ := (hasDerivAt_angle hG j (physicalMomentum (t + momentumShift j r))).comp_of_eq r
    ((hasDerivAt_id' r).sub_const r) (by simp)
  rw [mul_one] at h₁
  refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  obtain ⟨n, hn⟩ := physicalMomentum_add_shift (t + momentumShift j r) j (s - r)
  rw [add_assoc, ← momentumShift_add, add_sub_cancel] at hn
  dsimp only [Function.comp_apply]
  rw [funext hn]
  exact hp _ n

/-- The derivative of `cos k₀ + cos k₁` in the direction `j` is `-sin k_j`. -/
theorem hasDerivAt_cosSum (k : Fin 2 → ℝ) (j : Fin 2) :
    HasDerivAt (fun u : ℝ ↦
      Real.cos ((k + (Pi.single j u : Fin 2 → ℝ)) 0) +
        Real.cos ((k + (Pi.single j u : Fin 2 → ℝ)) 1)) (-Real.sin (k j)) 0 := by
  fin_cases j
  · simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (k 0)).cos.add_const (Real.cos (k 1)))
  · simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (k 1)).cos.const_add (Real.cos (k 0)))

private theorem abs_sub_deriv_le {f g : ℝ → ℝ} {x y C : ℝ} (a : ℝ) (hC : 0 ≤ C)
    (hf : HasDerivAt f x 0) (hg : HasDerivAt g (-y) 0)
    (h : ∀ r, |f r + a * g r - (f 0 + a * g 0)| ≤ C * ‖r‖) : |x - a * y| ≤ C := by
  have hd := hf.add (hg.const_mul a)
  rw [mul_neg, ← sub_eq_add_neg] at hd
  rw [← Real.norm_eq_abs, ← hd.deriv]
  refine norm_deriv_le_of_lip' hC (Eventually.of_forall fun r ↦ ?_)
  rw [sub_zero, Real.norm_eq_abs]
  exact h r

/-- If `Re F` is differentiable at real momenta and `hoppingRemainder F h` is Lipschitz with the
constant `C`, then `|∂_j Re F - 2h sin k_j| ≤ C`. -/
theorem angularDerivative_error {F : (Fin 2 → ℂ) → ℂ} {h C : ℝ}
    (hC : 0 ≤ C) (hF : Differentiable ℝ (fun k : Fin 2 → ℝ ↦ (F fun i ↦ k i).re))
    (hb : ∀ x y, |hoppingRemainder F h x - hoppingRemainder F h y| ≤ C * ‖x - y‖)
    (j : Fin 2) (k : Fin 2 → ℝ) :
    |angularDerivative (fun k : Fin 2 → ℝ ↦ (F fun i ↦ k i).re) j k -
      2 * h * Real.sin (k j)| ≤ C := by
  refine abs_sub_deriv_le _ hC (hasDerivAt_angle hF j k) (hasDerivAt_cosSum k j) (fun r ↦ ?_)
  rw [Pi.single_zero, add_zero]
  have H := hb (k + Pi.single j r) k
  rw [add_sub_cancel_left, Pi.norm_single] at H
  exact H

private theorem norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → ℝ} (hv : MemLp v 2 μ) : ‖hv.toLp v‖ ^ 2 = ∫ t, v t ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- If `h ≥ 0` and `|v - 2h sin k_j| ≤ C` everywhere, the root mean square of `v` over the torus
differs from `√2 h` by at most `C`. -/
theorem exists_rms_velocity {D : ℕ} {v : UnitAddTorus (Fin D) → ℝ} {h C : ℝ}
    (hv : Measurable v) (j : Fin D) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (he : ∀ t, |v t - 2 * h * Real.sin (physicalMomentum t j)| ≤ C) :
    ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = (∫ t, v t ^ 2 ∂momentumMeasure D) ∧
      |s - Real.sqrt 2 * h| ≤ C := by
  let w := fun t : UnitAddTorus (Fin D) ↦ 2 * h * Real.sin (physicalMomentum t j)
  have hw : Measurable w := measurable_const.mul (Real.continuous_sin.measurable.comp
    ((measurable_pi_apply j).comp measurable_physicalMomentum))
  have h₁ (t) : |w t| ≤ 2 * h := by
    dsimp only [w]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * h by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have h₂ (t) : |v t| ≤ C + 2 * h := by
    have h₀ := (abs_sub_abs_le_abs_sub (v t) (w t)).trans (he t)
    linarith [h₁ t]
  have hV : MemLp v 2 (momentumMeasure D) := .of_bound hv.aestronglyMeasurable _
    (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).le.trans (h₂ t))
  have hW : MemLp w 2 (momentumMeasure D) := .of_bound hw.aestronglyMeasurable _
    (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).le.trans (h₁ t))
  have h₃ : ‖hW.toLp w‖ = Real.sqrt 2 * h := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_toLp_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    simp only [w, mul_pow, integral_const_mul, integral_sin_sq_momentum]
    ring
  refine ⟨_, norm_nonneg _, norm_toLp_sq hV, ?_⟩
  rw [← h₃]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have hc : ‖Lp.const 2 (momentumMeasure D) C‖ = C := by
    rw [Lp.norm_const _ _ _ (by norm_num), probReal_univ, Real.one_rpow, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hC]
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hc.le
  filter_upwards [Lp.coeFn_sub (hV.toLp v) (hW.toLp w), hV.coeFn_toLp, hW.coeFn_toLp,
    Lp.coeFn_const 2 (momentumMeasure D) C] with t ht ht' ht'' hc'
  rw [ht, Pi.sub_apply, ht', ht'', hc', Function.const_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hC]
  exact he t

/-- **The group velocity.** If `h ≥ 0`, `F` is complex differentiable at real momenta, periodic, and
`hoppingRemainder F h` is Lipschitz with the constant `C`, then `Re F` has a group velocity `v` in
the direction `j` with `|v - 2h sin k_j| ≤ C`, and its root mean square differs from `√2 h` by at
most `C`. -/
theorem exists_groupVelocity {F : (Fin 2 → ℂ) → ℂ} {h C : ℝ}
    (hd : ∀ k : Fin 2 → ℝ, DifferentiableAt ℂ F (fun i ↦ k i))
    (hp : ∀ k (n : Fin 2 → ℤ), F (fun i ↦ k i + 2 * Real.pi * n i) = F k)
    (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hb : ∀ x y, |hoppingRemainder F h x - hoppingRemainder F h y| ≤ C * ‖x - y‖)
    (j : Fin 2) :
    ∃ (v : UnitAddTorus (Fin 2) → ℝ) (s : ℝ),
      IsGroupVelocity (fun t ↦ (F fun i ↦ physicalMomentum t i).re) j v ∧
      (∀ t, |v t - 2 * h * Real.sin (physicalMomentum t j)| ≤ C) ∧
      0 ≤ s ∧ s ^ 2 = (∫ t, v t ^ 2 ∂momentumMeasure 2) ∧ |s - Real.sqrt 2 * h| ≤ C := by
  let G := fun k : Fin 2 → ℝ ↦ (F fun i ↦ k i).re
  have hi : Differentiable ℝ (fun k : Fin 2 → ℝ ↦ fun i ↦ (k i : ℂ)) :=
    differentiable_pi.mpr fun i ↦ Complex.ofRealCLM.differentiable.comp (differentiable_apply i)
  have hG : Differentiable ℝ G :=
    fun k ↦ Complex.reCLM.differentiableAt.comp k (((hd k).restrictScalars ℝ).comp k (hi k))
  have hper (k : Fin 2 → ℝ) (n : Fin 2 → ℤ) : G (fun i ↦ k i + 2 * Real.pi * n i) = G k := by
    dsimp [G]
    push_cast
    rw [hp]
  let v := fun t ↦ angularDerivative G j (physicalMomentum t)
  have hv : Measurable v := (measurable_angularDerivative hG j).comp measurable_physicalMomentum
  have he (t) : |v t - 2 * h * Real.sin (physicalMomentum t j)| ≤ C :=
    angularDerivative_error hC hG hb j (physicalMomentum t)
  obtain ⟨s, hs⟩ := exists_rms_velocity hv j hh hC he
  refine ⟨v, s, ⟨hG.continuous.measurable.comp measurable_physicalMomentum, hv, ?_,
    hasDerivAt_shift hG hper j⟩, he, hs⟩
  refine ⟨C + 2 * h, fun t ↦ ?_⟩
  have h₀ := (abs_sub_abs_le_abs_sub _ _).trans (he t)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * h by positivity)] at h₀
  linarith [mul_le_of_le_one_right (show 0 ≤ 2 * h by positivity)
    (Real.abs_sin_le_one (physicalMomentum t j))]

end LGT

end
