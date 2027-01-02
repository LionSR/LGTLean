/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MomentumShift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The second moment of a freely evolving particle on a lattice

Let `E` be a real function on the momentum torus `(ℝ/ℤ)^D`, the dispersion relation of a particle on
`ℤ^D`. A particle that starts at the site `0` has at the time `u` the wave function in momentum
space `e^{-i u E}`, and its amplitude at the site `z` is the Fourier coefficient

`ψ_u(z) = ∫ e^{2π i z·t} e^{-i u E(t)} dt` (`LGT.siteAmplitude`).

Let `v` be the derivative of `E` with respect to the angle `2π t_j`, assumed to exist everywhere
along the circles in the direction `j`, and to be bounded and measurable
(`LGT.IsGroupVelocity E j v`). Then, for every `u`,

`∑_z (z_j)² |ψ_u(z)|² = u² ∫ v(t)² dt`.

The sum converges, and no approximation for large `u` is involved. Differentiating the Fourier
coefficient of a translated function gives the coefficient `-i z_j ψ_u(z)` of the derivative, and
the result is Parseval's identity for this derivative.

## Main results

* `LGT.hasSum_siteAmplitude`: Parseval's identity.
* `LGT.siteAmplitude_deriv`: the Fourier coefficients of a derivative.
* `LGT.IsGroupVelocity.hasSum_secondMoment`: the second moment.
-/

open Filter ManyBody MeasureTheory Topology UnitAddTorus

noncomputable section

namespace LGT

variable {D : ℕ}

/-- The amplitude `∫ e^{2π i z·t} f t dt` at the site `z ∈ ℤ^D` of the function `f` on the momentum
torus. -/
def siteAmplitude (f : UnitAddTorus (Fin D) → ℂ) (z : Fin D → ℤ) : ℂ :=
  ∫ t, mFourier z t * f t ∂momentumMeasure D

/-- Translating `f` by the angle `r` in the direction `j` multiplies the amplitude at `z` by
`e^{-i r z_j}`. -/
theorem siteAmplitude_shift (f : UnitAddTorus (Fin D) → ℂ) (z : Fin D → ℤ) (j : Fin D) (r : ℝ) :
    siteAmplitude (fun t ↦ f (t + momentumShift j r)) z =
      Complex.exp (-Complex.I * z j * r) * siteAmplitude f z := by
  unfold siteAmplitude
  conv_rhs => rw [← integral_add_right_eq_self _ (momentumShift j r), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [mFourier_add_shift, neg_mul, neg_mul, Complex.exp_neg]
  field_simp

/-- **Parseval's identity**: `∑_z |ψ z|² = ∫ |f|²` for the amplitudes `ψ` of a square-integrable
function `f`. -/
theorem hasSum_siteAmplitude {f : UnitAddTorus (Fin D) → ℂ}
    (hf : MemLp f 2 (momentumMeasure D)) :
    HasSum (fun z ↦ ‖siteAmplitude f z‖ ^ 2) (∫ t, ‖f t‖ ^ 2 ∂momentumMeasure D) := by
  have h := (Equiv.neg (Fin D → ℤ)).hasSum_iff.2 (hasSum_sq_mFourierCoeff (hf.toLp f))
  have he (z : Fin D → ℤ) : mFourierCoeff (hf.toLp f) (-z) = siteAmplitude f z := by
    unfold mFourierCoeff siteAmplitude
    rw [neg_neg]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht, smul_eq_mul]
  have hi : (∫ t, ‖hf.toLp f t‖ ^ 2 ∂momentumMeasure D) = ∫ t, ‖f t‖ ^ 2 ∂momentumMeasure D :=
    integral_congr_ae (hf.coeFn_toLp.mono fun _ ht ↦ by simp only [ht])
  rw [← hi]
  exact h.congr_fun fun z ↦ by simp [he]

/-- Let `f` and `g` be bounded and measurable, and let `g` be the derivative of `f` with respect to
the angle in the direction `j`, at every point. Then the amplitude of `g` at `z` is `-i z_j` times
that of `f`. -/
theorem siteAmplitude_deriv {f g : UnitAddTorus (Fin D) → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (hB : ∀ t, ‖f t‖ ≤ B) (hC : ∀ t, ‖g t‖ ≤ C) {j : Fin D}
    (hd : ∀ t r, HasDerivAt (fun s ↦ f (t + momentumShift j s)) (g (t + momentumShift j r)) r)
    (z : Fin D → ℤ) :
    siteAmplitude g z = (-Complex.I * z j) * siteAmplitude f z := by
  let U := fun r t ↦ mFourier z t * f (t + momentumShift j r)
  let V := fun r t ↦ mFourier z t * g (t + momentumShift j r)
  have hm (r) : Measurable (U r) :=
    (mFourier z).continuous.measurable.mul (hf.comp (measurable_id.add_const _))
  have hn : Measurable (V 0) :=
    (mFourier z).continuous.measurable.mul (hg.comp (measurable_id.add_const _))
  have hi : Integrable (U 0) (momentumMeasure D) := by
    refine Integrable.of_bound (hm _).aestronglyMeasurable B (Eventually.of_forall fun t ↦ ?_)
    dsimp only [U]
    rw [norm_mul, mFourier_norm_apply, one_mul]
    exact hB _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := U) (F' := V)
    (bound := fun _ ↦ C) (s := Set.univ) (x₀ := 0) Filter.univ_mem
    (Eventually.of_forall fun r ↦ (hm r).aestronglyMeasurable) hi hn.aestronglyMeasurable
    (Eventually.of_forall fun t r _ ↦ by
      dsimp only [V]
      rw [norm_mul, mFourier_norm_apply, one_mul]
      exact hC _) (integrable_const _) (Eventually.of_forall fun t r _ ↦
        (hd t r).const_mul (mFourier z t))
  have h₁ : HasDerivAt (fun r ↦ siteAmplitude (fun t ↦ f (t + momentumShift j r)) z)
      (siteAmplitude g z) 0 := by
    simpa only [U, V, siteAmplitude, momentumShift_zero, add_zero] using h.2
  simp_rw [siteAmplitude_shift] at h₁
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul
    (-Complex.I * z j)).cexp.mul_const (siteAmplitude f z)
  simpa using h₁.unique h₂

/-- `v` is the derivative of the dispersion relation `E` with respect to the angle in the direction
`j`, and it is bounded and measurable. -/
structure IsGroupVelocity (E : UnitAddTorus (Fin D) → ℝ) (j : Fin D)
    (v : UnitAddTorus (Fin D) → ℝ) : Prop where
  /-- `E` is measurable. -/
  measurable : Measurable E
  /-- `v` is measurable. -/
  measurable_deriv : Measurable v
  /-- `v` is bounded. -/
  bound : ∃ C, ∀ t, |v t| ≤ C
  /-- `v` is the derivative of `E` along every circle in the direction `j`. -/
  deriv : ∀ t r, HasDerivAt (fun s ↦ E (t + momentumShift j s)) (v (t + momentumShift j r)) r

/-- **The second moment of the position**: for the amplitudes `ψ_u` of `e^{-i u E}`, and every real
`u`, `∑_z (z_j)² |ψ_u(z)|² = u² ∫ v²`. At `u = 0` the particle is at the site `0`. -/
theorem IsGroupVelocity.hasSum_secondMoment {E v : UnitAddTorus (Fin D) → ℝ} {j : Fin D}
    (h : IsGroupVelocity E j v) (u : ℝ) :
    HasSum (fun z ↦ (z j : ℝ) ^ 2 *
      ‖siteAmplitude (fun t ↦ Complex.exp (-Complex.I * u * E t)) z‖ ^ 2)
      (u ^ 2 * ∫ t, v t ^ 2 ∂momentumMeasure D) := by
  let f := fun t ↦ Complex.exp (-Complex.I * u * E t)
  let g := fun t ↦ f t * (-Complex.I * u * v t)
  have hf : Measurable f :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h.measurable))
  have hg : Measurable g := hf.mul
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h.measurable_deriv))
  have hfn (t) : ‖f t‖ = 1 := by simp [f, Complex.norm_exp]
  have hgn (t) : ‖g t‖ = |u| * |v t| := by
    simp only [g, norm_mul, hfn, one_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs]
  obtain ⟨C, hC⟩ := h.bound
  have hb (t) : ‖g t‖ ≤ |u| * C := by
    rw [hgn]
    exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg _)
  have hd (t r) : HasDerivAt (fun s ↦ f (t + momentumShift j s))
      (g (t + momentumShift j r)) r :=
    ((h.deriv t r).ofReal_comp.const_mul (-Complex.I * u)).cexp
  have he := siteAmplitude_deriv hf hg (fun t ↦ (hfn t).le) hb hd
  have hsum := hasSum_siteAmplitude (MemLp.of_bound hg.aestronglyMeasurable _
    (Eventually.of_forall hb))
  simp_rw [hgn, mul_pow, sq_abs, integral_const_mul] at hsum
  refine hsum.congr_fun fun z ↦ ?_
  rw [he, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast,
    mul_pow, sq_abs]

end LGT

end
