/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Torelon.MomentumFactor
import LGTLean.Models.Torelon.TemporalIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The reduced one-loop integral of the torelon splitting is positive

For `N ≥ 2` let `s = sin² (π / (2 N))`, `ω = 2 arsinh √s`, the lowest free energy on the twisted
two-torus with `N` sites in each direction (arXiv:2612.00849, `ω_0`), and

`D(q) = ∑_μ 4 sin² (q_μ / 2) = 8 - 2 ∑_μ cos q_μ`

the free inverse propagator. With `q = (θ - i ω / 2, q₂, q₃, q₄)` and
`q' = (θ + i ω / 2, q₂, q₃, q₄ + π / N)`, the momenta of the two lines of the loop up to the sign of
the second, the reduced integral is

`R_N = ∑_{q₃, q₄} ∫∫ (cos q₂ - cos q₃) W(θ, q₄) / (D(q) D(q')) dθ dq₂`,
`W = 4 - √(1 + s) (1 - s) cos θ - √(1 - s) (1 + s) cos (q₄ + π / (2 N))`,

with `θ, q₂ ∈ [-π, π]` and `q₃, q₄` in the half-shifted momenta. It is real and positive
(`exists_loopIntegral_eq`). `LGTLean/Models/Torelon/Splitting.lean` relates it to the splitting.

*Proof.* Insert `1 / (D D') = ∫∫ e^{-t₁ D - t₂ D'} dt₁ dt₂` over `t₁, t₂ > 0`; the real parts of `D`
and `D'` are at least `3 s`. For fixed `t₁, t₂` with `t = t₁ + t₂` the integrand factorizes into

* `∑_{q₃} ∫ (cos q₂ - cos q₃) e^{2 t (cos q₂ + cos q₃)} dq₂ > 0` (`momentumFactor_pos`), and
* a sum over `q₄` of positive exponentials times the integral over `θ`, which is
  `2 π (c I_0(2 ρ) - (1 - s²) (t / ρ) I_1(2 ρ))` with `c ≥ 3 - s` and `ρ ≥ t`, hence positive.
-/

open Finset MeasureTheory
open scoped Interval

namespace LGT.Torelon

/-- `s_N = sin² (π / (2 N))`. -/
noncomputable def sinSq (N : ℕ) : ℝ := Real.sin (Real.pi / (2 * N)) ^ 2

/-- The lowest free energy `ω_0 = 2 arsinh (sin (π / (2 N)))` in lattice units. -/
noncomputable def freeEnergy (N : ℕ) : ℝ := 2 * Real.arsinh (Real.sin (Real.pi / (2 * N)))

/-- The free inverse propagator `∑_μ 4 sin² (q_μ / 2)`. -/
noncomputable def invProp (q₁ q₂ q₃ q₄ : ℂ) : ℂ :=
  8 - 2 * (Complex.cos q₁ + Complex.cos q₂ + Complex.cos q₃ + Complex.cos q₄)

section Constants

variable {N : ℕ}

theorem half_angle_pos (hN : 2 ≤ N) : 0 < Real.pi / (2 * N) := by
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  positivity

theorem half_angle_le (hN : 2 ≤ N) : Real.pi / (2 * N) ≤ Real.pi / 4 := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

theorem sin_half_pos (hN : 2 ≤ N) : 0 < Real.sin (Real.pi / (2 * N)) :=
  Real.sin_pos_of_pos_of_lt_pi (half_angle_pos hN)
    ((half_angle_le hN).trans_lt (by linarith [Real.pi_pos]))

theorem sinSq_pos (hN : 2 ≤ N) : 0 < sinSq N := pow_pos (sin_half_pos hN) 2

theorem sinSq_lt_one (hN : 2 ≤ N) : sinSq N < 1 := by
  have h : 0 < Real.cos (Real.pi / (2 * N)) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [half_angle_pos hN, Real.pi_pos], by linarith [half_angle_le hN, Real.pi_pos]⟩
  have := Real.sin_sq_add_cos_sq (Real.pi / (2 * N))
  unfold sinSq
  nlinarith [pow_pos h 2]

theorem cosh_half_freeEnergy (N : ℕ) : Real.cosh (freeEnergy N / 2) = √(1 + sinSq N) := by
  rw [freeEnergy, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arsinh, sinSq]

theorem sinh_half_freeEnergy (N : ℕ) :
    Real.sinh (freeEnergy N / 2) = Real.sin (Real.pi / (2 * N)) := by
  rw [freeEnergy, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

theorem cosh_freeEnergy (N : ℕ) : Real.cosh (freeEnergy N) = 1 + 2 * sinSq N := by
  rw [show freeEnergy N = 2 * (freeEnergy N / 2) by ring, Real.cosh_two_mul,
    cosh_half_freeEnergy, sinh_half_freeEnergy, Real.sq_sqrt (by unfold sinSq; positivity), sinSq]
  ring

theorem cos_pi_div (N : ℕ) : Real.cos (Real.pi / N) = 1 - 2 * sinSq N := by
  rw [show Real.pi / N = 2 * (Real.pi / (2 * N)) by ring, Real.cos_two_mul, sinSq,
    Real.sin_sq]
  ring

theorem cos_half_angle (hN : 2 ≤ N) : Real.cos (Real.pi / (2 * N)) = √(1 - sinSq N) := by
  rw [sinSq, ← Real.cos_sq', Real.sqrt_sq]
  exact Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [half_angle_pos hN, Real.pi_pos], by linarith [half_angle_le hN, Real.pi_pos]⟩

end Constants

/-- The factor `W` of the reduced integrand. -/
noncomputable def loopWeight (N : ℕ) (θ q₄ : ℝ) : ℝ :=
  4 - √(1 + sinSq N) * (1 - sinSq N) * Real.cos θ -
    √(1 - sinSq N) * (1 + sinSq N) * Real.cos (q₄ + Real.pi / (2 * N))

/-- The reduced one-loop integral `R_N`. -/
noncomputable def loopIntegral (N : ℕ) : ℂ :=
  ∑ j ∈ range N, ∑ l ∈ range N, ∫ q₂ in (-Real.pi)..Real.pi, ∫ θ in (-Real.pi)..Real.pi,
    (((Real.cos q₂ - Real.cos (gridMom N j)) * loopWeight N θ (gridMom N l) : ℝ) : ℂ) /
      (invProp (θ - freeEnergy N / 2 * Complex.I) q₂ (gridMom N j) (gridMom N l) *
        invProp (θ + freeEnergy N / 2 * Complex.I) q₂ (gridMom N j)
          (gridMom N l + Real.pi / N))

/-! ### The propagators -/

theorem re_invProp (θ ω q₂ q₃ q₄ : ℝ) :
    (invProp (θ + ω * Complex.I) q₂ q₃ q₄).re =
      8 - 2 * (Real.cos θ * Real.cosh ω + Real.cos q₂ + Real.cos q₃ + Real.cos q₄) := by
  rw [invProp, Complex.cos_add_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]

section Bounds

variable {N : ℕ}

theorem sqrt_one_add_le (hN : 2 ≤ N) : √(1 + sinSq N) ≤ 1 + sinSq N / 2 := by
  have h := sinSq_pos hN
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- The real part of the first propagator is at least `3 s`. -/
theorem le_re_invProp_left (hN : 2 ≤ N) {j l : ℕ} (hj : j < N) (hl : l < N) (θ q₂ : ℝ) :
    3 * sinSq N ≤ (invProp (θ - freeEnergy N / 2 * Complex.I) q₂ (gridMom N j)
      (gridMom N l)).re := by
  have h := re_invProp θ (-(freeEnergy N / 2)) q₂ (gridMom N j) (gridMom N l)
  rw [Real.cosh_neg, cosh_half_freeEnergy] at h
  push_cast at h
  rw [neg_mul, ← sub_eq_add_neg] at h
  rw [h]
  have h1 := cos_gridMom_le hj
  have h2 := cos_gridMom_le hl
  rw [cos_pi_div] at h1 h2
  have h3 : Real.cos θ * √(1 + sinSq N) ≤ √(1 + sinSq N) :=
    mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.cos_le_one θ)
  linarith [sqrt_one_add_le hN, Real.cos_le_one q₂, sinSq_pos hN]

/-- The real part of the second propagator is at least `3 s`. -/
theorem le_re_invProp_right (hN : 2 ≤ N) {j : ℕ} (hj : j < N) (θ q₂ q₄ : ℝ) :
    3 * sinSq N ≤ (invProp (θ + freeEnergy N / 2 * Complex.I) q₂ (gridMom N j) q₄).re := by
  have h := re_invProp θ (freeEnergy N / 2) q₂ (gridMom N j) q₄
  rw [cosh_half_freeEnergy] at h
  push_cast at h
  rw [h]
  have h1 := cos_gridMom_le hj
  rw [cos_pi_div] at h1
  have h3 : Real.cos θ * √(1 + sinSq N) ≤ √(1 + sinSq N) :=
    mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.cos_le_one θ)
  linarith [sqrt_one_add_le hN, Real.cos_le_one q₂, Real.cos_le_one q₄]

end Bounds

/-! ### The Laplace representation -/

theorem integral_exp_neg_mul_eq_inv {D : ℂ} (hD : 0 < D.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t * D)) = 1 / D := by
  have h := integral_exp_mul_complex_Ioi (a := -D) (by simpa using hD) 0
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have h1 (t : ℝ) : Complex.exp (-(t * D)) = Complex.exp (-D * t) := by congr 1; ring
  simp only [h1, h]
  simp [neg_div_neg_eq]

/-- `1 / (D D') = ∫∫ e^{-t₁ D - t₂ D'}` over the positive quadrant. -/
theorem integral_laplace_eq {D D' : ℂ} (hD : 0 < D.re) (hD' : 0 < D'.re) :
    ∫ τ : ℝ × ℝ, Complex.exp (-(τ.1 * D)) * Complex.exp (-(τ.2 * D'))
      ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) =
        1 / (D * D') := by
  rw [integral_prod_mul (fun t : ℝ ↦ Complex.exp (-(t * D))) fun t : ℝ ↦ Complex.exp (-(t * D')),
    integral_exp_neg_mul_eq_inv hD, integral_exp_neg_mul_eq_inv hD']
  field_simp

/-- The integral over the temporal momentum for fixed Laplace parameters. -/
theorem integral_temporal {N : ℕ} (hN : 2 ≤ N) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (c : ℝ) :
    ∃ r : ℝ, (c - (1 - sinSq N ^ 2)) * r ≤
        (∫ θ in (-Real.pi)..Real.pi,
          (((c - √(1 + sinSq N) * (1 - sinSq N) * Real.cos θ : ℝ) : ℂ) *
            Complex.exp (2 * t₁ * Complex.cos (θ - freeEnergy N / 2 * Complex.I) +
              2 * t₂ * Complex.cos (θ + freeEnergy N / 2 * Complex.I)))).re ∧ 0 < r ∧
      (∫ θ in (-Real.pi)..Real.pi,
          (((c - √(1 + sinSq N) * (1 - sinSq N) * Real.cos θ : ℝ) : ℂ) *
            Complex.exp (2 * t₁ * Complex.cos (θ - freeEnergy N / 2 * Complex.I) +
              2 * t₂ * Complex.cos (θ + freeEnergy N / 2 * Complex.I)))).im = 0 := by
  set s := sinSq N with hs
  set η := freeEnergy N / 2 with hη
  set A := √(1 + s) with hA
  have hs0 : 0 < s := sinSq_pos hN
  have hs1 : s < 1 := sinSq_lt_one hN
  have hAsq : A ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  have hcosh : Real.cosh η = A := cosh_half_freeEnergy N
  set a := t₁ * Real.exp η + t₂ * Real.exp (-η) with ha
  set b := t₁ * Real.exp (-η) + t₂ * Real.exp η with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hab : a + b = 2 * (t₁ + t₂) * A := by
    rw [← hcosh, Real.cosh_eq, ha, hb]; ring
  have hee : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
  have hprod : (t₁ + t₂) ^ 2 ≤ a * b := by
    have h1 : a * b = (t₁ ^ 2 + t₂ ^ 2) * (Real.exp η * Real.exp (-η)) +
        t₁ * t₂ * (Real.exp η ^ 2 + Real.exp (-η) ^ 2) := by rw [ha, hb]; ring
    rw [h1, hee]
    have h2 : 2 ≤ Real.exp η ^ 2 + Real.exp (-η) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp η - Real.exp (-η))]
    nlinarith [mul_pos h₁ h₂]
  set ρ := √(a * b) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (mul_pos ha0 hb0)
  have htρ : t₁ + t₂ ≤ ρ := Real.le_sqrt_of_sq_le hprod
  have hexp (θ : ℝ) : Complex.exp (2 * t₁ * Complex.cos (θ - η * Complex.I) +
      2 * t₂ * Complex.cos (θ + η * Complex.I)) =
        Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I))) := by
    congr 1
    have e1 : Complex.exp ((θ - η * Complex.I) * Complex.I) =
        Complex.exp η * Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; linear_combination (-(η : ℂ)) * Complex.I_sq
    have e2 : Complex.exp (-(θ - η * Complex.I) * Complex.I) =
        Complex.exp (-η) * Complex.exp (-(θ * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; linear_combination (η : ℂ) * Complex.I_sq
    have e3 : Complex.exp ((θ + η * Complex.I) * Complex.I) =
        Complex.exp (-η) * Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; linear_combination (η : ℂ) * Complex.I_sq
    have e4 : Complex.exp (-(θ + η * Complex.I) * Complex.I) =
        Complex.exp η * Complex.exp (-(θ * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; linear_combination (-(η : ℂ)) * Complex.I_sq
    rw [Complex.cos, Complex.cos, e1, e2, e3, e4, ha, hb]
    push_cast
    ring
  have hval : ∫ θ in (-Real.pi)..Real.pi,
      (((c - A * (1 - s) * Real.cos θ : ℝ) : ℂ) *
        Complex.exp (2 * t₁ * Complex.cos (θ - η * Complex.I) +
          2 * t₂ * Complex.cos (θ + η * Complex.I))) =
      ((2 * Real.pi * (c * bessel 0 ρ -
        A * (1 - s) * ((a + b) / (2 * ρ) * bessel 1 ρ)) : ℝ) : ℂ) := by
    have h1 := integral_exp_circle ha0.le hb0.le
    have h2 := integral_cos_mul_exp_circle ha0 hb0
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (a * Complex.exp (θ * Complex.I) +
        b * Complex.exp (-(θ * Complex.I)))) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ : ℂ) *
        Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I))))
        volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    have h3 (θ : ℝ) : (((c - A * (1 - s) * Real.cos θ : ℝ) : ℂ) *
        Complex.exp (2 * t₁ * Complex.cos (θ - η * Complex.I) +
          2 * t₂ * Complex.cos (θ + η * Complex.I))) =
        (c : ℂ) * Complex.exp (a * Complex.exp (θ * Complex.I) +
          b * Complex.exp (-(θ * Complex.I))) - ((A * (1 - s) : ℝ) : ℂ) * ((Real.cos θ : ℂ) *
          Complex.exp (a * Complex.exp (θ * Complex.I) + b * Complex.exp (-(θ * Complex.I)))) := by
      rw [hexp]; push_cast; ring
    simp only [h3]
    rw [intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]
    push_cast
    ring
  have hηc : (η : ℂ) = (freeEnergy N : ℂ) / 2 := by rw [hη]; push_cast; ring
  rw [hηc] at hval
  rw [hval, Complex.ofReal_re, Complex.ofReal_im]
  have hI0 : 0 < bessel 0 ρ := bessel_pos hρ0 0
  have hI1 : bessel 1 ρ ≤ bessel 0 ρ := by
    have h := two_mul_add_mul_bessel_succ_le hρ0 0
    simp only [Nat.cast_zero, add_zero, zero_add] at h
    exact le_of_mul_le_mul_left h (by positivity)
  refine ⟨2 * Real.pi * bessel 0 ρ, ?_, by positivity, rfl⟩
  have h4 : A * (1 - s) * ((a + b) / (2 * ρ) * bessel 1 ρ) ≤ (1 - s ^ 2) * bessel 0 ρ := by
    have h5 : A * (1 - s) * ((a + b) / (2 * ρ) * bessel 1 ρ) =
        (1 - s ^ 2) * ((t₁ + t₂) / ρ * bessel 1 ρ) := by
      rw [hab]
      field_simp
      linear_combination (bessel 1 ρ * (1 - s)) * hAsq
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ (by nlinarith)
    calc (t₁ + t₂) / ρ * bessel 1 ρ ≤ 1 * bessel 1 ρ :=
          mul_le_mul_of_nonneg_right ((div_le_one hρ0).mpr htρ) (bessel_nonneg hρ0.le 1)
      _ ≤ bessel 0 ρ := by rw [one_mul]; exact hI1
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * Real.pi)
  linarith

/-! ### Positivity -/

/-- The measure on the noncompact momenta. -/
noncomputable abbrev momMeasure : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)

/-- The measure on the Laplace parameters. -/
noncomputable abbrev laplaceMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

section Positivity

variable {N : ℕ}

/-- The first propagator as a function of the momenta `(q₂, θ)`. -/
noncomputable def propLeft (N j l : ℕ) (q : ℝ × ℝ) : ℂ :=
  invProp (q.2 - freeEnergy N / 2 * Complex.I) q.1 (gridMom N j) (gridMom N l)

/-- The second propagator as a function of the momenta `(q₂, θ)`. -/
noncomputable def propRight (N j l : ℕ) (q : ℝ × ℝ) : ℂ :=
  invProp (q.2 + freeEnergy N / 2 * Complex.I) q.1 (gridMom N j) (gridMom N l + Real.pi / N)

/-- The numerator of the reduced integrand as a function of `(q₂, θ)`. -/
noncomputable def loopNum (N j l : ℕ) (q : ℝ × ℝ) : ℝ :=
  (Real.cos q.1 - Real.cos (gridMom N j)) * loopWeight N q.2 (gridMom N l)

/-- The integrand with the Laplace parameters. -/
noncomputable def laplaceIntegrand (N j l : ℕ) (q τ : ℝ × ℝ) : ℂ :=
  (loopNum N j l q : ℂ) * (Complex.exp (-(τ.1 * propLeft N j l q)) *
    Complex.exp (-(τ.2 * propRight N j l q)))

theorem continuous_laplaceIntegrand (N j l : ℕ) :
    Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ laplaceIntegrand N j l x.1 x.2 := by
  unfold laplaceIntegrand loopNum loopWeight propLeft propRight invProp
  fun_prop

theorem abs_loopNum_le (N j l : ℕ) (q : ℝ × ℝ) :
    |loopNum N j l q| ≤ 2 * (4 + |√(1 + sinSq N) * (1 - sinSq N)| +
      |√(1 - sinSq N) * (1 + sinSq N)|) := by
  rw [loopNum, abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_two
  · refine (abs_sub _ _).trans ?_
    linarith [Real.abs_cos_le_one q.1, Real.abs_cos_le_one (gridMom N j)]
  · unfold loopWeight
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (by norm_num) ?_)) ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem integrable_laplaceIntegrand (hN : 2 ≤ N) {j l : ℕ} (hj : j < N) (hl : l < N) :
    Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ laplaceIntegrand N j l x.1 x.2)
      ((momMeasure.prod momMeasure).prod (laplaceMeasure.prod laplaceMeasure)) := by
  set δ := 3 * sinSq N with hδ
  have hδ0 : 0 < δ := by have := sinSq_pos hN; positivity
  set K := 2 * (4 + |√(1 + sinSq N) * (1 - sinSq N)| + |√(1 - sinSq N) * (1 + sinSq N)|)
  have hexp : Integrable (fun t : ℝ ↦ Real.exp (-δ * t)) laplaceMeasure :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hg : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
      K * (Real.exp (-δ * x.2.1) * Real.exp (-δ * x.2.2)))
      ((momMeasure.prod momMeasure).prod (laplaceMeasure.prod laplaceMeasure)) :=
    (integrable_const K).mul_prod (hexp.mul_prod hexp)
  refine hg.mono' (continuous_laplaceIntegrand N j l).aestronglyMeasurable ?_
  have hae : ∀ᵐ x : (ℝ × ℝ) × (ℝ × ℝ) ∂((momMeasure.prod momMeasure).prod
      (laplaceMeasure.prod laplaceMeasure)), 0 < x.2.1 ∧ 0 < x.2.2 := by
    have h1 : ∀ᵐ τ : ℝ × ℝ ∂(laplaceMeasure.prod laplaceMeasure), 0 < τ.1 ∧ 0 < τ.2 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun _ h ↦ h
    exact Measure.quasiMeasurePreserving_snd.ae h1
  filter_upwards [hae] with x hx
  rw [laplaceIntegrand, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.norm_exp]
  refine mul_le_mul (abs_loopNum_le N j l x.1) (mul_le_mul ?_ ?_ (Real.exp_pos _).le
    (Real.exp_pos _).le) (by positivity) (by positivity)
  · refine Real.exp_le_exp.mpr ?_
    have h := le_re_invProp_left hN hj hl x.1.2 x.1.1
    rw [Complex.neg_re, Complex.re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left h hx.1.le
    unfold propLeft
    linarith
  · refine Real.exp_le_exp.mpr ?_
    have h := le_re_invProp_right hN hj x.1.2 x.1.1 (gridMom N l + Real.pi / N)
    push_cast at h
    rw [Complex.neg_re, Complex.re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left h hx.2.le
    unfold propRight
    linarith

/-- One term of the reduced integral as an integral over the Laplace parameters. -/
theorem integral_term_eq (hN : 2 ≤ N) {j l : ℕ} (hj : j < N) (hl : l < N) :
    ∫ q₂ in (-Real.pi)..Real.pi, ∫ θ in (-Real.pi)..Real.pi,
      (((Real.cos q₂ - Real.cos (gridMom N j)) * loopWeight N θ (gridMom N l) : ℝ) : ℂ) /
        (invProp (θ - freeEnergy N / 2 * Complex.I) q₂ (gridMom N j) (gridMom N l) *
          invProp (θ + freeEnergy N / 2 * Complex.I) q₂ (gridMom N j)
            (gridMom N l + Real.pi / N)) =
      ∫ τ, ∫ q, laplaceIntegrand N j l q τ ∂(momMeasure.prod momMeasure)
        ∂(laplaceMeasure.prod laplaceMeasure) := by
  have hI := integrable_laplaceIntegrand hN hj hl
  have hs := sinSq_pos hN
  have hD (q : ℝ × ℝ) : 0 < (propLeft N j l q).re :=
    lt_of_lt_of_le (by positivity) (le_re_invProp_left hN hj hl q.2 q.1)
  have hD' (q : ℝ × ℝ) : 0 < (propRight N j l q).re := by
    have h := le_re_invProp_right hN hj q.2 q.1 (gridMom N l + Real.pi / N)
    push_cast at h
    exact lt_of_lt_of_le (by positivity) h
  have hinner (q : ℝ × ℝ) : ∫ τ, laplaceIntegrand N j l q τ
      ∂(laplaceMeasure.prod laplaceMeasure) =
        (loopNum N j l q : ℂ) / (propLeft N j l q * propRight N j l q) := by
    unfold laplaceIntegrand
    rw [integral_const_mul, integral_laplace_eq (hD q) (hD' q), mul_one_div]
  rw [← integral_integral_swap hI]
  simp only [hinner]
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : Integrable (fun q : ℝ × ℝ ↦ (loopNum N j l q : ℂ) /
      (propLeft N j l q * propRight N j l q)) (momMeasure.prod momMeasure) := by
    have h := hI.integral_prod_left
    simpa only [hinner] using h
  rw [integral_prod _ hint, intervalIntegral.integral_of_le hle]
  refine integral_congr_ae (.of_forall fun q₂ ↦ ?_)
  simp only [intervalIntegral.integral_of_le hle]
  rfl

/-- **For fixed Laplace parameters the sum over the compact momenta is real and positive.** -/
theorem exists_sum_laplace_eq (hN : 2 ≤ N) {τ : ℝ × ℝ} (h₁ : 0 < τ.1) (h₂ : 0 < τ.2) :
    ∃ r : ℝ, 0 < r ∧ ∑ j ∈ range N, ∑ l ∈ range N,
      ∫ q, laplaceIntegrand N j l q τ ∂(momMeasure.prod momMeasure) = (r : ℂ) := by
  obtain ⟨t₁, t₂⟩ := τ
  simp only at h₁ h₂
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  set s := sinSq N with hs
  have hs0 : 0 < s := sinSq_pos hN
  have hs1 : s < 1 := sinSq_lt_one hN
  let c : ℕ → ℝ := fun l ↦
    4 - √(1 - s) * (1 + s) * Real.cos (gridMom N l + Real.pi / (2 * N))
  let F : ℕ → ℝ := fun j ↦ ∫ q in (-Real.pi)..Real.pi, (Real.cos q - Real.cos (gridMom N j)) *
    Real.exp (2 * (t₁ + t₂) * (Real.cos q + Real.cos (gridMom N j)))
  let e : ℕ → ℝ := fun l ↦ Real.exp (-(8 * (t₁ + t₂)) + 2 * t₁ * Real.cos (gridMom N l) +
    2 * t₂ * Real.cos (gridMom N l + Real.pi / N))
  let J : ℕ → ℂ := fun l ↦ ∫ θ in (-Real.pi)..Real.pi,
    (((c l - √(1 + s) * (1 - s) * Real.cos θ : ℝ) : ℂ) *
      Complex.exp (2 * t₁ * Complex.cos (θ - freeEnergy N / 2 * Complex.I) +
        2 * t₂ * Complex.cos (θ + freeEnergy N / 2 * Complex.I)))
  have hfac (j l : ℕ) : ∫ q, laplaceIntegrand N j l q (t₁, t₂) ∂(momMeasure.prod momMeasure) =
      (F j : ℂ) * ((e l : ℂ) * J l) := by
    have h1 (q : ℝ × ℝ) : laplaceIntegrand N j l q (t₁, t₂) =
        (((Real.cos q.1 - Real.cos (gridMom N j)) *
          Real.exp (2 * (t₁ + t₂) * (Real.cos q.1 + Real.cos (gridMom N j))) : ℝ) : ℂ) *
        ((e l : ℂ) * (((c l - √(1 + s) * (1 - s) * Real.cos q.2 : ℝ) : ℂ) *
          Complex.exp (2 * t₁ * Complex.cos (q.2 - freeEnergy N / 2 * Complex.I) +
            2 * t₂ * Complex.cos (q.2 + freeEnergy N / 2 * Complex.I)))) := by
      have h2 : Complex.exp (-(t₁ * propLeft N j l q)) * Complex.exp (-(t₂ * propRight N j l q)) =
          (Real.exp (2 * (t₁ + t₂) * (Real.cos q.1 + Real.cos (gridMom N j))) : ℂ) * ((e l : ℂ) *
            Complex.exp (2 * t₁ * Complex.cos (q.2 - freeEnergy N / 2 * Complex.I) +
              2 * t₂ * Complex.cos (q.2 + freeEnergy N / 2 * Complex.I))) := by
        simp only [e]
        rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add]
        congr 1
        unfold propLeft propRight invProp
        push_cast
        ring
      rw [laplaceIntegrand, h2, loopNum]
      have h3 : loopWeight N q.2 (gridMom N l) = c l - √(1 + s) * (1 - s) * Real.cos q.2 := by
        simp only [loopWeight, c, ← hs]; ring
      rw [h3]
      push_cast
      ring
    simp only [h1]
    rw [integral_prod_mul (fun q₂ : ℝ ↦ (((Real.cos q₂ - Real.cos (gridMom N j)) *
      Real.exp (2 * (t₁ + t₂) * (Real.cos q₂ + Real.cos (gridMom N j))) : ℝ) : ℂ)) fun θ : ℝ ↦
        ((e l : ℂ) * (((c l - √(1 + s) * (1 - s) * Real.cos θ : ℝ) : ℂ) *
          Complex.exp (2 * t₁ * Complex.cos (θ - freeEnergy N / 2 * Complex.I) +
            2 * t₂ * Complex.cos (θ + freeEnergy N / 2 * Complex.I)))),
      integral_const_mul, integral_complex_ofReal, ← intervalIntegral.integral_of_le hle,
      ← intervalIntegral.integral_of_le hle]
  have hc (l : ℕ) : 3 - s ≤ c l := by
    have h1 : √(1 - s) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have h2 : √(1 - s) * (1 + s) * Real.cos (gridMom N l + Real.pi / (2 * N)) ≤ 1 + s := by
      calc _ ≤ √(1 - s) * (1 + s) * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
        _ ≤ 1 * (1 + s) * 1 := by gcongr
        _ = 1 + s := by ring
    simp only [c]
    linarith
  have hJ (l : ℕ) : 0 < (J l).re ∧ J l = ((J l).re : ℂ) := by
    obtain ⟨r, hr1, hr2, hr3⟩ := integral_temporal hN h₁ h₂ (c l)
    refine ⟨lt_of_lt_of_le ?_ hr1, Complex.ext rfl hr3⟩
    refine mul_pos ?_ hr2
    rw [← hs]
    nlinarith [hc l]
  have hF : ∑ j ∈ range N, F j = momentumFactor N (2 * (t₁ + t₂)) := rfl
  refine ⟨momentumFactor N (2 * (t₁ + t₂)) * ∑ l ∈ range N, e l * (J l).re, ?_, ?_⟩
  · exact mul_pos (momentumFactor_pos hN (by positivity))
      (sum_pos (fun l _ ↦ mul_pos (Real.exp_pos _) (hJ l).1) ⟨0, mem_range.mpr (by omega)⟩)
  · simp only [hfac]
    rw [← hF]
    push_cast
    rw [sum_mul_sum]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [(hJ l).2]
    simp

/-- **The reduced one-loop integral is real and positive** for every `N ≥ 2`. -/
theorem exists_loopIntegral_eq (hN : 2 ≤ N) : ∃ r : ℝ, 0 < r ∧ loopIntegral N = (r : ℂ) := by
  set G : ℝ × ℝ → ℂ := fun τ ↦ ∑ j ∈ range N, ∑ l ∈ range N,
    ∫ q, laplaceIntegrand N j l q τ ∂(momMeasure.prod momMeasure) with hG
  have hint (j l : ℕ) (hj : j ∈ range N) (hl : l ∈ range N) :
      Integrable (fun τ ↦ ∫ q, laplaceIntegrand N j l q τ ∂(momMeasure.prod momMeasure))
        (laplaceMeasure.prod laplaceMeasure) :=
    (integrable_laplaceIntegrand hN (mem_range.mp hj) (mem_range.mp hl)).integral_prod_right
  have hGint : Integrable G (laplaceMeasure.prod laplaceMeasure) :=
    integrable_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun l hl ↦ hint j l hj hl
  have hloop : loopIntegral N = ∫ τ, G τ ∂(laplaceMeasure.prod laplaceMeasure) := by
    rw [hG, integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun l hl ↦ hint j l hj hl]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun l hl ↦ hint j l hj hl]
    exact sum_congr rfl fun l hl ↦ integral_term_eq hN (mem_range.mp hj) (mem_range.mp hl)
  have hae : ∀ᵐ τ : ℝ × ℝ ∂(laplaceMeasure.prod laplaceMeasure), 0 < τ.1 ∧ 0 < τ.2 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun _ h ↦ h
  have hpos : ∀ᵐ τ : ℝ × ℝ ∂(laplaceMeasure.prod laplaceMeasure),
      0 < (G τ).re ∧ G τ = ((G τ).re : ℂ) := by
    filter_upwards [hae] with τ hτ
    obtain ⟨r, hr, hrG⟩ := exists_sum_laplace_eq hN hτ.1 hτ.2
    have : G τ = (r : ℂ) := hrG
    rw [this]
    exact ⟨by simpa using hr, by simp⟩
  refine ⟨∫ τ, (G τ).re ∂(laplaceMeasure.prod laplaceMeasure), ?_, ?_⟩
  · rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun τ h ↦ h.1.le) hGint.re]
    have hsupp : (Function.support fun τ ↦ (G τ).re) =ᵐ[laplaceMeasure.prod laplaceMeasure]
        Set.univ := by
      rw [Filter.eventuallyEqSet_univ]
      exact hpos.mono fun τ h ↦ h.1.ne'
    rw [measure_congr hsupp, Measure.prod_restrict, Measure.restrict_apply_univ]
    simp [Measure.prod_prod]
  · rw [hloop, ← integral_complex_ofReal]
    exact integral_congr_ae (hpos.mono fun τ h ↦ h.2)

end Positivity

end LGT.Torelon
