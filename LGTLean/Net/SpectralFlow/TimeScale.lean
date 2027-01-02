/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.TwoRates
import LGTLean.Net.SpectralFlow.UniformMoments

/-!
# Time weight in the generator

The first moment is bounded by a constant times `1/s`, uniformly in the filter index.
Two residual exponentials provide a fixed spatial rate for summation and a tunable
rate for propagation.

This belongs with the spectral filters in QICLean once their interface settles.
-/

open MeasureTheory

noncomputable section

namespace SpectralFilter

variable {p : ℕ} {s C v c r : ℝ}

/-- Integrable envelope with the time variable scaled by the bandwidth. -/
def timeProfile (s t : ℝ) : ℝ :=
  unitCost * scaleCost (unitRate / 2) 2 * (1 / (1 + |s * t|) ^ 2)

/-- Bound on the first moment, with explicit inverse bandwidth dependence. -/
def timeScale (s : ℝ) : ℝ :=
  (unitCost * scaleCost (unitRate / 2) 2 * ∫ t : ℝ, 1 / (1 + |t|) ^ 2) / s

theorem timeProfile_nonneg (s t : ℝ) : 0 ≤ timeProfile s t := by
  have := unitCost_pos
  have := scaleCost_nonneg (unitRate / 2) 2
  unfold timeProfile
  positivity

theorem timeScale_nonneg (hs : 0 < s) : 0 ≤ timeScale s :=
  div_nonneg (mul_nonneg (mul_nonneg unitCost_pos.le (scaleCost_nonneg ..))
    (integral_nonneg fun _ ↦ by positivity)) hs.le

theorem integrable_timeProfile (hs : 0 < s) : Integrable (timeProfile s) :=
  (integrable_inv_one_add_abs_sq.comp_mul_left' hs.ne').const_mul _

theorem integral_timeProfile (hs : 0 < s) :
    ∫ t, timeProfile s t = timeScale s := by
  unfold timeProfile timeScale
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t : ℝ ↦ 1 / (1 + |t|) ^ 2),
    abs_inv, abs_of_pos hs, smul_eq_mul]
  ring

/-- The remaining time decay in the moment estimate. -/
def residual (p : ℕ) (z : ℝ) : ℝ :=
  Real.exp (-(unitRate / 2 / p * |z| ^ kernelExponent p))

theorem residual_pos (p : ℕ) (z : ℝ) : 0 < residual p z := Real.exp_pos _

theorem residual_le_one (p : ℕ) (z : ℝ) : residual p z ≤ 1 := by
  have := unitRate_pos
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

theorem first_moment_le (hp : 1 ≤ p) (s t : ℝ) :
    |balancedKernel p s t| * |t| ≤
      timeProfile s t * (residual 1 (s * t) * residual p (s * t)) := by
  let z := s * t
  have h0 := unitCost_pos
  have hb := unitRate_pos
  have h1 := scale_le le_rfl (half_pos hb) (abs_nonneg z) 2
  simp only [Nat.cast_one, div_one, one_pow, mul_one] at h1
  have h2 : Real.exp (-(unitRate / p * |z| ^ kernelExponent p)) ≤ residual p z := by
    rw [residual, Real.exp_le_exp, neg_le_neg_iff]
    gcongr
    linarith
  have h3 : Real.exp (-(unitRate * |z| ^ kernelExponent 1)) =
      residual 1 z * Real.exp (-(unitRate / 2 * |z| ^ kernelExponent 1)) := by
    rw [residual, Nat.cast_one, div_one, ← Real.exp_add]
    congr 1
    ring
  rw [balancedKernel, abs_mul, mul_comm |s|, mul_assoc, ← abs_mul]
  refine (mul_le_mul (abs_unitKernel_le_tail hp z)
    (le_add_of_nonneg_left zero_le_one : |z| ≤ 1 + |z|) (abs_nonneg _) (by positivity)).trans ?_
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.exp_pos _).le
    (by have := scaleCost_nonneg (unitRate / 2) 2; positivity))
    (mul_nonneg h0.le (residual_pos 1 z).le)
  unfold timeProfile
  convert h4 using 1 <;> unfold z <;> ring

/-- Spatial rate before division by the filter index. -/
def coneRate (s v c : ℝ) : ℝ := min (c / 2) (decayScale s / 2 * min 1 (c / (2 * v)))

theorem coneRate_pos (hs : 0 < s) (hv : 0 < v) (hc : 0 < c) : 0 < coneRate s v c :=
  lt_min (half_pos hc) (mul_pos (half_pos (decayScale_pos hs)) (lt_min one_pos (by positivity)))

/-- Combining the temporal weight with a clipped exponential light cone. -/
theorem cone_le (hp : 1 ≤ p) (hs : 0 < s) (hC : 0 ≤ C) (hv : 0 < v) (hc : 0 < c)
    (hr : 0 ≤ r) (t : ℝ) :
    Real.exp (-(decayScale s / 2 / p * |t| ^ kernelExponent p)) *
      min 2 (C * Real.exp (v * |t| - c * r)) ≤
    (2 + C * Real.exp (c / 2)) * Real.exp (-(coneRate s v c / p * r ^ kernelExponent p)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hb := decayScale_pos hs
  have hα := kernelExponent_pos hp
  have hα' := kernelExponent_le_one p
  rcases le_total (c / (2 * v) * r) |t| with h | h
  · have h1 : min 1 (c / (2 * v)) ≤ (c / (2 * v)) ^ kernelExponent p := by
      rcases le_total (c / (2 * v)) 1 with h' | h'
      · exact (min_le_right ..).trans ((Real.rpow_one _).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) h' hα'))
      exact (min_le_left ..).trans (Real.one_le_rpow h' hα.le)
    have h2 : coneRate s v c / p * r ^ kernelExponent p ≤
        decayScale s / 2 / p * |t| ^ kernelExponent p := by
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        ((min_le_right ..).trans (mul_le_mul_of_nonneg_left h1 (half_pos hb).le))
        (Nat.cast_nonneg p)) (by positivity)).trans ?_
      have h3 := Real.rpow_le_rpow (by positivity) h hα.le
      rw [Real.mul_rpow (by positivity) hr] at h3
      convert mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ decayScale s / 2 / p)
        using 1
      ring
    rw [mul_comm (2 + _)]
    exact mul_le_mul (Real.exp_le_exp.2 (neg_le_neg h2))
      ((min_le_left ..).trans (le_add_of_nonneg_right (by positivity))) (by positivity)
      (Real.exp_pos _).le
  · have h1 : r ^ kernelExponent p ≤ 1 + r := by
      rcases le_total r 1 with hr' | hr'
      · exact (Real.rpow_le_one hr hr' hα.le).trans (le_add_of_nonneg_right hr)
      exact (Real.rpow_le_rpow_of_exponent_le hr' hα').trans
        ((Real.rpow_one _).le.trans (le_add_of_nonneg_left zero_le_one))
    have h2 : coneRate s v c / p ≤ c / 2 :=
      (div_le_self (coneRate_pos hs hv hc).le hp').trans (min_le_left ..)
    have h3 : v * |t| ≤ c * r / 2 :=
      (mul_le_mul_of_nonneg_left h hv.le).trans_eq (by field_simp)
    have h4 := mul_le_mul h2 h1 (by positivity) (half_pos hc).le
    refine (mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).trans ((min_le_right ..).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC

/-- Spatial rate after rescaling time by the bandwidth and splitting the two estimates. -/
def spatialRate (s v c : ℝ) : ℝ := coneRate (1 / 3) (v / s) c / 4

theorem spatialRate_pos (hs : 0 < s) (hv : 0 < v) (hc : 0 < c) : 0 < spatialRate s v c :=
  div_pos (coneRate_pos (by norm_num) (div_pos hv hs) hc) (by norm_num)

/-- **Spatial decay at both rates.** The smaller of the two bounds is no larger
than their geometric mean, so both exponents survive with a factor of one half. -/
theorem paired_cone_le (hp : 1 ≤ p) (hs : 0 < s) (hC : 0 ≤ C) (hv : 0 < v) (hc : 0 < c)
    (hr : 0 ≤ r) (t : ℝ) :
    residual 1 (s * t) * residual p (s * t) * min 2 (C * Real.exp (v * |t| - c * r)) ≤
    (2 + C * Real.exp (c / 2)) * Real.exp
      (-(2 * (spatialRate s v c / p) * r ^ kernelExponent p) -
        2 * spatialRate s v c * r ^ kernelExponent 1) := by
  let b := coneRate (1 / 3) (v / s) c
  let y := min 2 (C * Real.exp (v * |t| - c * r))
  let K := 2 + C * Real.exp (c / 2)
  have h0 : 0 ≤ y := by unfold y; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have h (q : ℕ) (hq : 1 ≤ q) :
      residual q (s * t) * y ≤ K * Real.exp (-(b / q * r ^ kernelExponent q)) := by
    have h1 := cone_le hq (by norm_num : (0 : ℝ) < 1 / 3) hC (div_pos hv hs) hc hr (s * t)
    rw [show v / s * |s * t| = v * |t| by rw [abs_mul, abs_of_pos hs]; field_simp] at h1
    exact h1
  have h1 := h 1 le_rfl
  rw [Nat.cast_one, div_one] at h1
  unfold spatialRate
  rcases le_total (b / p * r ^ kernelExponent p) (b * r ^ kernelExponent 1) with h2 | h2
  · refine ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (residual_pos 1 (s * t)).le (residual_le_one p (s * t))) h0).trans h1).trans ?_
    apply mul_le_mul_of_nonneg_left _ hK
    rw [Real.exp_le_exp]
    rw [div_right_comm _ (4 : ℝ) (p : ℝ)]
    unfold b at h2 ⊢
    linarith only [h2]
  · refine ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (residual_pos p (s * t)).le (residual_le_one 1 (s * t))) h0).trans (h p hp)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hK
    rw [Real.exp_le_exp]
    rw [div_right_comm _ (4 : ℝ) (p : ℝ)]
    unfold b at h2 ⊢
    linarith only [h2]

end SpectralFilter

end
