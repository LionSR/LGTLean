/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BalancedKernel

/-!
# Two simultaneous decay rates for the normalized product filter

The kernel `unitKernel p` is the normalized product of a fixed kernel of index one and a kernel of
index `p`, with total bandwidth one. We prove for all `p ≥ 1` and real `t`

    |unitKernel p t| ≤ C (1 + |t|) exp (-c |t| ^ (1 / 2)) exp (-(c / p) |t| ^ (p / (p + 1)))

with `c = unitRate` and `C = unitCost` independent of `p`. The first exponential makes all moments
finite uniformly in `p`. The second one is the faster decay used when `p` is adapted to a distance.

The difficulty is the normalization constant `bandMass p 1`, which may be as small as a constant
times `1 / p`. For `|t| ≤ p` the kernel of index `p` divided by this constant is at most `e`, and
the second exponential is bounded below. For `|t| > p` the lower bound `massFloor 1 / p` costs a
factor `p < 1 + |t|`.

## Main definitions

* `SpectralFilter.unitRate`, `SpectralFilter.unitCost`: the constants `c` and `C`.

## Main results

* `SpectralFilter.abs_unitKernel_le_tail`: the bound above.
-/

open Real

noncomputable section

namespace SpectralFilter

variable {p : ℕ}

/-- The constant `decayScale (1 / 3)`, a common decay rate of the two factors of the product filter
at unit bandwidth. -/
def unitRate : ℝ := decayScale (1 / 3)

theorem unitRate_pos : 0 < unitRate := decayScale_pos (by norm_num)

/-- The prefactor in the bound for the kernel of index `p` divided by the normalization constant. -/
def ratioCost : ℝ := exp 1 * exp unitRate + kernelDecayConst (1 / 3) / massFloor 1

theorem ratioCost_pos : 0 < ratioCost := by
  have := kernelDecayConst_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have := massFloor_pos one_pos
  unfold ratioCost
  positivity

/-- For `p ≥ 1`, the factor of index `p`, divided by the normalization constant `bandMass p 1`, is
at most `ratioCost (1 + |t|) exp (-(unitRate / p) |t| ^ (p / (p + 1)))`. -/
theorem abs_ratio_le_tail (hp : 1 ≤ p) (t : ℝ) :
    |spectralKernel p (1 / 3) t| / bandMass p 1 ≤
      ratioCost * (1 + |t|) * exp (-(unitRate / p * |t| ^ kernelExponent p)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hK := kernelDecayConst_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have hF := massFloor_pos one_pos
  have hb := unitRate_pos
  rcases le_total |t| (p : ℝ) with ht | ht
  · have h : |t| ^ kernelExponent p ≤ p :=
      (Real.rpow_le_rpow (abs_nonneg _) ht (kernelExponent_pos hp).le).trans
        ((Real.rpow_le_rpow_of_exponent_le hp' (kernelExponent_le_one p)).trans_eq
          (Real.rpow_one _))
    have h1 : unitRate / p * |t| ^ kernelExponent p ≤ unitRate :=
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ unitRate / p)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    refine (abs_ratio_le hp t).trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (Real.exp_pos _).le).trans
      ((le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right ratioCost_pos.le (le_add_of_nonneg_right (abs_nonneg _))))
  · refine (div_le_div₀ (by positivity) (abs_kernel_le_uniform hp (by norm_num) t)
      (by positivity) (massFloor_le hp one_pos)).trans ?_
    have h : kernelDecayConst (1 / 3) / massFloor 1 ≤ ratioCost :=
      le_add_of_nonneg_left (by positivity)
    convert mul_le_mul_of_nonneg_right (mul_le_mul h
      (ht.trans (le_add_of_nonneg_left zero_le_one)) (by positivity) ratioCost_pos.le)
      (Real.exp_pos (-(unitRate / p * |t| ^ kernelExponent p))).le using 1
    unfold unitRate
    field_simp

/-- The prefactor in the bound with two exponentials. -/
def unitCost : ℝ := kernelDecayConst (2 / 3) * ratioCost

theorem unitCost_pos : 0 < unitCost :=
  mul_pos (kernelDecayConst_pos (by norm_num)) ratioCost_pos

/-- **Two exponentials at once.** For all `p ≥ 1` and real `t`, `|unitKernel p t|` is at most
`C (1 + |t|) exp (-c |t| ^ (1 / 2)) exp (-(c / p) |t| ^ (p / (p + 1)))`, with `c = unitRate` and
`C = unitCost` independent of `p`. -/
theorem abs_unitKernel_le_tail (hp : 1 ≤ p) (t : ℝ) :
    |unitKernel p t| ≤ unitCost * (1 + |t|) *
      exp (-(unitRate * |t| ^ kernelExponent 1)) *
      exp (-(unitRate / p * |t| ^ kernelExponent p)) := by
  have h : unitRate ≤ decayScale (2 / 3) := by
    unfold unitRate decayScale
    exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (by norm_num))
      (Real.log_pos one_lt_two).le
  have h0 := kernelDecayConst_pos (by norm_num : (0 : ℝ) < 2 / 3)
  have h1 := abs_kernel_le_uniform le_rfl (by norm_num : (0 : ℝ) < 2 / 3) t
  rw [Nat.cast_one, div_one] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right h (by positivity)))) h0.le)
  rw [unitKernel, bandProduct, mul_one, abs_div, abs_mul, abs_of_pos (bandMass_pos hp one_pos),
    mul_div_assoc, unitCost]
  exact (mul_le_mul h2 (abs_ratio_le_tail hp t)
    (div_nonneg (abs_nonneg _) (bandMass_pos hp one_pos).le) (by positivity)).trans_eq
      (by ring)

end SpectralFilter

end
