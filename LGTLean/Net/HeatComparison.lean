/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatMomentum

/-!
# Comparing an exponential with a Gaussian

Let `q ≥ 0` stand for the squared momentum and `r > 0` for a dimensionless time. This file compares
`e^{-x}`, where `x` is close to `r q`, with the Gaussian factor `e^{-rq}`. If `2 c r q ≤ x` and
`|x - r q| ≤ r (ε q + A q²)` with `0 < c ≤ 1/2`, then

`|e^{-x} - e^{-rq}| ≤ (ε / c + (4 A / c² + 1 / c) / r) e^{-c r q}`.

Here `ε` is a relative error of the quadratic term and `A` the constant of a quartic one; if `ε = 0`
the bound is of order `1 / r`. The constant in parentheses is `LGT.heatError c ε A r`. Its term
`1 / (c r)` also bounds the Gaussian alone where `q ≥ 1`. Both estimates together are integrable
over the momenta, and `LGTLean/Net/HeatKernel.lean` integrates them.

The proof uses `|e^{-x} - e^{-y}| ≤ |x - y| e^{-a}` for `x, y ≥ a` with `a = 2 c r q`, and half of
the exponent absorbs the powers of `q`.

## Main definitions

* `LGT.heatError`: the constant `ε / c + (4 A / c² + 1 / c) / r`.

## Main results

* `LGT.heat_error_inside`: the displayed estimate.
* `LGT.heat_error_outside`: the bound of `e^{-rq}` for `q ≥ 1`.
-/

open Finset Real Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ}

private theorem exp_sub_le_slope {x y a : ℝ} (hx : a ≤ x) :
    exp (-x) - exp (-y) ≤ |x - y| * exp (-a) := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (x - y)) (exp_pos (-x)).le
  rw [← exp_add, show x - y + -x = -y by ring] at he
  calc
    _ ≤ (y - x) * exp (-x) := by linarith
    _ ≤ _ := mul_le_mul ((le_abs_self _).trans (abs_sub_comm y x).le)
      (exp_le_exp.mpr (neg_le_neg hx)) (exp_pos _).le (abs_nonneg _)

/-- If `x ≥ a` and `y ≥ a`, then `|e^{-x} - e^{-y}| ≤ |x - y| e^{-a}`. -/
theorem exp_difference_le {x y a : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x - y| * exp (-a) := by
  refine abs_sub_le_iff.mpr ⟨exp_sub_le_slope hx, ?_⟩
  rw [abs_sub_comm x y]
  exact exp_sub_le_slope hy

private theorem sq_le_four_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 ≤ 4 * exp u := by
  have h : u / 2 ≤ exp (u / 2) := by linarith [add_one_le_exp (u / 2)]
  have e := pow_le_pow_left₀ (by positivity) h 2
  rw [sq (exp _), ← exp_add, add_halves] at e
  linarith

/-- The constant `ε / c + (4 A / c² + 1 / c) / r` in the comparison of an exponential with a
Gaussian at the dimensionless time `r`. -/
def heatError (c ε A r : ℝ) := ε / c + (4 * A / c ^ 2 + 1 / c) / r

variable {c ε A r q : ℝ}

theorem heatError_nonneg (hc : 0 < c) (he : 0 ≤ ε) (hA : 0 ≤ A) (hr : 0 < r) :
    0 ≤ heatError c ε A r := by unfold heatError; positivity

private theorem absorb {x u : ℝ} (hx : x ≤ heatError c ε A r * exp u) :
    x * exp (-(2 * u)) ≤ heatError c ε A r * exp (-u) := by
  refine (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add, show u + -(2 * u) = -u by ring]

private theorem absorb_poly (hc : 0 < c) (he : 0 ≤ ε) (hA : 0 ≤ A) (hr : 0 < r)
    (hq : 0 ≤ q) :
    r * (ε * q + A * q ^ 2) ≤ heatError c ε A r * exp (c * r * q) := by
  let u := c * r * q
  have hu : 0 ≤ u := by unfold u; positivity
  calc
    _ = ε / c * u + 4 * A / c ^ 2 / r * (u ^ 2 / 4) := by
      dsimp [u]
      field_simp
    _ ≤ ε / c * exp u + 4 * A / c ^ 2 / r * exp u :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp u]) (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith [sq_le_four_exp hu]) (by positivity))
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr.le) _)
          (exp_pos _).le

/-- Let `0 < c ≤ 1/2`, `ε, A, q ≥ 0` and `r > 0`. If `2 c r q ≤ x` and `|x - r q| ≤ r (ε q + A q²)`,
then `|e^{-x} - e^{-rq}| ≤ heatError c ε A r * e^{-c r q}`. -/
theorem heat_error_inside (hc : 0 < c) (hc' : 2 * c ≤ 1) (he : 0 ≤ ε)
    (hA : 0 ≤ A) (hr : 0 < r) (hq : 0 ≤ q) {x : ℝ}
    (hl : 2 * (c * r * q) ≤ x) (hu : |x - r * q| ≤ r * (ε * q + A * q ^ 2)) :
    |exp (-x) - exp (-(r * q))| ≤ heatError c ε A r * exp (-(c * r * q)) := by
  have hy : 2 * (c * r * q) ≤ r * q := by
    linarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ r * q by positivity)]
  exact (exp_difference_le hl hy).trans (absorb (hu.trans (absorb_poly hc he hA hr hq)))

/-- Let `0 < c ≤ 1/2`, `ε, A ≥ 0` and `r > 0`. If `q ≥ 1`, then
`e^{-rq} ≤ heatError c ε A r * e^{-c r q}`. -/
theorem heat_error_outside (hc : 0 < c) (hc' : 2 * c ≤ 1) (he : 0 ≤ ε)
    (hA : 0 ≤ A) (hr : 0 < r) (hq : 1 ≤ q) :
    exp (-(r * q)) ≤ heatError c ε A r * exp (-(c * r * q)) := by
  have hy : 2 * (c * r * q) ≤ r * q := by
    linarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ r * q by positivity)]
  refine (exp_le_exp.mpr (neg_le_neg hy)).trans ?_
  rw [← one_mul (exp _)]
  apply absorb
  have h₁ : (1 / c) / r ≤ heatError c ε A r :=
    le_add_of_nonneg_of_le (by positivity)
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr.le)
  calc
    _ = (1 / c) / r * (c * r) := by field_simp
    _ ≤ _ := mul_le_mul h₁ (by
      linarith [add_one_le_exp (c * r * q),
        mul_le_mul_of_nonneg_left hq (show 0 ≤ c * r by positivity)]) (by positivity)
          (heatError_nonneg hc he hA hr)

end LGT

end
