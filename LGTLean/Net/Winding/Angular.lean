/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Power

/-!
# Powers of the phase of an order parameter

For a complex number `z` and `m ∈ ℕ` let `angularPower m z = |z| (z/|z|)^m`, with value `0` at
`z = 0`: the argument is multiplied by `m` and the modulus is kept. Let `f` be a complex function
on the finite set `Ω` of spin configurations, `ψ ∈ ℓ²(Ω)`, and `τ_a` the single spin flips, which
are involutions. Composing `f` with `angularPower m`

* does not change `‖f ψ‖`;
* replaces a factor `w` with `|w| = 1`, acquired by `f` under a translation, by `w^m`;
* for `m ≥ 1` multiplies squared differences by at most `m²`, since `angularPower m` has Lipschitz
  constant `m`.

Hence, for `m ≥ 1` and with `flipForm ψ τ f = ∑_{a,x} |ψ(x)| |ψ(τ_a x)| |f(τ_a x) - f(x)|²`, if
`∑_{a,x} |ψ(x)|² |f(τ_a x) - f(x)|² ≤ e` then `flipForm ψ τ (angularPower m ∘ f) ≤ m² e`. In
contrast to the estimates for ordinary powers of `f`, no bound on the quotients `ψ(τ_a x) / ψ(x)`
is needed, and the norm of the trial vector does not decrease with `m`.

## Main definitions

* `LGT.Winding.angularPower`: the map `z ↦ |z| (z/|z|)^m`.

## Main results

* `LGT.Winding.angularPower_lipschitz`: the Lipschitz constant.
* `LGT.Winding.flipForm_angularPower`: the bound for the form.
-/

open Finset
noncomputable section

namespace LGT.Winding

/-- The map `z ↦ |z| (z/|z|)^m`, which multiplies the argument by `m` and keeps the modulus. It
maps `0` to `0`. -/
def angularPower (m : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ m

@[simp] theorem angularPower_zero (m : ℕ) : angularPower m 0 = 0 := by simp [angularPower]

private theorem norm_unit {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self]
  exact norm_ne_zero_iff.mpr hz

@[simp] theorem norm_angularPower (m : ℕ) (z : ℂ) : ‖angularPower m z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [angularPower, norm_mul, norm_pow, norm_unit hz, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

/-- For `|w| = 1`, `angularPower m (w z) = w^m angularPower m z`. -/
theorem angularPower_rotate {w : ℂ} (hw : ‖w‖ = 1) (m : ℕ) (z : ℂ) :
    angularPower m (w * z) = w ^ m * angularPower m z := by
  simp only [angularPower, norm_mul, hw, one_mul, mul_div_assoc, mul_pow]
  ring

private theorem angular_radial (r s : ℝ) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖(r : ℂ) * z - s * w‖ ^ 2 = (r - s) ^ 2 + r * s * ‖z - w‖ ^ 2 := by
  rw [← Complex.real_smul, ← Complex.real_smul, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hz, hw,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- For `m ≥ 1`, `|angularPower m z - angularPower m w| ≤ m |z - w|`. -/
theorem angularPower_lipschitz {m : ℕ} (hm : 0 < m) (z w : ℂ) :
    ‖angularPower m z - angularPower m w‖ ≤ (m : ℝ) * ‖z - w‖ := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hz : z = 0
  · simpa [hz] using le_mul_of_one_le_left (norm_nonneg w) hm'
  by_cases hw : w = 0
  · simpa [hw] using le_mul_of_one_le_left (norm_nonneg z) hm'
  let u := z / (‖z‖ : ℂ)
  let v := w / (‖w‖ : ℂ)
  have hu : ‖u‖ = 1 := norm_unit hz
  have hv : ‖v‖ = 1 := norm_unit hw
  have h₀ : ‖z - w‖ ^ 2 = (‖z‖ - ‖w‖) ^ 2 + ‖z‖ * ‖w‖ * ‖u - v‖ ^ 2 := by
    rw [← angular_radial _ _ hu hv]
    unfold u v
    rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz),
      mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hw)]
  have he : ‖u ^ m - v ^ m‖ ≤ (m : ℝ) * ‖u - v‖ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa [hu, hv] using norm_pow_sub_pow_le u v k
  apply le_of_sq_le_sq _ (by positivity)
  have hu' : ‖u ^ m‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hv' : ‖v ^ m‖ = 1 := by rw [norm_pow, hv, one_pow]
  unfold angularPower
  rw [angular_radial _ _ hu' hv', mul_pow, h₀]
  calc
    _ ≤ (m : ℝ) ^ 2 * (‖z‖ - ‖w‖) ^ 2 + ‖z‖ * ‖w‖ * ((m : ℝ) * ‖u - v‖) ^ 2 :=
      add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hm')) (by gcongr)
    _ = _ := by ring

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {ψ : EuclideanSpace ℂ Ω}
  {τ : ι → Ω → Ω} {f : Ω → ℂ} {e : ℝ}

/-- If the flips are involutions, `flipForm ψ τ f ≤ ∑_{a,x} |ψ(x)|² |f(τ_a x) - f(x)|²`, by the
inequality of arithmetic and geometric means for `|ψ(x)| |ψ(τ_a x)|`. -/
theorem flipForm_le_average (hτ : ∀ a, Function.Involutive (τ a)) (f : Ω → ℂ) :
    flipForm ψ τ f ≤ ∑ a, ∑ x, ‖ψ x‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2 := by
  refine sum_le_sum fun a _ ↦ ?_
  have h : ∑ x, ‖ψ (τ a x)‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2 =
      ∑ x, ‖ψ x‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2 := by
    refine Fintype.sum_bijective (τ a) (hτ a).bijective _ _ fun x ↦ ?_
    rw [hτ a x, norm_sub_rev]
  calc
    _ ≤ ∑ x, (‖ψ x‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2 +
        ‖ψ (τ a x)‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2) / 2 := by
      refine sum_le_sum fun x _ ↦ ?_
      rw [← add_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [sq_nonneg (‖ψ x‖ - ‖ψ (τ a x)‖)]) (sq_nonneg _)
    _ = _ := by rw [← sum_div, sum_add_distrib, h]; ring

/-- If the flips are involutions and `∑_{a,x} |ψ(x)|² |f(τ_a x) - f(x)|² ≤ e`, then
`flipForm ψ τ (angularPower m ∘ f) ≤ m² e` for every `m ≥ 1`. -/
theorem flipForm_angularPower (hτ : ∀ a, Function.Involutive (τ a))
    (hf : ∑ a, ∑ x, ‖ψ x‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2 ≤ e)
    {m : ℕ} (hm : 0 < m) :
    flipForm ψ τ (angularPower m ∘ f) ≤ (m : ℝ) ^ 2 * e := by
  refine (flipForm_le_average hτ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hf (sq_nonneg _)))
  rw [mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [mul_left_comm ((m : ℝ) ^ 2), ← mul_pow (m : ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (angularPower_lipschitz hm _ _) 2) (sq_nonneg _)

/-- Passing to an angular power of `f` does not change `‖f ψ‖`. -/
theorem norm_trial_angularPower (ψ : EuclideanSpace ℂ Ω) (f : Ω → ℂ) (m : ℕ) :
    ‖trial ψ (angularPower m ∘ f)‖ ^ 2 = ‖trial ψ f‖ ^ 2 := by
  simp only [norm_trial_sq, Function.comp_apply, norm_angularPower]

end LGT.Winding
