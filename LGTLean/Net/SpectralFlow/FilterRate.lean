/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Spectral.Filter.FilterLocality

/-!
# A decay rate of order `1 / p` for the spectral filters of Gevrey type

For `p ≥ 1` and `s > 0` let `spectralCutoff p s` be the function
`χ(y) = e exp (-(1 - (y / s) ^ 2) ^ (-p))` for `|y| < s`, and zero otherwise. Its Fourier transform
is the kernel `spectralKernel p s t = (2 π)⁻¹ ∫ χ(y) cos (t y) dy`. We prove

    |spectralKernel p s t| ≤ C exp (-(c / p) |t| ^ (p / (p + 1)))

with `C = kernelDecayConst s = 2 s e / π` and `c = decayScale s = log 2 · min 1 (s / 96)`, neither
of which depends on `p`. The exponent `p / (p + 1)` is `kernelExponent p`. The dependence of the
rate on `p` matters when the filter is chosen as a function of the distance.

We sharpen the dependence on `p` in QICLean's proof of Lemma 4.2 of *A two-dimensional area law from
a global spectral gap*, `03-quasilocal.tex`, lines 156–158 and 186–197. That proof takes derivatives
in blocks of `p`. Here only the auxiliary index of a factorial is rounded to a multiple of `p`,
which gives a rate bounded below by a constant times `1 / p`.

## Main definitions

* `SpectralFilter.decayScale`: the constant `c`.

## Main results

* `SpectralFilter.abs_kernel_le_uniform`: the bound above.
-/

open Real
open scoped Nat

noncomputable section

namespace SpectralFilter

variable {p n : ℕ} {s : ℝ}

/-- The reciprocal of `kernelExponent p = p / (p + 1)` is `1 + 1 / p`, for `p ≥ 1`. -/
theorem kernelExponent_inv (hp : 1 ≤ p) : (kernelExponent p)⁻¹ = 1 + 1 / (p : ℝ) := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  rw [kernelExponent, inv_div]
  field_simp

/-- `1 / 2 ≤ p / (p + 1)` for `p ≥ 1`. -/
theorem half_le_kernelExponent (hp : 1 ≤ p) : 1 / 2 ≤ kernelExponent p := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [kernelExponent, le_div_iff₀ (by positivity)]
  linarith

private theorem factorial_le_rpow (hp : 1 ≤ p) (hn : 1 ≤ n) :
    let k := ⌈(n : ℝ) / p⌉₊
    (k ! : ℝ) ≤ 2 ^ n * ((n : ℝ) ^ (1 / (p : ℝ))) ^ n := by
  let k := ⌈(n : ℝ) / p⌉₊
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : k ≤ n := Nat.ceil_le.2 (div_le_self (by positivity) hp')
  have hk' : (k : ℝ) ≤ (n : ℝ) / p + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc (k ! : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ (n : ℝ) ^ k := by gcongr
    _ ≤ (n : ℝ) ^ ((n : ℝ) / p + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn' hk'
    _ = (n : ℝ) * ((n : ℝ) ^ (1 / (p : ℝ))) ^ n := by
      rw [Real.rpow_add_one (by positivity : (0 : ℝ) < n).ne', mul_comm,
        ← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_eq_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

private theorem derivConst_le (hp : 1 ≤ p) (hn : 1 ≤ n) :
    let k := ⌈(n : ℝ) / p⌉₊
    derivConst p n k ≤ exp 1 * (48 * p * (n : ℝ) ^ (kernelExponent p)⁻¹) ^ n := by
  let k := ⌈(n : ℝ) / p⌉₊
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hk : k ≤ n := Nat.ceil_le.2 (div_le_self (by positivity) hp')
  have h1 : (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ n := by gcongr; norm_num
  have h3 := factorial_le_rpow hp hn
  dsimp only at h3
  unfold derivConst
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (exp_pos _).le) (by positivity)) h2
    (by positivity) (by positivity)) h3 (by positivity) (by positivity)).trans_eq ?_
  rw [kernelExponent_inv hp, Real.rpow_add (by positivity : (0 : ℝ) < n), Real.rpow_one,
    show (48 : ℝ) * p = 12 * p * 2 * 2 by ring]
  simp only [mul_pow]
  ring

private theorem abs_kernel_step (hp : 1 ≤ p) (hs : 0 < s) (t : ℝ)
    (hle : 48 * p * (n : ℝ) ^ (kernelExponent p)⁻¹ ≤ s * |t| / 2) :
    |spectralKernel p s t| ≤ s * exp 1 / π * (1 / 2) ^ n := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn : n ≤ p * ⌈(n : ℝ) / p⌉₊ := by
    have h := (div_le_iff₀ hp').1 (Nat.le_ceil ((n : ℝ) / p))
    rw [mul_comm] at h
    exact_mod_cast h
  have h := pow_abs_mul_abs_spectralKernel_le hp hs hn t
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · simpa [derivConst, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have ht : 0 < |t| := by
    have : 0 < s * |t| / 2 := lt_of_lt_of_le (by positivity) hle
    exact pos_of_mul_pos_right (by linarith : 0 < s * |t|) hs.le
  refine le_of_mul_le_mul_left (h.trans ?_) (pow_pos ht n)
  have hD := derivConst_le hp hn'
  dsimp only at hD
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hD.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle n)
      (exp_pos _).le)) (by positivity)) (by positivity)).trans_eq ?_
  rw [← mul_assoc, mul_assoc _ ((s⁻¹) ^ n), mul_left_comm _ (exp 1),
    ← mul_pow, show s⁻¹ * (s * |t| / 2) = |t| * (1 / 2) by field_simp, mul_pow]
  ring

/-- The constant `log 2 · min 1 (s / 96)`. The decay rate of the kernel of index `p` is this number
divided by `p`. -/
def decayScale (s : ℝ) : ℝ := log 2 * min 1 (s / 96)

theorem decayScale_pos (hs : 0 < s) : 0 < decayScale s :=
  mul_pos (Real.log_pos one_lt_two) (lt_min one_pos (by positivity))

/-- **Decay with a rate of order `1 / p`.** For `p ≥ 1`, `s > 0` and every real `t`, the kernel
satisfies `|f(t)| ≤ kernelDecayConst s * exp (-(decayScale s / p) |t| ^ (p / (p + 1)))`. The
prefactor does not depend on `p`. -/
theorem abs_kernel_le_uniform (hp : 1 ≤ p) (hs : 0 < s) (t : ℝ) :
    |spectralKernel p s t| ≤ kernelDecayConst s *
      exp (-(decayScale s / p * |t| ^ kernelExponent p)) := by
  let b := min 1 (s / 96)
  let y := b / p * |t| ^ kernelExponent p
  let n := ⌊y⌋₊
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hb : 0 < b := lt_min one_pos (by positivity)
  have hα := kernelExponent_pos hp
  have hy : 0 ≤ y := by unfold y; positivity
  have h1 : (n : ℝ) ^ (kernelExponent p)⁻¹ ≤ b / p * |t| := by
    refine (Real.rpow_le_rpow (by positivity) (Nat.floor_le hy) (by positivity)).trans ?_
    rw [show y = b / p * |t| ^ kernelExponent p from rfl,
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (abs_nonneg _) hα.ne']
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one (by positivity)
      ((div_le_self hb.le hp').trans (min_le_left ..)) ?_) (abs_nonneg _)
    rw [kernelExponent_inv hp]
    exact le_add_of_nonneg_right (by positivity)
  have h2 : 48 * p * (n : ℝ) ^ (kernelExponent p)⁻¹ ≤ s * |t| / 2 := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [show 48 * p * (b / p * |t|) = 48 * b * |t| by field_simp]
    unfold b
    linarith [mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (s / 96)) (abs_nonneg t)]
  have h3 : ((1 : ℝ) / 2) ^ n ≤ 2 * exp (-(log 2 * y)) := by
    have hlt : y < n + 1 := Nat.lt_floor_add_one y
    have hl : 0 < log 2 := log_pos one_lt_two
    rw [one_div, inv_pow, ← Real.exp_log (show (0 : ℝ) < 2 ^ n by positivity), ← Real.exp_neg,
      Real.log_pow, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add,
      Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_le_exp]
    nlinarith
  refine ((abs_kernel_step hp hs t h2).trans (mul_le_mul_of_nonneg_left h3
    (by positivity))).trans_eq ?_
  rw [show log 2 * y = decayScale s / p * |t| ^ kernelExponent p by
    unfold y b decayScale; ring, kernelDecayConst]
  ring

end SpectralFilter

end
