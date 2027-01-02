/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Power
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Characters of a cyclic group close to one

For `N ≥ 1` the characters of `ℤ/N` are determined by the numbers `z_p = exp (2πi p / N)`. For
`M ∈ ℕ` let

`shortArc N M = {p ∈ ℤ/N : 2 M |z_p - 1| < 1}`.

We show two things. If `|z| = 1` and `2 M |z - 1| < 1`, then `arg (z^{2k}) = 2k arg z` for all
`k ≤ M`; so the even powers of `z` up to `2M` can be treated as multiples of a real number. And,
for `0 < M ≤ N`, the set `shortArc N M` has at most `4N/M` elements. For the second statement
apply Parseval's identity to the indicator function of an interval of `M` points: for `p` in the
arc its Fourier coefficient is at least `M/2` in modulus.

## Main definitions

* `LGT.Winding.shortArc`: the set of momenta near zero.

## Main results

* `LGT.Winding.arg_short_power`: arguments of powers.
* `LGT.Winding.card_shortArc`: the number of elements.
-/

open Finset AddChar
open scoped BigOperators ComplexConjugate

noncomputable section

namespace LGT.Winding

variable {N M k : ℕ} [NeZero N] {z : ℂ}

/-- If `|z| = 1`, `2 M |z - 1| < 1` and `k ≤ M`, the principal argument of `z^{2k}` is `2k arg z`.
-/
theorem arg_short_power (hz : ‖z‖ = 1) (h : 2 * (M : ℝ) * ‖z - 1‖ < 1) (hk : k ≤ M) :
    (z ^ (2 * k)).arg = k • (2 * z.arg) := by
  have he : Complex.exp (z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have h₁ : 2 / Real.pi * (|z.arg| / 2) ≤ |Real.sin (z.arg / 2)| := by
    refine le_trans (Real.mul_le_sin (by positivity) (show |z.arg| / 2 ≤ Real.pi / 2
      from div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num))) ?_
    rcases le_total 0 z.arg with ha | ha
    · rw [abs_of_nonneg ha]
      exact le_abs_self _
    rw [abs_of_nonpos ha, neg_div, Real.sin_neg]
    exact neg_le_abs _
  have h₂ : ‖z - 1‖ = 2 * |Real.sin (z.arg / 2)| := by
    have := Complex.norm_exp_I_mul_ofReal_sub_one z.arg
    rwa [mul_comm, he, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  have h₃ : |z.arg| ≤ Real.pi * ‖z - 1‖ / 2 := by
    rw [h₂]
    field_simp [Real.pi_pos] at h₁
    linarith
  have h₄ : |((2 * k : ℕ) : ℝ) * z.arg| < Real.pi := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    calc
      _ ≤ 2 * (M : ℝ) * (Real.pi * ‖z - 1‖ / 2) := by gcongr
      _ < _ := by linarith only [mul_lt_mul_of_pos_left h Real.pi_pos, Real.pi_pos]
  have h₅ : z ^ (2 * k) = Complex.exp ((((2 * k : ℕ) : ℝ) * z.arg : ℝ) * Complex.I) := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_natCast_mul, he]
  rw [h₅, Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr, nsmul_eq_mul]
  · push_cast
    ring
  exact ⟨(abs_lt.mp h₄).1, by linarith only [(abs_lt.mp h₄).2]⟩

/-- The set of the `p ∈ ℤ/N` with `2 M |exp (2πi p / N) - 1| < 1`. -/
def shortArc (N M : ℕ) [NeZero N] : Finset (ZMod N) :=
  univ.filter fun p ↦ 2 * (M : ℝ) * ‖ZMod.stdAddChar p - 1‖ < 1

theorem mem_shortArc (p : ZMod N) :
    p ∈ shortArc N M ↔ 2 * (M : ℝ) * ‖ZMod.stdAddChar p - 1‖ < 1 := by
  simp [shortArc]

private theorem short_packet {p : ZMod N} (hp : p ∈ shortArc N M) :
    (M : ℝ) / 2 ≤ ‖∑ j ∈ range M, ZMod.stdAddChar (-((j : ZMod N) * p))‖ := by
  have h (j : ℕ) (hj : j ∈ range M) :
      ‖ZMod.stdAddChar (-((j : ZMod N) * p)) - 1‖ ≤ 1 / 2 := by
    rw [map_neg_eq_conj, ← nsmul_eq_mul, map_nsmul_eq_pow, ← map_one (starRingEnd ℂ),
      ← map_sub, RCLike.norm_conj]
    have h₁ : ‖ZMod.stdAddChar p ^ j - 1‖ ≤ (j : ℝ) * ‖ZMod.stdAddChar p - 1‖ := by
      cases j with
      | zero => simp
      | succ j => simpa [AddChar.norm_apply] using norm_pow_sub_pow_le (ZMod.stdAddChar p) 1 j
    refine h₁.trans ?_
    calc
      _ ≤ (M : ℝ) * ‖ZMod.stdAddChar p - 1‖ := by gcongr; exact (mem_range.mp hj).le
      _ ≤ _ := by linarith only [(mem_shortArc p).mp hp]
  let S := ∑ j ∈ range M, ZMod.stdAddChar (-((j : ZMod N) * p))
  have hs : ‖S - M‖ ≤ (M : ℝ) / 2 := by
    have ht := (norm_sum_le _ _).trans (sum_le_sum h)
    simpa [sum_sub_distrib, nsmul_eq_mul, S, div_eq_mul_inv] using ht
  have ht := (norm_sub_le S (S - M)).trans (add_le_add_right hs _)
  rw [sub_sub_cancel, Complex.norm_natCast] at ht
  change _ ≤ ‖S‖
  linarith

/-- For `0 < M ≤ N`, the set `shortArc N M` has at most `4N/M` elements. -/
theorem card_shortArc (hm : 0 < M) (hN : M ≤ N) :
    (#(shortArc N M) : ℝ) * M ≤ 4 * N := by
  let S := (range M).image (fun j : ℕ ↦ (j : ZMod N))
  have hinj : Set.InjOn (fun j : ℕ ↦ (j : ZMod N)) (range M) := by
    intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hN),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hN)] using congrArg ZMod.val he
  have hS : #S = M := by rw [show S = _ from rfl, card_image_of_injOn hinj, card_range]
  let f (j : ZMod N) : ℂ := if j ∈ S then 1 else 0
  let F (p : ZMod N) := 𝔼 j, ZMod.stdAddChar (-(j * p)) * f j
  have hf : (𝔼 j, ‖f j‖ ^ 2) = (M : ℝ) / N := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card]
    simp only [f, apply_ite norm, norm_one, norm_zero, ite_pow, one_pow,
      zero_pow (by decide : 2 ≠ 0)]
    rw [sum_ite_mem, univ_inter, sum_const, hS, nsmul_eq_mul, mul_one]
  have hp (p) (hp : p ∈ shortArc N M) : ((M : ℝ) / 2 / N) ^ 2 ≤ ‖F p‖ ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    unfold F f
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, norm_div, Complex.norm_natCast]
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter, show S = _ from rfl, sum_image hinj]
    exact div_le_div_of_nonneg_right (short_packet hp) (Nat.cast_nonneg _)
  have he : (#(shortArc N M) : ℝ) * ((M : ℝ) / 2 / N) ^ 2 ≤ (M : ℝ) / N := by
    rw [← nsmul_eq_mul, ← sum_const, ← hf, parseval]
    exact (sum_le_sum hp).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (by intros; positivity))
  have hN' := NeZero.pos N
  field_simp at he
  linarith

end LGT.Winding
