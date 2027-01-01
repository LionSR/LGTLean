/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.PlaquettePainleve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bounds on the reflection coefficients of the one-plaquette integral

For `x > 0` the ratios `α_n = det I_{i-j+1}(x) / det I_{i-j}(x)` satisfy

* `0 < α_n ≤ 1` (`plaqAlpha_pos`, `plaqAlpha_le_one`);
* `1 - n / x ≤ α_n` for `n ≤ x` (`le_plaqAlpha`).

The second bound is a comparison argument for discrete Painlevé II: `ψ_n = 1 - n / x` is affine and
`ψ_n² ≤ 1 - n / x`, so that the quotient `α_n / ψ_n` has no minimum below one.  It is uniform in the
weak coupling phase, where `n / x` stays below one, and is the a priori input for the asymptotic
expansion there.
-/

open Finset

namespace LGT.OneLink

variable {x : ℝ}

/-- `α_n > 0`. -/
theorem plaqAlpha_pos (n : ℕ) : ∀ {x : ℝ}, 0 < x → 0 < plaqAlpha n x := by
  induction n with
  | zero => intro x _; rw [plaqAlpha_zero]; exact one_pos
  | succ n ih =>
    intro x hx
    let y : ℝ → ℝ := fun t ↦ t ^ (n + 1) * plaqAlpha (n + 1) t
    have hd : ∀ t, 0 < t → HasDerivAt y
        (t ^ (n + 1) * ((1 - plaqAlpha (n + 1) t ^ 2) * plaqAlpha n t)) t := fun t ht ↦ by
      refine ((hasDerivAt_pow (n + 1) t).mul (hasDerivAt_plaqAlpha_succ n ht)).congr_deriv ?_
      rw [Nat.add_sub_cancel, pow_succ]
      push_cast
      field_simp
      ring
    have hm : StrictMonoOn y (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Ioi] at ht
      rw [(hd t ht).deriv]
      exact mul_pos (pow_pos ht _) (mul_pos (plaqAlpha_sq_lt n ht) (ih ht))
    by_contra hneg
    have h1 : y x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hneg)
    have hc : y (x / 2) < 0 :=
      (hm (Set.mem_Ioi.2 (half_pos hx)) (Set.mem_Ioi.2 hx) (half_lt_self hx)).trans_le h1
    obtain ⟨t, ht0, ht⟩ := exists_between (lt_min (half_pos hx) (lt_min one_pos (neg_pos.2 hc)))
    obtain ⟨t1, t2, t3⟩ : t < x / 2 ∧ t < 1 ∧ t < -y (x / 2) := by simpa [lt_min_iff] using ht
    have h2 : y t < y (x / 2) := hm (Set.mem_Ioi.2 ht0) (Set.mem_Ioi.2 (half_pos hx)) t1
    have h3 : -1 ≤ plaqAlpha (n + 1) t := by nlinarith [plaqAlpha_sq_lt n ht0]
    have h4 : t ^ (n + 1) ≤ t := pow_le_of_le_one ht0.le t2.le (Nat.succ_ne_zero n)
    have h5 : -t ^ (n + 1) ≤ y t := by
      have := mul_le_mul_of_nonneg_left h3 (pow_pos ht0 (n + 1)).le
      simpa [y] using this
    linarith

/-- `α_n ≤ 1`. -/
theorem plaqAlpha_le_one (n : ℕ) (hx : 0 < x) : plaqAlpha n x ≤ 1 := by
  cases n with
  | zero => rw [plaqAlpha_zero]
  | succ n => nlinarith [plaqAlpha_sq_lt n hx, plaqAlpha_pos (n + 1) hx]

/-- **The a priori bound in the weak coupling phase**: `1 - n / x ≤ α_n(x)`. -/
theorem le_plaqAlpha (hx : 0 < x) (n : ℕ) : 1 - n / x ≤ plaqAlpha n x := by
  rcases le_or_gt x n with hn | hn
  · have : 1 ≤ (n : ℝ) / x := (one_le_div hx).2 hn
    linarith [plaqAlpha_pos n hx]
  let ψ : ℕ → ℝ := fun n ↦ 1 - n / x
  have hψ : ∀ k : ℕ, (k : ℝ) < x → 0 < ψ k := fun k hk ↦ sub_pos.2 ((div_lt_one hx).2 hk)
  obtain ⟨m, hm, hmin⟩ := exists_min_image (range ⌈x⌉₊) (fun k ↦ plaqAlpha k x / ψ k)
    ⟨n, mem_range.2 (Nat.lt_ceil.2 hn)⟩
  have hmx : (m : ℝ) < x := Nat.lt_ceil.1 (mem_range.1 hm)
  set ρ := plaqAlpha m x / ψ m with hρ
  have hρ0 : 0 < ρ := div_pos (plaqAlpha_pos m hx) (hψ m hmx)
  have hall : ∀ k : ℕ, ρ * ψ k ≤ plaqAlpha k x := fun k ↦ by
    rcases le_or_gt x k with hk | hk
    · have : ψ k ≤ 0 := sub_nonpos.2 ((one_le_div hx).2 hk)
      exact (mul_nonpos_of_nonneg_of_nonpos hρ0.le this).trans (plaqAlpha_pos k hx).le
    · exact (le_div_iff₀ (hψ k hk)).1 (hmin k (mem_range.2 (Nat.lt_ceil.2 hk)))
  suffices h : 1 ≤ ρ from
    (le_mul_of_one_le_left (hψ n hn).le h).trans (hall n)
  by_contra hlt
  rw [not_le] at hlt
  have hm' : plaqAlpha m x = ρ * ψ m := (div_mul_cancel₀ _ (hψ m hmx).ne').symm
  cases m with
  | zero =>
    have : ρ = 1 := by simp [hρ, ψ, plaqAlpha_zero]
    linarith
  | succ m =>
    have h0 := hall m
    have h2 := hall (m + 2)
    have hP := plaqAlpha_painleve m hx
    have hs := plaqAlpha_sq_lt m hx
    have ha := plaqAlpha_pos (m + 1) hx
    have hψm := hψ (m + 1) hmx
    have e1 : ψ m + ψ (m + 2) = 2 * ψ (m + 1) := by simp only [ψ]; push_cast; ring
    have e2 : 2 * ((m : ℝ) + 1) / x = 2 * (1 - ψ (m + 1)) := by simp only [ψ]; push_cast; ring
    have h3 : 2 * plaqAlpha (m + 1) x ≤ plaqAlpha (m + 2) x + plaqAlpha m x := by
      rw [hm']; linear_combination h0 + h2 - ρ * e1
    have h4 := mul_le_mul_of_nonneg_left h3 hs.le
    rw [hP, e2] at h4
    have h5 : 1 - plaqAlpha (m + 1) x ^ 2 ≤ 1 - ψ (m + 1) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos two_pos ha)
      linarith
    have h6 : ψ (m + 1) ≤ 1 := by
      have : 0 ≤ ((m + 1 : ℕ) : ℝ) / x := by positivity
      simp only [ψ]; linarith
    have h7 : plaqAlpha (m + 1) x < ψ (m + 1) := by
      rw [hm']; exact mul_lt_of_lt_one_left hψm hlt
    nlinarith

end LGT.OneLink
