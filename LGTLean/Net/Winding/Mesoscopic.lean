/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The choice of the side of a square and of the number of powers

Let `0 < d ≤ 1`, `n ≥ 1` and `L ≥ 1` with `512 n² ≤ dL` and `512 ≤ d L^{1/2}`. We find a dyadic
multiple `m = 2^k n` of `n` and a natural number `M ≥ 1` with

`512 m² ≤ dL`, `M² ≤ (d/2) m² / 64`, `d L^{1/2} / 1024 ≤ M ≤ L^{1/2}`.

These numbers serve in the counting of low energy states on a torus of length `L`: `m` is the side
of the square over which an order parameter is averaged, and `M` the number of powers of its
Fourier modes. Take `m` within a factor two of `(dL/512)^{1/2}`, and `M` the integral part of a
fixed multiple of `d L^{1/2}`.

## Main results

* `LGT.Winding.dyadic_tower_sizes`: the choice of `m` and `M`.
-/

noncomputable section

namespace LGT.Winding

variable {d : ℝ} {n L : ℕ}

private theorem choose_dyadic (hn : 0 < n) {x : ℝ} (hx : n ≤ x) :
    ∃ k : ℕ, x / 2 ≤ ((2 ^ k * n : ℕ) : ℝ) ∧ ((2 ^ k * n : ℕ) : ℝ) ≤ x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hn').mpr hx)
    (show (1 : ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hn'] at hk'
  refine ⟨k, ?_, ?_⟩
  · push_cast
    rw [pow_succ] at hk'
    linarith
  push_cast
  exact (le_div_iff₀ hn').mp hk

/-- Let `n, L ≥ 1`, `0 < d ≤ 1`, `512 n² ≤ dL` and `512 ≤ d L^{1/2}`. There are `k` and `M ≥ 1`
such that `m = 2^k n` satisfies `0 < m ≤ L`, `512 m² ≤ dL` and `M² ≤ (d/2) m² / 64`, and `M`
satisfies `d L^{1/2} / 1024 ≤ M`, `M² ≤ L` and `d L^{1/2} / 2¹⁴ ≤ M/14`. -/
theorem dyadic_tower_sizes (hn : 0 < n) (hd : 0 < d) (hd' : d ≤ 1) (hL : 0 < L)
    (h₁ : 512 * (n : ℝ) ^ 2 ≤ d * L) (h₂ : 512 ≤ d * Real.sqrt L) :
    ∃ k M : ℕ,
      let m := 2 ^ k * n
      0 < m ∧ m ≤ L ∧ 512 * (m : ℝ) ^ 2 ≤ d * L ∧ 0 < M ∧
        (M : ℝ) ^ 2 ≤ d / 2 * (m : ℝ) ^ 2 / 64 ∧
        d * Real.sqrt L / 1024 ≤ M ∧ (M : ℝ) ^ 2 ≤ L ∧
        d * Real.sqrt L / 2 ^ 14 ≤ (M : ℝ) / 14 := by
  let x := Real.sqrt (d * L / 512)
  let y := d * Real.sqrt L
  have hx : x ^ 2 = d * L / 512 := Real.sq_sqrt (by positivity)
  have hy : y ^ 2 = d ^ 2 * L := by
    unfold y
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hyr : 512 ≤ y := h₂
  have hxn : (n : ℝ) ≤ x := by
    apply le_of_sq_le_sq _ (by unfold x; positivity)
    rw [hx]
    linarith
  obtain ⟨k, hk, hk'⟩ := choose_dyadic hn hxn
  let m := 2 ^ k * n
  let M := ⌊y / 512⌋₊
  have hm : 0 < m := by unfold m; positivity
  have hm₁ : d * L ≤ 2048 * (m : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by unfold x; positivity) hk 2
    rw [div_pow, hx] at this
    unfold m
    linarith
  have hm₂ : 512 * (m : ℝ) ^ 2 ≤ d * L := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2
    rw [hx] at this
    unfold m
    linarith
  have hm₃ : (m : ℝ) ^ 2 ≤ L := by
    linarith only [hm₂, mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) L) hd', sq_nonneg (m : ℝ)]
  have hM : 0 < M := Nat.floor_pos.mpr (by linarith only [hyr])
  have hM₁ : (M : ℝ) ≤ y / 512 := Nat.floor_le (by unfold y; positivity)
  have hM₂ : y / 512 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM₃ : (M : ℝ) ^ 2 ≤ d ^ 2 * L / 512 ^ 2 := by
    rw [← hy, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hM₁ _
  refine ⟨k, M, hm, ?_, hm₂, hM, ?_, ?_, ?_, ?_⟩
  · have he : (m : ℝ) ≤ m ^ 2 := by
      have h : 1 ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    exact_mod_cast he.trans hm₃
  · change (M : ℝ) ^ 2 ≤ d / 2 * (m : ℝ) ^ 2 / 64
    linarith only [hM₃, mul_le_mul_of_nonneg_left hm₁ hd.le,
      show 0 ≤ d * (m : ℝ) ^ 2 by positivity]
  · change y / 1024 ≤ (M : ℝ)
    have hp : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith only [hp, hM₂]
  · have hd₂ : d ^ 2 ≤ 1 := by nlinarith
    linarith only [hM₃, mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) L) hd₂,
      Nat.cast_nonneg (α := ℝ) L]
  change y / 2 ^ 14 ≤ (M : ℝ) / 14
  have hp : (1 : ℝ) ≤ M := by exact_mod_cast hM
  linarith only [hp, hM₂]

end LGT.Winding
