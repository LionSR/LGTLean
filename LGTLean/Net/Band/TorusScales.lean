/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.TransportScales

/-!
# Discrete transport on a torus, choice of scales

The terms are indexed by links. The support of the term anchored at
a link lies within distance two of its initial vertex. A step of
truncated propagation through `u` layers enlarges the radius to
`4 * u + 2`. On the square torus every such enlarged support meets at
most `2 * (4 * (4 * u + 2) + 1)^2` enlarged supports.
-/

open Filter Topology

noncomputable section

namespace LGT

/-- Scalar inequalities used in the proof of macroscopic erasure. The
geometric separation is at least `L / K`, the interaction bound is `B`
and the spectral separation from the lower edge is `Δ`. -/
structure TorusScales (L K : ℕ) (B Δ : ℝ) where
  /-- Number of steps in parameter space. -/
  N : ℕ
  /-- Time cutoff for the filter. -/
  T : ℝ
  /-- Radius in the original interaction graph. -/
  u : ℕ
  /-- Radius in the graph of enlarged interactions. -/
  r : ℕ
  /-- Maximum number of enlarged supports meeting one enlarged support. -/
  a : ℕ
  /-- Upper bound on the number of links. -/
  Q : ℝ
  steps : 0 < N
  time : 0 ≤ T
  radius : 1 ≤ u
  volume : 2 * (L : ℝ) ^ 2 ≤ Q
  overlaps : 2 * (4 * (4 * u + 2) + 1) ^ 2 ≤ a
  space : K * (2 * (4 * u + 2) * r) < L
  mesh : Q * (B / N) ≤ Δ / 4
  short : Q * (B / N) * T ≤ 1
  transfer : N * stepError 1 (Δ / 4) Q B (B / N) (162 * B) u T < 1
  total : pathError 1 (Δ / 4) Q B (B / N) (162 * B) u T a N r ≤ 1 / 2

private theorem exists_scale (L : ℕ) : ∃ n : ℕ, n ^ 12 ≤ L ∧ L < (n + 1) ^ 12 := by
  have he : ∃ n : ℕ, L < (n + 1) ^ 12 :=
    ⟨L, (Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by decide) _)⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  cases h : Nat.find he with
  | zero => simp
  | succ n =>
    have hn : n < Nat.find he := by omega
    exact le_of_not_gt (Nat.find_min he hn)

set_option maxRecDepth 4096 in
/-- A consistent choice of all scales for every sufficiently large torus. -/
theorem eventually_torusScales (K : ℕ) (B : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ᶠ L : ℕ in atTop, Nonempty (TorusScales L K B Δ) := by
  let A := ⌈2 * Real.exp 1 * (162 * B) + 1⌉₊ + 1
  have hA : 2 * Real.exp 1 * (162 * B) + 1 ≤ (A : ℝ) := by
    exact le_trans (Nat.le_ceil _) (by unfold A; push_cast; linarith)
  let C := (2 : ℝ) * 2 ^ 24
  let D := 2 * (16 * A + 9) ^ 2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((eventually_transport_scales (show 0 < Δ / 4 by positivity) hA C B D).and
      (eventually_gt_atTop (K * 2 * (4 * A + 2))))
  filter_upwards [eventually_ge_atTop (n₀ ^ 12)] with L hL
  obtain ⟨n, hnL, hLn⟩ := exists_scale L
  have hn : n₀ ≤ n := by
    by_contra! h
    exact (hLn.trans_le ((Nat.pow_le_pow_left h 12).trans hL)).false
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, hK⟩ := hn₀ n hn
  have hn' : 0 < n := Nat.zero_lt_of_lt hK
  have hA' : 0 < A := Nat.succ_pos _
  refine ⟨⟨n ^ 60, (n : ℝ) ^ 2, A * n ^ 2, n ^ 8, D * n ^ 4, C * (n : ℝ) ^ 24,
    by positivity, by positivity, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩⟩
  · have hnL' : (L : ℝ) ≤ (2 * (n : ℝ)) ^ 12 := by
      exact_mod_cast hLn.le.trans (Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * n) 12)
    unfold C
    calc
      _ ≤ 2 * ((2 * (n : ℝ)) ^ 12) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        hnL' 2) (by norm_num)
      _ = _ := by ring
  · have hn2 : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : 4 * (4 * (A * n ^ 2) + 2) + 1 ≤ (16 * A + 9) * n ^ 2 := by linarith only [hn2]
    unfold D
    calc
      _ ≤ 2 * ((16 * A + 9) * n ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2)
      _ = _ := by ring
  · have hn2 : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : 4 * (A * n ^ 2) + 2 ≤ (4 * A + 2) * n ^ 2 := by linarith only [hn2]
    calc
      _ ≤ K * (2 * ((4 * A + 2) * n ^ 2) * n ^ 8) := Nat.mul_le_mul_left K
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h))
      _ = K * 2 * (4 * A + 2) * n ^ 10 := by ring
      _ < n * n ^ 10 := Nat.mul_lt_mul_of_pos_right hK (by positivity)
      _ = n ^ 11 := by ring
      _ ≤ n ^ 12 := Nat.pow_le_pow_right hn' (by decide)
      _ ≤ L := hnL
  · push_cast
    exact h₁
  · push_cast
    exact h₂
  · push_cast
    exact h₃
  · push_cast
    exact h₄

end LGT
