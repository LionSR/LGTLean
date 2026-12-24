/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConditionalProjection
import LGTLean.Net.ConvolutionPower

/-!
# Two regions whose overlap sums to a convolution power

Let `W > 0` be a weight on a finite set `Ω`, and let `p`, `q` be maps on `Ω` which both determine a
third map `r`, as in `LGTLean/Net/ConditionalProjection.lean`: the variables outside the first
region, outside the second one, and outside their union. Suppose that the joint weight of `p = x`
and `q = y`, the sum over the overlap of the two regions, is
```
a(x) b(y) w^{*(N+1)}(H(x, y)),
```
where `w` is a positive function on a finite group `G`, with arbitrary factors `a, b ≥ 0` and an
arbitrary function `H` with values in `G`. Then averaging over the first region and then over the
second is averaging over both up to an error exponentially small in `N`,
```
‖P_q P_p - P_r‖ ≤ C ρ^N,      ρ < 1,
```
with `C` and `ρ` depending on `w` only (`exists_forall_norm_condProj_le`).

This holds at every coupling: for the Boltzmann factor `w = exp(β Re χ)` the constant `ρ` tends to
one as `β` grows, and is less than one for every `β`. For two rectangles of plaquettes, `N + 1` is
the number of plaquettes of the overlap (`LGTLean/Gauge/PlanarChart.lean`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT.OverlapMixing

open ConvolutionPower ConditionalProjection

universe u

/-- **Exponential decay in the overlap, for every positive weight.** There are `C` and `ρ < 1`
depending on the positive function `w` on the finite group `G` only, such that the following holds
for every weight on a finite set. If the joint weight of `p = x` and `q = y` is a function of `x`
times a function of `y` times the convolution power `w^{*(N+1)}` at a function of `x` and `y`, then
conditioning on `p` and then on `q` is conditioning on `r` up to an operator of norm at most
`C ρ^N`. -/
theorem exists_forall_norm_condProj_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {w : G → ℝ} (hw : ∀ g, 0 < w g) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (N : ℕ) (Ω X Y Z : Type u) [Fintype Ω] [Finite X]
      [Finite Y] [Finite Z] [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
      (W : Ω → ℝ) (p : Ω → X) (q : Ω → Y) (r : Ω → Z) (c : X → Z) (c' : Y → Z) (a : X → ℝ)
      (b : Y → ℝ) (H : X → Y → G), (∀ ω, 0 < W ω) → (∀ ω, r ω = c (p ω)) → (∀ ω, r ω = c' (q ω)) →
      (∀ x, 0 ≤ a x) → (∀ y, 0 ≤ b y) →
      (∀ x y, c x = c' y → jointWeight W p q x y = a x * b y * convPow w (N + 1) (H x y)) →
        ‖condProj W q * condProj W p - condProj W r‖ ≤ C * ρ ^ N := by
  have hm : 0 < mean w :=
    mul_pos (by positivity) (sum_pos (fun g _ ↦ hw g) univ_nonempty)
  set w' : G → ℝ := fun g ↦ (mean w)⁻¹ * w g with hw'
  have hmean : mean w' = 1 := by
    rw [hw', mean, ← mul_sum, mul_left_comm]
    exact inv_mul_cancel₀ hm.ne'
  have hpos : ∀ g, 0 < w' g := fun g ↦ mul_pos (inv_pos.mpr hm) (hw g)
  have hpow : ∀ (n : ℕ) (g : G), convPow w n g = mean w ^ n * convPow w' n g := fun n g ↦ by
    rw [hw', convPow_const_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hm.ne', one_pow, one_mul]
  obtain ⟨g₀, hg₀⟩ := Finite.exists_min w'
  obtain ⟨g₁, hg₁⟩ := Finite.exists_max fun g ↦ |w' g - 1|
  have hc1 : w' g₀ ≤ 1 := by
    rw [← hmean, ← mean_const (G := G) (w' g₀)]
    exact mean_mono hg₀
  set M := |w' g₁ - 1| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  refine ⟨4 * M, 1 - w' g₀, by positivity, sub_nonneg.mpr hc1, sub_lt_self _ (hpos g₀), ?_⟩
  intro N Ω X Y Z _ _ _ _ _ _ _ _ W p q r c c' a b H hW hp hq ha hb hJ
  set ε := (1 - w' g₀) ^ N * M with hε
  have hε0 : 0 ≤ ε := mul_nonneg (pow_nonneg (sub_nonneg.mpr hc1) N) hM0
  have hgoal : 4 * M * (1 - w' g₀) ^ N = 4 * ε := by rw [hε]; ring
  rw [hgoal]
  rcases le_or_gt ε (1 / 2) with h | h
  · have hnear : IsNearProduct W p q r ε :=
      { left := c
        right := c'
        a := fun x ↦ mean w ^ (N + 1) * a x
        b := b
        k := fun x y ↦ convPow w' (N + 1) (H x y)
        left_apply := hp
        right_apply := hq
        a_nonneg := fun x ↦ mul_nonneg (pow_pos hm _).le (ha x)
        b_nonneg := hb
        abs_sub_le := fun x y _ ↦ abs_convPow_succ_sub_one_le hg₀ hmean hg₁ N (H x y)
        jointWeight_eq := fun x y hxy ↦ by rw [hJ x y hxy, hpow]; ring }
    refine (norm_condProj_mul_condProj_sub_le hW hε0 (by linarith) hnear).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have h₁ := (isStarProjection_condProj hW q).norm_le
    have h₂ := (isStarProjection_condProj hW p).norm_le
    have h₃ := (isStarProjection_condProj hW r).norm_le
    have h₄ := (norm_mul_le (condProj W q) (condProj W p)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₂)
    exact (norm_sub_le _ _).trans (by linarith)

end LGT.OverlapMixing
