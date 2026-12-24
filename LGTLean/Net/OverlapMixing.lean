/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConditionalProjection
import LGTLean.Net.ConvolutionPower

/-!
# Two regions whose overlap sums to a convolution power

Consider configurations `(z, x, s, y)` with the weight `a(z, x) b(z, y) σ(s)`, where `σ` may depend
on `(z, x)` and `(z, y)` as well. Here `z` is frozen and `s` is the overlap of the two regions
`{x, s}` and `{s, y}`. Suppose that summing over the overlap gives a convolution power of a positive
function `w` on a finite group `G`,
```
∑ s, σ(s) = κ w^{*(N+1)}(H(z; x, y)),
```
for some function `H` with values in `G`. Then averaging over the first region and then over the
second is averaging over both up to an error exponentially small in `N`,
```
‖P_{z,y} P_{z,x} - P_z‖ ≤ C ρ^N,      ρ < 1,
```
with `C` and `ρ` depending on `w` only (`exists_forall_norm_condProj_overlap_le`). The sets of
values of all the variables, the positive factors `a` and `b`, the constant `κ` and the function `H`
are arbitrary.

This holds at every coupling: for the Boltzmann factor `w = exp(β Re χ)` the constant `ρ` tends to
one as `β` grows, and is less than one for every `β`. The hypothesis is verified for a chain of
elements of `G` in `LGTLean/Net/ChainMixing.lean` and for a rectangle of plaquettes in
`LGTLean/Gauge/RectangleMixing.lean`.

This file mentions no gauge theory and belongs in QICLean.

## Main statements

* `LGT.OverlapMixing.isNearProduct_overlapWeight`
* `LGT.OverlapMixing.exists_forall_norm_condProj_overlap_le` — exponential decay in the overlap.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT.OverlapMixing

open ConvolutionPower ConditionalProjection

universe u v

variable {G S X Y Z : Type*}

/-- The weight `a(z, x) b(z, y) σ(s)`, where `σ` depends on `(z, x)` and `(z, y)`. -/
def overlapWeight (a : Z × X → ℝ) (b : Z × Y → ℝ) (σ : Z × X → Z × Y → S → ℝ)
    (ω : Z × X × S × Y) : ℝ :=
  a (ω.1, ω.2.1) * b (ω.1, ω.2.2.2) * σ (ω.1, ω.2.1) (ω.1, ω.2.2.2) ω.2.2.1

/-- The variables outside the region `{s, y}`. -/
def outsideRight (ω : Z × X × S × Y) : Z × X :=
  (ω.1, ω.2.1)

/-- The variables outside the region `{x, s}`. -/
def outsideLeft (ω : Z × X × S × Y) : Z × Y :=
  (ω.1, ω.2.2.2)

variable {a : Z × X → ℝ} {b : Z × Y → ℝ} {σ : Z × X → Z × Y → S → ℝ}

theorem overlapWeight_pos (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (hσ : ∀ x y s, 0 < σ x y s)
    (ω : Z × X × S × Y) : 0 < overlapWeight a b σ ω :=
  mul_pos (mul_pos (ha _) (hb _)) (hσ _ _ _)

variable [Fintype S] [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z]

/-- If the sum over the overlap is a constant times a function which is close to one, the joint
weight of the variables on its two sides is nearly a product. -/
def isNearProduct_overlapWeight {κ ε : ℝ} {k : Z × X → Z × Y → ℝ} (hκ : 0 < κ)
    (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (hk : ∀ x y, |k x y - 1| ≤ ε)
    (hσk : ∀ z x y, ∑ s, σ (z, x) (z, y) s = κ * k (z, x) (z, y)) :
    IsNearProduct (overlapWeight a b σ) outsideRight outsideLeft Prod.fst ε where
  left := Prod.fst
  right := Prod.fst
  a x := κ * a x
  b := b
  k := k
  left_apply _ := rfl
  right_apply _ := rfl
  a_nonneg x := (mul_pos hκ (ha x)).le
  b_nonneg y := (hb y).le
  abs_sub_le x y _ := hk x y
  sum_eq := by
    classical
    rintro ⟨z, x⟩ ⟨z', y⟩ rfl
    have himg : (univ.filter fun ω : Z × X × S × Y ↦
        outsideRight ω = (z, x) ∧ outsideLeft ω = (z, y)) =
        univ.image fun s : S ↦ (z, x, s, y) := by
      ext ⟨z', x', s, y'⟩
      simp only [outsideRight, outsideLeft, mem_filter, mem_univ, true_and, Prod.mk.injEq,
        mem_image]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, -, rfl⟩
        exact ⟨s, rfl, rfl, rfl, rfl⟩
      · rintro ⟨s', rfl, rfl, rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    rw [himg, sum_image fun s _ s' _ h ↦ by simpa using h]
    simp only [overlapWeight]
    rw [← mul_sum, hσk]
    ring

/-- **Exponential decay in the overlap, for every positive weight.** There are `C` and `ρ < 1`
depending on the positive function `w` on the finite group `G` only, such that the following holds
for all finite sets of configurations and all positive factors `a`, `b`. If the sum over the overlap
`s` is a constant times the convolution power `w^{*(N+1)}` at a function of the other variables,
then averaging over `{x, s}` and over `{s, y}` is averaging over `{x, s, y}` up to an operator of
norm at most `C ρ^N`. -/
theorem exists_forall_norm_condProj_overlap_le [Group G] [Fintype G] [DecidableEq G] {w : G → ℝ}
    (hw : ∀ g, 0 < w g) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (N : ℕ) (S : Type v) (X Y Z : Type u) [Fintype S]
      [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq S] [DecidableEq X] [DecidableEq Y]
      [DecidableEq Z] (a : Z × X → ℝ) (b : Z × Y → ℝ) (σ : Z × X → Z × Y → S → ℝ) (κ : ℝ)
      (H : Z × X → Z × Y → G), (∀ x, 0 < a x) → (∀ y, 0 < b y) → (∀ x y s, 0 < σ x y s) → 0 < κ →
      (∀ z x y, ∑ s, σ (z, x) (z, y) s = κ * convPow w (N + 1) (H (z, x) (z, y))) →
        ‖condProj (overlapWeight a b σ) outsideLeft * condProj (overlapWeight a b σ) outsideRight -
          condProj (overlapWeight a b σ) Prod.fst‖ ≤ C * ρ ^ N := by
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
  intro N S X Y Z _ _ _ _ _ _ _ _ a b σ κ H ha hb hσ hκ hsum
  have hW := overlapWeight_pos ha hb hσ
  set ε := (1 - w' g₀) ^ N * M with hε
  have hε0 : 0 ≤ ε := mul_nonneg (pow_nonneg (sub_nonneg.mpr hc1) N) hM0
  have hgoal : 4 * M * (1 - w' g₀) ^ N = 4 * ε := by rw [hε]; ring
  rw [hgoal]
  rcases le_or_gt ε (1 / 2) with h | h
  · have hnear : IsNearProduct (overlapWeight a b σ) outsideRight outsideLeft Prod.fst ε :=
      isNearProduct_overlapWeight (mul_pos hκ (pow_pos hm (N + 1))) ha hb
        (fun x y ↦ abs_convPow_succ_sub_one_le hg₀ hmean hg₁ N (H x y)) fun z x y ↦ by
          rw [hsum, hpow, mul_assoc]
    refine (norm_condProj_mul_condProj_sub_le hW hε0 (by linarith) hnear).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have h₁ := (isStarProjection_condProj hW outsideLeft).norm_le
    have h₂ := (isStarProjection_condProj hW outsideRight).norm_le
    have h₃ := (isStarProjection_condProj hW Prod.fst).norm_le
    have h₄ := (norm_mul_le (condProj (overlapWeight a b σ) outsideLeft)
      (condProj (overlapWeight a b σ) outsideRight)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₂)
    exact (norm_sub_le _ _).trans (by linarith)

end LGT.OverlapMixing
