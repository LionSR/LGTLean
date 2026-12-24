/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConditionalProjection
import LGTLean.Net.ConvolutionPower

/-!
# Two regions separated by a chain with values in a finite group

Let `G` be a finite group, `w : G → ℝ` positive, and consider configurations `(z, x, s, y)` with
`s = (s_1, …, s_n) ∈ G^n` and the weight
```
a(z, x) b(z, y) w(l⁻¹ s_1) w(s_1⁻¹ s_2) ⋯ w(s_n⁻¹ r),      l = l(z, x),  r = r(z, y),
```
where the finite sets of values of `x`, `y`, `z`, the positive factors `a`, `b` and the end points
`l`, `r` of the chain are arbitrary. Here `z` is frozen, and the chain `s` is the overlap of the
two regions `{x, s}` and `{s, y}`. Averaging over the first region and then over the second is
averaging over both up to an error which decays exponentially in the length of the overlap,
```
‖P_{z,y} P_{z,x} - P_z‖ ≤ C ρ^n,      ρ < 1,
```
with `C` and `ρ` depending on `w` only (`exists_forall_norm_condProj_chain_le`). For `w` of average
one with `w ≥ c` and `|w - 1| ≤ M` the bound is `ε (1 + ε) / (1 - ε)` with `ε = (1 - c)^n M`
(`norm_condProj_chain_le`).

This holds at every coupling: for the Boltzmann factor `w = exp(β Re χ)` the constant `ρ` tends to
one as `β` grows, and is less than one for every `β`.

This file mentions no gauge theory and belongs in QICLean.

## Main statements

* `LGT.ChainMixing.isNearProduct_chainWeight`, `LGT.ChainMixing.norm_condProj_chain_le`.
* `LGT.ChainMixing.exists_forall_norm_condProj_chain_le` — exponential decay in the overlap.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT.ChainMixing

open ConvolutionPower ConditionalProjection

universe u

variable {G X Y Z : Type*} [Group G] {n : ℕ}

/-- The weight of a chain in `G^n` with the factor `w(s⁻¹ s')` on every link, between the end points
`l(z, x)` and `r(z, y)`, with further factors depending on `(z, x)` and on `(z, y)`. -/
noncomputable def chainWeight (w : G → ℝ) (a : Z × X → ℝ) (b : Z × Y → ℝ) (l : Z × X → G)
    (r : Z × Y → G) (ω : Z × X × (Fin n → G) × Y) : ℝ :=
  a (ω.1, ω.2.1) * b (ω.1, ω.2.2.2) * ∏ i : Fin (n + 1),
    w (((Fin.cons (l (ω.1, ω.2.1)) ω.2.2.1 : Fin (n + 1) → G) i)⁻¹ *
      (Fin.snoc ω.2.2.1 (r (ω.1, ω.2.2.2)) : Fin (n + 1) → G) i)

/-- The variables outside the region `{s, y}`. -/
def outsideRight (ω : Z × X × (Fin n → G) × Y) : Z × X :=
  (ω.1, ω.2.1)

/-- The variables outside the region `{x, s}`. -/
def outsideLeft (ω : Z × X × (Fin n → G) × Y) : Z × Y :=
  (ω.1, ω.2.2.2)

variable {w : G → ℝ} {a : Z × X → ℝ} {b : Z × Y → ℝ} {l : Z × X → G} {r : Z × Y → G}

theorem chainWeight_pos (hw : ∀ g, 0 < w g) (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (ω : Z × X × (Fin n → G) × Y) : 0 < chainWeight w a b l r ω :=
  mul_pos (mul_pos (ha _) (hb _)) (prod_pos fun _ _ ↦ hw _)

theorem chainWeight_const_mul (κ : ℝ) (ω : Z × X × (Fin n → G) × Y) :
    chainWeight (fun g ↦ κ * w g) a b l r ω = κ ^ (n + 1) * chainWeight w a b l r ω := by
  simp only [chainWeight, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

variable [Fintype G] [DecidableEq G] [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z]

/-- **The joint weight of the two sides of a chain** is a product up to the convolution power of
`w`, which is close to one. -/
noncomputable def isNearProduct_chainWeight {c M : ℝ} (hw : ∀ g, c ≤ w g) (hmean : mean w = 1)
    (hM : ∀ g, |w g - 1| ≤ M) (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) :
    IsNearProduct (chainWeight (n := n) w a b l r) outsideRight outsideLeft Prod.fst
      ((1 - c) ^ n * M) where
  left := Prod.fst
  right := Prod.fst
  a x := (Fintype.card G : ℝ) ^ n * a x
  b := b
  k x y := convPow w (n + 1) ((l x)⁻¹ * r y)
  left_apply _ := rfl
  right_apply _ := rfl
  a_nonneg x := mul_nonneg (by positivity) (ha x).le
  b_nonneg y := (hb y).le
  abs_sub_le _ _ _ := abs_convPow_succ_sub_one_le hw hmean hM n _
  sum_eq := by
    rintro ⟨z, x⟩ ⟨z', y⟩ rfl
    have himg : (univ.filter fun ω : Z × X × (Fin n → G) × Y ↦
        outsideRight ω = (z, x) ∧ outsideLeft ω = (z, y)) =
        univ.image fun s : Fin n → G ↦ (z, x, s, y) := by
      ext ⟨z', x', s, y'⟩
      simp only [outsideRight, outsideLeft, mem_filter, mem_univ, true_and, Prod.mk.injEq,
        mem_image]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, -, rfl⟩
        exact ⟨s, rfl, rfl, rfl, rfl⟩
      · rintro ⟨s', rfl, rfl, rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    rw [himg, sum_image fun s _ s' _ h ↦ by simpa using h]
    simp only [chainWeight]
    rw [← mul_sum, sum_chain_eq_convPow]
    ring

/-- **Two regions overlapping in a chain of length `n`.** For `w` of average one with `w ≥ c > 0`
and `|w - 1| ≤ M`, the error is at most `ε (1 + ε) / (1 - ε)` with `ε = (1 - c)^n M`, provided
`ε < 1`. -/
theorem norm_condProj_chain_le {c M : ℝ} (hc : 0 < c) (hw : ∀ g, c ≤ w g) (hmean : mean w = 1)
    (hM : ∀ g, |w g - 1| ≤ M) (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (hε : (1 - c) ^ n * M < 1) :
    ‖condProj (chainWeight (n := n) w a b l r) outsideLeft *
        condProj (chainWeight w a b l r) outsideRight -
          condProj (chainWeight w a b l r) Prod.fst‖ ≤
      (1 - c) ^ n * M * (1 + (1 - c) ^ n * M) / (1 - (1 - c) ^ n * M) := by
  have hc1 : c ≤ 1 := by
    rw [← hmean, ← mean_const (G := G) c]
    exact mean_mono hw
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  exact norm_condProj_mul_condProj_sub_le
    (chainWeight_pos (fun g ↦ hc.trans_le (hw g)) ha hb)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr hc1) n) hM0) hε
    (isNearProduct_chainWeight hw hmean hM ha hb)

/-- **Exponential decay in the overlap, for every positive weight.** There are `C` and `ρ < 1`
depending on `w` only, such that for all finite sets `X`, `Y`, `Z`, all positive factors `a`, `b`,
all end points and every length `n` of the chain, averaging over `{x, s}` and then over `{s, y}` is
averaging over `{x, s, y}` up to an operator of norm at most `C ρ^n`. -/
theorem exists_forall_norm_condProj_chain_le (hw : ∀ g, 0 < w g) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (X Y Z : Type u) [Fintype X] [Fintype Y]
      [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (a : Z × X → ℝ) (b : Z × Y → ℝ)
      (l : Z × X → G) (r : Z × Y → G), (∀ x, 0 < a x) → (∀ y, 0 < b y) →
        ‖condProj (chainWeight (n := n) w a b l r) outsideLeft *
            condProj (chainWeight w a b l r) outsideRight -
              condProj (chainWeight w a b l r) Prod.fst‖ ≤ C * ρ ^ n := by
  have hκ : 0 < mean w :=
    mul_pos (by positivity) (sum_pos (fun g _ ↦ hw g) univ_nonempty)
  set w' : G → ℝ := fun g ↦ (mean w)⁻¹ * w g with hw'
  have hmean : mean w' = 1 := by
    rw [hw', mean, ← mul_sum, mul_left_comm]
    exact inv_mul_cancel₀ hκ.ne'
  have hpos : ∀ g, 0 < w' g := fun g ↦ mul_pos (inv_pos.mpr hκ) (hw g)
  obtain ⟨g₀, hg₀⟩ := Finite.exists_min w'
  obtain ⟨g₁, hg₁⟩ := Finite.exists_max fun g ↦ |w' g - 1|
  have hc1 : w' g₀ ≤ 1 := by
    rw [← hmean, ← mean_const (G := G) (w' g₀)]
    exact mean_mono hg₀
  set M := |w' g₁ - 1| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  refine ⟨4 * M, 1 - w' g₀, by positivity, sub_nonneg.mpr hc1, sub_lt_self _ (hpos g₀), ?_⟩
  intro n X Y Z _ _ _ _ _ _ a b l r ha hb
  have hscale : chainWeight (n := n) w' a b l r =
      fun ω ↦ (mean w)⁻¹ ^ (n + 1) * chainWeight w a b l r ω :=
    funext fun ω ↦ chainWeight_const_mul _ ω
  have hκ' : 0 < (mean w)⁻¹ ^ (n + 1) := pow_pos (inv_pos.mpr hκ) _
  rw [← condProj_const_mul hκ' outsideLeft, ← condProj_const_mul hκ' outsideRight,
    ← condProj_const_mul hκ' Prod.fst, ← hscale]
  set ε := (1 - w' g₀) ^ n * M with hε
  have hε0 : 0 ≤ ε := mul_nonneg (pow_nonneg (sub_nonneg.mpr hc1) n) hM0
  have hgoal : 4 * M * (1 - w' g₀) ^ n = 4 * ε := by rw [hε]; ring
  rw [hgoal]
  rcases le_or_gt ε (1 / 2) with h | h
  · refine (norm_condProj_chain_le (hpos g₀) hg₀ hmean hg₁ ha hb (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have hW := chainWeight_pos (n := n) (l := l) (r := r) hpos ha hb
    have h₁ := (isStarProjection_condProj hW outsideLeft).norm_le
    have h₂ := (isStarProjection_condProj hW outsideRight).norm_le
    have h₃ := (isStarProjection_condProj hW Prod.fst).norm_le
    have h₄ := (norm_mul_le (condProj (chainWeight (n := n) w' a b l r) outsideLeft)
      (condProj (chainWeight w' a b l r) outsideRight)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₂)
    exact (norm_sub_le _ _).trans (by linarith)

end LGT.ChainMixing
