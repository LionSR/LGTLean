/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An isoperimetric inequality on the discrete torus

Let `g ≥ 0` be a function on `(ℤ/L)^D` that does not vanish on at most `ℓ^D / 2` points, `ℓ ≤ L`.
Then `∑_v g(v) ≤ 2 ℓ ∑_i ∑_v |g(v + e_i) - g(v)|` (`LGT.sum_le_mul_sum_abs_sub`). For the indicator
function of a set `C` with `|C| = n` and the least `ℓ` with `2 n ≤ ℓ^D` this is the bound
`|∂C| ≥ n / (2 ℓ)`, of the order `n^{1 - 1/D}`. The constant is not sharp.

*Proof.* For `y ∈ {0, …, ℓ - 1}^D` the sum over `v` of `|g(v + y) - g(v)|` is at most
`∑_i y_i ∑_v |g(v + e_i) - g(v)|`. For every `v` at least half of the points `v + y` are zeros of
`g`.

The file mentions no gauge theory.
-/

open Finset

namespace LGT

variable {D L : ℕ} [NeZero L] {g : (Fin D → ZMod L) → ℝ}

/-- The variation of a function under a translation is subadditive. -/
private theorem variation_add (u w : Fin D → ZMod L) :
    ∑ v, |g (v + (u + w)) - g v| ≤ ∑ v, |g (v + u) - g v| + ∑ v, |g (v + w) - g v| := by
  have h1 : ∑ v, |g (v + w) - g v| = ∑ v, |g (v + u + w) - g (v + u)| :=
    (Equiv.sum_comp (Equiv.addRight u) fun v ↦ |g (v + w) - g v|).symm
  rw [h1, ← sum_add_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  rw [← add_assoc, add_comm |g (v + u) - g v|]
  exact abs_sub_le _ _ _

private theorem variation_nsmul (u : Fin D → ZMod L) (k : ℕ) :
    ∑ v, |g (v + k • u) - g v| ≤ k * ∑ v, |g (v + u) - g v| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (variation_add _ _).trans (add_le_add_left ih _)

private theorem variation_sum (y : Fin D → ℕ) (s : Finset (Fin D)) :
    ∑ v, |g (v + ∑ i ∈ s, y i • Pi.single i (1 : ZMod L)) - g v| ≤
      ∑ i ∈ s, y i * ∑ v, |g (v + Pi.single i (1 : ZMod L)) - g v| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (variation_add _ _).trans (add_le_add (variation_nsmul _ _) ih)

/-- **An isoperimetric inequality on the discrete torus**, for functions that vanish on all but at
most `ℓ^D / 2` points. -/
theorem sum_le_mul_sum_abs_sub (hg : ∀ v, 0 ≤ g v) {ℓ : ℕ} (hℓ : ℓ ≤ L)
    (hs : 2 * #{v | g v ≠ 0} ≤ ℓ ^ D) :
    ∑ v, g v ≤ 2 * ℓ * ∑ i, ∑ v, |g (v + Pi.single i (1 : ZMod L)) - g v| := by
  classical
  set T := ∑ i, ∑ v, |g (v + Pi.single i (1 : ZMod L)) - g v| with hT
  rcases Nat.eq_zero_or_pos (ℓ ^ D) with h0 | hpos
  · have h1 : #{v | g v ≠ 0} = 0 := by omega
    have h2 : ∀ v, g v = 0 := fun v ↦ by
      by_contra h
      exact (Finset.card_eq_zero.1 h1 ▸ Finset.notMem_empty v) (by simpa using h)
    simp only [h2, sum_const_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
  let c : (Fin D → Fin ℓ) → Fin D → ZMod L := fun y i ↦ ((y i : ℕ) : ZMod L)
  have hc : ∀ y, c y = ∑ i, (y i : ℕ) • Pi.single i (1 : ZMod L) := fun y ↦ by
    funext j
    simp [c, Finset.sum_apply, Pi.single_apply]
  have hinj : Function.Injective c := fun y y' h ↦ funext fun i ↦ Fin.ext (by
    have h1 := congrArg ZMod.val (congrFun h i)
    simpa only [c, ZMod.val_natCast, Nat.mod_eq_of_lt ((y i).2.trans_le hℓ),
      Nat.mod_eq_of_lt ((y' i).2.trans_le hℓ)] using h1)
  -- the upper bound for every translation
  have hup : ∀ y, ∑ v, |g (v + c y) - g v| ≤ ℓ * T := fun y ↦ by
    rw [hc]
    refine (variation_sum _ _).trans ?_
    rw [hT, mul_sum]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact_mod_cast (y i).2.le
  -- the lower bound for every point
  have hlow : ∀ v, (ℓ : ℝ) ^ D / 2 * g v ≤ ∑ y, |g (v + c y) - g v| := fun v ↦ by
    have h1 : #{y | g (v + c y) ≠ 0} ≤ #{v | g v ≠ 0} :=
      card_le_card_of_injOn (fun y ↦ v + c y) (fun y hy ↦ by simpa using hy)
        fun y _ y' _ h ↦ hinj (add_left_cancel h)
    have h2 : #{y | g (v + c y) = 0} + #{y | g (v + c y) ≠ 0} = ℓ ^ D := by
      rw [card_filter_add_card_filter_not]
      simp
    have h3 : (ℓ : ℝ) ^ D / 2 ≤ #{y | g (v + c y) = 0} := by
      have h4 : ℓ ^ D ≤ 2 * #{y | g (v + c y) = 0} := by omega
      have h5 : (ℓ : ℝ) ^ D ≤ 2 * #{y | g (v + c y) = 0} := by exact_mod_cast h4
      linarith
    calc (ℓ : ℝ) ^ D / 2 * g v ≤ #{y | g (v + c y) = 0} * g v :=
          mul_le_mul_of_nonneg_right h3 (hg v)
      _ = ∑ y with g (v + c y) = 0, |g (v + c y) - g v| := by
          rw [sum_congr rfl fun y hy ↦ by
            rw [(mem_filter.1 hy).2, zero_sub, abs_neg, abs_of_nonneg (hg v)], sum_const,
            nsmul_eq_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h6 : (ℓ : ℝ) ^ D / 2 * ∑ v, g v ≤ (ℓ : ℝ) ^ D * (ℓ * T) := by
    rw [mul_sum]
    refine (sum_le_sum fun v _ ↦ hlow v).trans ?_
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ fun y _ ↦ hup y).trans_eq ?_
    simp
  have h7 : (0 : ℝ) < (ℓ : ℝ) ^ D := by exact_mod_cast hpos
  have h8 : (ℓ : ℝ) ^ D * ∑ v, g v ≤ (ℓ : ℝ) ^ D * (2 * ℓ * T) := by linarith
  exact le_of_mul_le_mul_left h8 h7

end LGT
