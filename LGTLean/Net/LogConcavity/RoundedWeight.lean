/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.TwoSides

/-!
# Relative mean-square error of the integer output

Some small entries may vanish. Weighting by the original
sequence avoids any loss depending on its smallest entry.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

namespace Rates

private theorem mixed {x y a b : ℝ} (hp : 0 < x) (hy : 0 ≤ y) (hu : y ≤ x)
    (hb : 0 ≤ b) (h : x - y ≤ a * x + b) :
    |y / x - 1| ^ 2 * x ≤ a ^ 2 * x + 2 * b := by
  have hr : 0 ≤ 1 - y / x := sub_nonneg.mpr ((div_le_one hp).mpr hu)
  have hr' : 1 - y / x ≤ 1 := sub_le_self _ (by positivity)
  rw [abs_sub_comm, sq_abs]
  by_cases hx : 1 - y / x ≤ a
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hx 2) hp.le).trans
      (le_add_of_nonneg_right (by positivity))
  have ht : (1 - y / x - a) * x ≤ b := by
    rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [h]
  have hh := mul_le_mul (show 1 - y / x + a ≤ 2 by linarith only [hr', hx]) ht
    (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx)) hp.le) (by norm_num)
  linarith only [hh]

/-- The relative squared error splits into the error in the
ratios and the cost of dropping fractional parts. -/
def budget (K S : ℕ) (e : ℝ) := (2 * K * e) ^ 2 + 2 * (K + 1 : ℝ) * (2 * K + 1) / S

variable {N j K S : ℕ} {e : ℝ} {x : ℕ → ℝ} {R : Rates}

theorem Valid.weighted (h : R.Valid N j e x) (hS : 0 < S) :
    ∑ i ∈ window N j K, |R.unit N j S x * R.digits N j S i / x i - 1| ^ 2 * x i ≤
      budget K S e * ∑ i : Fin (N + 1), x i.val := by
  let u := R.unit N j S x
  let M := ∑ i : Fin (N + 1), x i.val
  have hu : 0 < u := h.unit_pos hS
  refine (sum_le_sum (g := fun i : Fin (N + 1) ↦
      (2 * K * e) ^ 2 * x i + 2 * ((K + 1) * u)) ?_).trans ?_
  · intro i hi
    obtain ⟨_, ht, hf⟩ := h.digits_spec hS hi
    exact mixed (h.pos _ (by omega)) (mul_nonneg hu.le (by positivity))
      ht (by positivity) hf
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, budget, add_mul ((2 * K * e) ^ 2)]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_univ_sum_of_nonneg (fun i : Fin (N + 1) ↦ (h.pos i.val (by omega)).le))
      (sq_nonneg _)) ?_
  have hc : ((window N j K).card : ℝ) ≤ 2 * K + 1 := by
    exact_mod_cast (window_card N j K).trans (min_le_right _ _)
  have hb : u ≤ M / S := (le_div_iff₀ (by positivity)).mpr (h.unit_bound hS)
  calc
    _ ≤ (2 * K + 1 : ℝ) * (2 * ((K + 1) * (M / S))) := by gcongr
    _ = _ := by dsimp [M]; ring

end Rates

end ManyBody.LogConcavity

end
