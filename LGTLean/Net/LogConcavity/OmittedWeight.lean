/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.CentralLower
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# How much weight must any sparse choice omit?

For s selected indices at least s of the middle 2s remain.
This gives a Gaussian lower bound with no power of N in front.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

namespace Profile

variable {N : ℕ} {x : ℕ → ℝ} (h : Profile N x) (S : Finset (Fin (N + 1)))

include h

theorem compare (hs : 4 * S.card ≤ N) :
    Real.exp (-(12 * (S.card : ℝ) ^ 2 / N)) * ∑ i ∈ S, x i.val ≤ ∑ i ∈ Sᶜ, x i.val := by
  let a : Fin (N + 1) := ⟨N / 2 - S.card, by omega⟩
  let b : Fin (N + 1) := ⟨N / 2 + S.card, by omega⟩
  let T := Ioc a b \ S
  have ht : S.card ≤ T.card := by
    have hu := le_card_sdiff S (Ioc a b)
    rw [Fin.card_Ioc] at hu
    dsimp only [T, a, b] at *
    omega
  let f := Real.exp (-(12 * (S.card : ℝ) ^ 2 / N))
  have hp : 0 ≤ f * x (N / 2) := mul_nonneg (Real.exp_pos _).le (h.pos _ (by omega)).le
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ S, f * x (N / 2) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h.peak.max _ (by omega)) (Real.exp_pos _).le
    _ ≤ ∑ _i ∈ T, f * x (N / 2) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hp
    _ ≤ ∑ i ∈ T, x i.val := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl, hr⟩ := mem_Ioc.mp (mem_sdiff.mp hi).1
      exact h.central hs hl hr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ hi ↦ mem_compl.mpr (mem_sdiff.mp hi).2) (fun i _ _ ↦ (h.pos i.val (by omega)).le)

theorem omitted (hs : 4 * S.card ≤ N) :
    Real.exp (-(12 * (S.card : ℝ) ^ 2 / N)) / 2 * ∑ i : Fin (N + 1), x i.val ≤
      ∑ i ∈ Sᶜ, x i.val := by
  have he : Real.exp (-(12 * (S.card : ℝ) ^ 2 / N)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hp : 0 ≤ ∑ i ∈ Sᶜ, x i.val := sum_nonneg fun i _ ↦ (h.pos _ (by omega)).le
  rw [← sum_add_sum_compl S]
  linarith only [h.compare S hs, mul_le_of_le_one_left hp he]

end Profile

end ManyBody.LogConcavity

end
