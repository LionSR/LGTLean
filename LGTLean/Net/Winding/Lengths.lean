/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.PlaneMass

/-!
# Distributing powers among the modes

For a mode of mass m choose the largest integer k with k² ≤ A m,
subject to a common cap M. A lower bound on the total mass then gives
a lower bound on the sum of k². The cardinality term is the cost of
discarding the fractional parts.
-/

open Finset

noncomputable section

namespace LGT.Winding

variable {N M R : ℕ} [NeZero N] {d A : ℝ}

/-- The total mass on the two arcs controls the number of powers that
can be used, even if no single mode carries a fixed fraction. -/
theorem exists_lengths (m : ZMod N × ZMod N → ℝ)
    (hR : 0 < R) (hN : R ≤ N) (hm : ∀ p, 0 ≤ m p)
    (ha : d / 2 ≤ ∑ p ∈ shortArc N R ×ˢ shortArc N R, m p)
    (hA : 0 ≤ A) (hb : 4 * ((M : ℝ) ^ 2 + (4 * (N : ℝ) / R) ^ 2) ≤ A * d) :
    ∃ (I : Finset (ZMod N × ZMod N)) (K : ZMod N × ZMod N → ℕ),
      (M : ℝ) ^ 2 ≤ ∑ p ∈ I, (K p : ℝ) ^ 2 ∧
      ∀ p ∈ I, p ∈ shortArc N R ×ˢ shortArc N R ∧
        0 < m p ∧ K p ≤ M ∧ (K p : ℝ) ^ 2 ≤ A * m p := by
  let S := shortArc N R ×ˢ shortArc N R
  let I := S.filter fun p ↦ 0 < m p
  let k (p) := ⌊Real.sqrt (A * m p)⌋₊
  let K (p) := min M (k p)
  have hc : (#I : ℝ) ≤ (4 * (N : ℝ) / R) ^ 2 := by
    have hc' : (#(shortArc N R) : ℝ) ≤ 4 * (N : ℝ) / R :=
      (le_div_iff₀ (by positivity)).mpr (card_shortArc hR hN)
    calc
      _ ≤ (#S : ℝ) := by exact_mod_cast card_filter_le S _
      _ = (#(shortArc N R) : ℝ) ^ 2 := by rw [show S = _ from rfl, card_product, Nat.cast_mul, sq]
      _ ≤ _ := by gcongr
  have hi : d / 2 ≤ ∑ p ∈ I, m p := by
    refine ha.trans_eq ?_
    symm
    exact sum_subset (filter_subset _ _) fun p hp hp' ↦ le_antisymm (not_lt.mp
      (fun h ↦ hp' (mem_filter.mpr ⟨hp, h⟩))) (hm p)
  refine ⟨I, K, ?_, ?_⟩
  · by_cases h : ∀ p ∈ I, k p ≤ M
    · have h₁ (p) (hp : p ∈ I) : A * m p ≤ 2 * ((K p : ℝ) ^ 2 + 1) := by
        have h₂ : Real.sqrt (A * m p) < (K p : ℝ) + 1 := by
          rw [show K p = k p from min_eq_right (h p hp)]
          exact Nat.lt_floor_add_one _
        have h₃ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂.le 2
        rw [Real.sq_sqrt (mul_nonneg hA (hm p))] at h₃
        linarith only [h₃, sq_nonneg ((K p : ℝ) - 1)]
      have h₂ := sum_le_sum h₁
      rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h₂
      linarith only [h₂, hb, hc, mul_le_mul_of_nonneg_left hi hA]
    push Not at h
    obtain ⟨p, hp, hk⟩ := h
    have he := single_le_sum (f := fun p ↦ (K p : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) hp
    rwa [show K p = M from min_eq_left hk.le] at he
  intro p hp
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  refine ⟨h₁, h₂, min_le_left _ _, ?_⟩
  calc
    _ ≤ (k p : ℝ) ^ 2 := by gcongr; exact min_le_right _ _
    _ ≤ (Real.sqrt (A * m p)) ^ 2 := by gcongr; exact Nat.floor_le (Real.sqrt_nonneg _)
    _ = _ := Real.sq_sqrt (mul_nonneg hA (hm p))

end LGT.Winding
