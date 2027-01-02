/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Histories
import LGTLean.Examples.IsingBoundary.CycleWalk

/-!
# Comparing the full variance with the sum of step weights
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

theorem spread_eq (h : 𝕊 → ℝ) (f : 𝕊 → X) :
    spread h f = ∑ a, ∑ u, h u ^ 2 * h (u + a) ^ 2 * cost f u (u + a) := by
  rw [spread, sum_comm (f := fun a u ↦ h u ^ 2 * h (u + a) ^ 2 * cost f u (u + a))]
  exact sum_congr rfl fun u _ ↦
    (Equiv.sum_comp (Equiv.addLeft u) (fun v ↦ h u ^ 2 * h v ^ 2 * cost f u v)).symm

theorem Histories.spread_at (H : Histories src dst P w h) (f : 𝕊 → X) (a : 𝕊) :
    (∑ u, h u ^ 2 * h (u + a) ^ 2 * cost f u (u + a)) =
      ∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, ∑ u,
        w D u * w F u * cost f u (u + a) := by
  conv_rhs =>
    enter [2, D]
    rw [sum_comm]
  rw [sum_comm (s := layer src dst a)]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [← sum_mul]
  rw [H.joint, ← sq, mul_pow]

private theorem layer_step {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : Histories src dst P w h) (f : 𝕊 → Y) (a : 𝕊) :
    (∑ u, h u ^ 2 * h (u + a) ^ 2 * cost f u (u + a)) ≤
      4 *
        ∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a,
          ∑ x ∈ P, fromVertex P w h f D F x := by
  by_cases ha : Supported P a
  · rw [H.spread_at f a]
    have hi (D F : Finset E) (hd : D ∈ layer src dst a) (hf : F ∈ layer src dst a) :=
      H.switch.compare_walk (h := h) (f := f) H.nonneg ha (mem_filter.mp hd).2 (mem_filter.mp hf).2
    have hc := sum_le_sum (s := layer src dst a) fun D hd ↦ sum_le_sum
      (s := layer src dst a) fun F hf ↦ hi D F hd hf
    simp only [← mul_sum, sum_add_distrib] at hc
    let B (D F : Finset E) := ∑ x ∈ P, fromVertex P w h f D F x
    have he : (∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, B F D) =
        ∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, B D F := sum_comm
    unfold B at he
    rw [he] at hc
    linarith only [hc]
  have ht (u : 𝕊) : h u * h (u + a) = 0 := by
    by_contra ht
    exact ha (H.support a u ht)
  simp only [← mul_pow, ht, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sum_const_zero]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    sum_nonneg fun _ _ ↦ fromVertex_nonneg H.nonneg _ _ _)

theorem Histories.walk {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : Histories src dst P w h) (f : 𝕊 → Y) :
    spread h f ≤ 4 *
      ∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P, collect src dst (fun D F ↦ charge w h f D F x p y) := by
  rw [spread_eq]
  have hc := sum_le_sum (s := univ) (fun a _ ↦ layer_step H f a)
  rw [← mul_sum] at hc
  change _ ≤ 4 *
    collect src dst (fun D F ↦ ∑ x ∈ P, fromVertex P w h f D F x) at hc
  simp only [fromVertex, collect_sum] at hc
  exact hc

end LGT.Ising.Boundary
