/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbours
import LGTLean.Gauge.Lattices.HypercubicTorusConnected
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sums of exponentials of the distance on the hypercubic torus

`∑_y e^{-c dist(x, y)}` is bounded uniformly in the period of the torus, for the distance in the
graph `LGT.hypercubicNeighbours` (`LGT.sum_exp_neg_dist_le`), which is invariant under translations
(`LGT.dist_hypercubicNeighbours_add`).
-/

open Finset ManyBody

noncomputable section

namespace LGT

variable {L d : ℕ}

/-- The distance on the torus is invariant under translations. -/
theorem dist_hypercubicNeighbours_add (x y v : Fin d → ZMod L) :
    (hypercubicNeighbours L d).dist (x + v) (y + v) = (hypercubicNeighbours L d).dist x y := by
  let e : hypercubicNeighbours L d ≃g hypercubicNeighbours L d :=
    { Equiv.addRight v with
      map_rel_iff' := fun {a b} ↦ by
        change (a + v ≠ b + v ∧ ∀ i, ∃ k : ℤ, |k| ≤ 1 ∧ (b + v) i = (a + v) i + k) ↔
          (a ≠ b ∧ ∀ i, ∃ k : ℤ, |k| ≤ 1 ∧ b i = a i + k)
        refine and_congr (not_congr (add_left_inj v)) (forall_congr' fun i ↦ exists_congr fun k ↦
          and_congr_right fun _ ↦ ?_)
        rw [Pi.add_apply, Pi.add_apply, add_right_comm]
        exact add_left_inj _ }
  exact SimpleGraph.Iso.dist_eq e x y

/-- Any two vertices are connected in the graph of neighbours. -/
theorem reachable_hypercubicNeighbours [NeZero L] [Fact (1 < L)] (x y : Fin d → ZMod L) :
    (hypercubicNeighbours L d).Reachable x y := by
  obtain ⟨p⟩ := hypercubicTorus_connected x y
  induction p with
  | nil v => exact .refl _
  | forward e p ih => exact (hypercubicNeighbours_adj_single _ _).reachable.trans ih
  | backward e p ih => exact (hypercubicNeighbours_adj_single _ _).symm.reachable.trans ih

/-- The bound of the sums of `e^{-c dist(x, ·)}` on the torus of dimension `d`. -/
def distanceSum (d : ℕ) (c : ℝ) : ℝ := ∑' r : ℕ, (2 * (r : ℝ) + 1) ^ d * Real.exp (-(c * r))

theorem summable_distanceSum (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun r : ℕ ↦ (2 * (r : ℝ) + 1) ^ d * Real.exp (-(c * r)) := by
  have h1 : Summable fun r : ℕ ↦ (3 : ℝ) ^ d * ((r : ℝ) ^ d * Real.exp (-c) ^ r) +
      (3 : ℝ) ^ d * Real.exp (-c) ^ r := by
    have h2 : ‖Real.exp (-c)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    refine ((summable_pow_mul_geometric_of_norm_lt_one d h2).mul_left _).add
      ((summable_geometric_of_norm_lt_one h2).mul_left _)
  refine Summable.of_nonneg_of_le (fun r ↦ by positivity) (fun r ↦ ?_) h1
  have h3 : Real.exp (-(c * r)) = Real.exp (-c) ^ r := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [h3, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h4 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    have h5 : (0 : ℝ) ≤ (0 : ℝ) ^ d := by positivity
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow]
    nlinarith
  · have h4 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    calc (2 * (r : ℝ) + 1) ^ d ≤ (3 * r) ^ d := by gcongr; linarith
      _ = 3 ^ d * r ^ d := mul_pow _ _ _
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- **The sum of `e^{-c dist(x, y)}` over the torus** is bounded uniformly in the period. -/
theorem sum_exp_neg_dist_le [NeZero L] [Fact (1 < L)] {c : ℝ} (hc : 0 < c) (x : Fin d → ZMod L) :
    ∑ y, Real.exp (-(c * (hypercubicNeighbours L d).dist x y)) ≤ distanceSum d c := by
  classical
  set f : (Fin d → ZMod L) → ℕ := fun y ↦ (hypercubicNeighbours L d).dist x y with hf
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image f)
    (fun y _ ↦ mem_image_of_mem f (mem_univ y))]
  refine le_trans (Finset.sum_le_sum fun r _ ↦ ?_)
    ((summable_distanceSum d hc).sum_le_tsum (univ.image f) fun r _ ↦ by positivity)
  have h1 : ∀ y ∈ univ.filter fun y ↦ f y = r,
      Real.exp (-(c * (hypercubicNeighbours L d).dist x y)) = Real.exp (-(c * r)) := fun y hy ↦ by
    rw [← (mem_filter.1 hy).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h2 : (univ.filter fun y ↦ f y = r) ⊆ graphBall (hypercubicNeighbours L d) x r := by
    intro y hy
    rw [mem_graphBall, ← (mem_filter.1 hy).2]
    exact ((reachable_hypercubicNeighbours x y).coe_dist_eq_edist).ge
  exact_mod_cast (card_le_card h2).trans (card_graphBall_hypercubicNeighbours_le x r)

end LGT

end
