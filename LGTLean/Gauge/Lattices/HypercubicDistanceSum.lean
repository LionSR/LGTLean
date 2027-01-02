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
(`LGT.dist_hypercubicNeighbours_add`). The sharper constants `cubeMass` and `cubeMoment` come
from geometric mixtures of cubes. They keep the original exponential rate even for second moments.
These geometric estimates belong in QICLean.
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

variable {c : ℝ}

private theorem exp_layers (hc : 0 < c) (n : ℕ) : HasSum
    (fun r : ℕ ↦ if n ≤ r then (1 - Real.exp (-c)) * Real.exp (-(c * r)) else 0)
    (Real.exp (-(c * n))) := by
  have h : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  apply (hasSum_nat_add_iff' n).mp
  rw [sum_eq_zero (fun i hi ↦ ite_eq_right (not_le_of_gt (mem_range.mp hi))), sub_zero]
  have h1 := ((hasSum_geometric_of_lt_one (Real.exp_pos _).le h).mul_left
    (1 - Real.exp (-c))).mul_right (Real.exp (-(c * n)))
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr h.ne'), one_mul] at h1
  refine h1.congr_fun fun i ↦ ?_
  rw [ite_eq_left (Nat.le_add_left n i), ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
  push_cast
  congr 2
  ring

/-- Sum a function with exponentially decreasing weights using bounds
on its sums over balls. The function itself need not have a sign. -/
theorem sum_exp_mul_le_of_layers {X : Type*} [Fintype X] {f : X → ℝ} {ρ : X → ℕ}
    {g : ℕ → ℝ} {s : ℝ} (hc : 0 < c)
    (h : ∀ r, ∑ x ∈ univ.filter (fun x ↦ ρ x ≤ r), f x ≤ g r)
    (hs : HasSum (fun r : ℕ ↦ (1 - Real.exp (-c)) * (Real.exp (-(c * r)) * g r)) s) :
    ∑ x, Real.exp (-(c * ρ x)) * f x ≤ s := by
  refine hasSum_le ?_ (hasSum_sum fun x _ ↦ (exp_layers hc (ρ x)).mul_right (f x)) hs
  intro r
  simp_rw [ite_mul, zero_mul, ← sum_filter, ← mul_sum, mul_assoc]
  have hx := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h r) (Real.exp_pos _).le)
    (sub_nonneg.mpr hx.le)

/-- Mass of the exponential in the maximum norm on the infinite lattice. -/
def cubeMass (D : ℕ) (c : ℝ) := (1 - Real.exp (-c)) * distanceSum D c

/-- Second moment in one direction, without division by the mass. -/
def cubeMoment (D : ℕ) (c : ℝ) := (cubeMass (D + 2) c - cubeMass D c) / 12

theorem cubeMass_hasSum (D : ℕ) (hc : 0 < c) :
    HasSum (fun r : ℕ ↦ (1 - Real.exp (-c)) * (Real.exp (-(c * r)) * (2 * r + 1) ^ D))
      (cubeMass D c) := by
  refine ((summable_distanceSum D hc).hasSum.mul_left (1 - Real.exp (-c))).congr_fun fun r ↦ ?_
  rw [mul_comm (Real.exp _)]

theorem cubeMoment_hasSum (D : ℕ) (hc : 0 < c) :
    HasSum (fun r : ℕ ↦ (1 - Real.exp (-c)) * (Real.exp (-(c * r)) *
      ((2 * r + 1) ^ D * (r * (r + 1 : ℝ) / 3)))) (cubeMoment D c) := by
  refine (((cubeMass_hasSum (D + 2) hc).sub (cubeMass_hasSum D hc)).div_const 12).congr_fun
    fun r ↦ ?_
  rw [pow_add]
  ring

theorem cubeMass_pos (D : ℕ) (hc : 0 < c) : 0 < cubeMass D c := by
  have h : 0 < distanceSum D c :=
    (summable_distanceSum D hc).tsum_pos (fun _ ↦ by positivity) 0 (by simp)
  exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))) h

theorem cubeMoment_nonneg (D : ℕ) (hc : 0 < c) : 0 ≤ cubeMoment D c := by
  have hx := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  rw [← (cubeMoment_hasSum D hc).tsum_eq]
  exact tsum_nonneg fun _ ↦ by positivity

/-- **Sharp uniform mass bound** for the graph of neighbours. -/
theorem sum_exp_neg_dist_le_cubeMass {L D : ℕ} [NeZero L] [Fact (1 < L)] (hc : 0 < c)
    (x : Fin D → ZMod L) :
    ∑ y, Real.exp (-(c * (hypercubicNeighbours L D).dist x y)) ≤ cubeMass D c := by
  refine le_trans (le_of_eq ?_) (sum_exp_mul_le_of_layers (ρ := (hypercubicNeighbours L D).dist x)
    (f := fun _ ↦ 1) hc (fun r ↦ ?_) (cubeMass_hasSum D hc))
  · simp
  rw [sum_const, nsmul_eq_mul, mul_one]
  have h : (univ.filter fun y ↦ (hypercubicNeighbours L D).dist x y ≤ r) ⊆
      graphBall (hypercubicNeighbours L D) x r := by
    intro y hy
    rw [mem_graphBall, ← (reachable_hypercubicNeighbours x y).coe_dist_eq_edist]
    exact_mod_cast (mem_filter.mp hy).2
  exact_mod_cast (card_le_card h).trans (card_graphBall_hypercubicNeighbours_le x r)

theorem cubeMass_le (D : ℕ) (c : ℝ) : cubeMass D c ≤ distanceSum D c :=
  mul_le_of_le_one_left (tsum_nonneg fun _ ↦ by positivity)
    (sub_le_self _ (Real.exp_pos _).le)

/-- **The sum of `e^{-c dist(x, y)}` over the torus** is bounded uniformly in the period. -/
theorem sum_exp_neg_dist_le [NeZero L] [Fact (1 < L)] {c : ℝ} (hc : 0 < c) (x : Fin d → ZMod L) :
    ∑ y, Real.exp (-(c * (hypercubicNeighbours L d).dist x y)) ≤ distanceSum d c :=
  (sum_exp_neg_dist_le_cubeMass hc x).trans (cubeMass_le _ c)

end LGT

end
