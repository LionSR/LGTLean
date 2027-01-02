/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Poincare
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Replacing a pair move by moves along a path

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For a function `h` of subsets and a map `f` to a metric space let
`cost f u v = dist (f u) (f v) ^ 2`. The energy of the moves by a pair with the smaller of the two
weights is `edgeEnergy h f x y = ∑_u min (h(u)²) (h(u + δ_x + δ_y)²) cost f u (u + δ_x + δ_y)`, and
`directedEnergy h f x y` is the same sum with the weight `h(u)²` of the starting set.

A move by `{x, y}` can be replaced by moves through an intermediate vertex `z`, and a move from `x₀`
to `x_n` by the moves `{x_j, x_{j+1}}` along a sequence of vertices. In the second case the weight
at an intermediate set must be comparable with that at the start: if
`m² h(u)² ≤ h(u + δ_{x₀} + δ_{x_j})²` for all `u` and `j < n`, then
`m² E(x₀, x_n) ≤ n ∑_{j<n} E(x_j, x_{j+1})`, with `E = directedEnergy h f`. The vertices need not be
distinct.

## Main definitions

* `LGT.Ising.Boundary.directedEnergy`: the energy of pair moves weighted at their start.

## Main results

* `LGT.Ising.Boundary.edgeEnergy_split`: routing through one intermediate vertex.
* `LGT.Ising.Boundary.directedEnergy_path`: routing along a sequence of vertices.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V X : Type*} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

/-- The energy `∑_u h(u)² dist(f u, f(u + δ_x + δ_y))²` of the moves by `{x, y}`, weighted at their
starting set. -/
def directedEnergy (h : 𝕊 → ℝ) (f : 𝕊 → X) (x y : V) :=
  ∑ u, h u ^ 2 * cost f u (u + pairCharge x y)

theorem directedEnergy_nonneg (h : 𝕊 → ℝ) (f : 𝕊 → X) (x y : V) :
    0 ≤ directedEnergy h f x y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (cost_nonneg _ _ _)

omit [Fintype V] [DecidableEq V] in
private theorem move_split (h : 𝕊 → ℝ) (f : 𝕊 → X) (u v r : 𝕊) :
    conductance h u v * cost f u v ≤ 2 *
      (h u ^ 2 * cost f u r + h v ^ 2 * cost f v r) := by
  have hc := cost_step f u r v (show (0 : ℝ) ≤ 1 by norm_num)
  rw [show cost f r v = cost f v r by rw [cost, cost, dist_comm], one_mul, one_mul] at hc
  rw [conductance]
  have hw : 0 ≤ min (h u ^ 2) (h v ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  have hl := mul_le_mul_of_nonneg_right (min_le_left (h u ^ 2) (h v ^ 2)) (cost_nonneg f u r)
  have hr := mul_le_mul_of_nonneg_right (min_le_right (h u ^ 2) (h v ^ 2)) (cost_nonneg f v r)
  linarith only [mul_le_mul_of_nonneg_left hc hw, hl, hr]

/-- For every vertex `z`, the energy of the moves by `{x, y}` is at most `2 (E(x, z) + E(y, z))`,
where `E = directedEnergy h f`. -/
theorem edgeEnergy_split (h : 𝕊 → ℝ) (f : 𝕊 → X) (x y z : V) :
    edgeEnergy h f x y ≤ 2 * (directedEnergy h f x z + directedEnergy h f y z) := by
  unfold edgeEnergy directedEnergy
  rw [← Equiv.sum_comp (Equiv.addRight (pairCharge x y)) (fun v ↦ h v ^ 2 *
    cost f v (v + pairCharge y z)), ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  simp only [Equiv.coe_addRight, add_assoc, pair_add]
  exact move_split _ _ _ _ _

omit [Fintype V] [DecidableEq V] in
/-- Cauchy's inequality along a path: `dist(f u₀, f u_n)² ≤ n ∑_{j<n} dist(f u_j, f u_{j+1})²`. -/
theorem cost_path (f : 𝕊 → X) (u : ℕ → 𝕊) (n : ℕ) :
    cost f (u 0) (u n) ≤ n * ∑ j ∈ range n, cost f (u j) (u (j + 1)) := by
  refine le_trans (pow_le_pow_left₀ dist_nonneg
    (dist_le_range_sum_dist (fun j ↦ f (u j)) n) 2) ?_
  simpa only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, cost] using
    sum_mul_sq_le_sq_mul_sq (range n) (fun _ ↦ (1 : ℝ))
      (fun j ↦ dist (f (u j)) (f (u (j + 1))))

/-- Let `x₀, …, x_n` be vertices with `m² h(u)² ≤ h(u + δ_{x₀} + δ_{x_j})²` for all sets `u` and all
`j < n`. Then `m² E(x₀, x_n) ≤ n ∑_{j<n} E(x_j, x_{j+1})`, where `E = directedEnergy h f`. -/
theorem directedEnergy_path (h : 𝕊 → ℝ) (f : 𝕊 → X) (x : ℕ → V) (n : ℕ) {m : ℝ}
    (hm : ∀ j < n, ∀ u, m ^ 2 * h u ^ 2 ≤ h (u + pairCharge (x 0) (x j)) ^ 2) :
    m ^ 2 * directedEnergy h f (x 0) (x n) ≤
      n * ∑ j ∈ range n, directedEnergy h f (x j) (x (j + 1)) := by
  let s (j : ℕ) := pairCharge (x 0) (x j)
  let c (u : 𝕊) (j : ℕ) := cost f (u + s j) (u + s (j + 1))
  have hs (u : 𝕊) :
      m ^ 2 * (h u ^ 2 * cost f u (u + s n)) ≤
        n * ∑ j ∈ range n, h (u + s j) ^ 2 * c u j := by
    have hc := cost_path f (fun j ↦ u + s j) n
    rw [show s 0 = 0 by simp [s], add_zero] at hc
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hc (by positivity)) ?_
    rw [mul_left_comm, mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (hm j (mem_range.mp hj) u) (cost_nonneg _ _ _)) (by positivity)
  have hb := sum_le_sum (s := univ) (fun u _ ↦ hs u)
  rw [← mul_sum, ← mul_sum, sum_comm (t := range n)] at hb
  refine hb.trans_eq ?_
  congr 1
  refine sum_congr rfl fun j _ ↦ Fintype.sum_equiv (Equiv.addRight (s j)) _ _ fun u ↦ ?_
  rw [Equiv.coe_addRight, add_assoc]
  simp only [s, c, pair_add]

end LGT.Ising.Boundary
