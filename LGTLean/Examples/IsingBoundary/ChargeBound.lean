/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Overlap

/-!
# The total cost of one type of step

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For a function `h ≥ 0` of the subsets of `V` and a map `f` from subsets to a metric space, put
`mass h = ∑_u h(u)²`, `cost f u v = dist (f u) (f v) ^ 2` and
`spread h f = ∑_{u,v} h(u)² h(v)² cost f u v`, which is `2 (mass h)²` times the variance of `f`
under the probability proportional to `h²`. The energy of the moves by a pair is `edgeEnergy h f x y
= ∑_u min (h(u)²) (h(u + δ_x + δ_y)²) cost f u (u + δ_x + δ_y)`. `Histories src dst P w h` expresses
that `h ≥ 0` is a moment function with an expansion over edge sets:
`∑_{bdry D = a} w D u = h u * h (u + a)` with switchable weights `w ≥ 0`, and `h u * h (u + a) ≠ 0`
only if `a ⊆ P`. `collect g` is the sum of `g D F` over all pairs of edge sets with
`bdry D = bdry F`.

A step of the walk that compares a large jump with pair moves has the cost `charge w h f D F x p y`:
one copy moves by `{x, y}` while the other one differs from it by `{x, p}`, and the cost is that of
passing from the better of the two copies before the step to the better one after it, where the
better set is the one with the larger value of `h`. Summed over the pairs of edge sets with equal
boundaries, this cost is bounded by the energies of the three moves among `x`, `p` and `y`:
`c_{yp} E_{xp} + max (c_{xp}, c_{yp}) E_{xy} + c_{xp} E_{py}`, with `c = overlap h` and
`E = edgeEnergy h f`.

The energy uses the smaller of the two weights of a move. This is possible because each step starts
from the better of two sets and ends at the better of two sets.

## Main definitions

* `LGT.Ising.Boundary.conductance`: the smaller of the two weights `h(u)²` and `h(v)²`.
* `LGT.Ising.Boundary.edgeEnergy`: the energy of the moves by one pair.

## Main results

* `LGT.Ising.Boundary.Histories.charge_bound`: the bound above.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

/-- The weight of a move between `u` and `v`: the smaller of `h(u)²` and `h(v)²`. -/
def conductance (h : 𝕊 → ℝ) (u v : 𝕊) := min (h u ^ 2) (h v ^ 2)

/-- The energy of the moves by the pair `{x, y}`: the sum over `u` of
`min (h(u)²) (h(u + δ_x + δ_y)²)` times the squared distance of `f u` and `f (u + δ_x + δ_y)`. -/
def edgeEnergy (h : 𝕊 → ℝ) (f : 𝕊 → X) (x y : V) :=
  ∑ u, conductance h u (u + pairCharge x y) * cost f u (u + pairCharge x y)

omit [Fintype V] [DecidableEq V] in
theorem conductance_nonneg (u v : 𝕊) : 0 ≤ conductance h u v :=
  le_min (sq_nonneg _) (sq_nonneg _)

theorem edgeEnergy_nonneg (f : 𝕊 → X) (x y : V) : 0 ≤ edgeEnergy h f x y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (conductance_nonneg _ _) (cost_nonneg _ _ _)

omit [Fintype V] [DecidableEq V] in
private theorem choose_le (hh : ∀ u, 0 ≤ h u) (u v : 𝕊) :
    h u * h v ≤ h (better h u v) ^ 2 := by
  rw [better, sq]
  split_ifs with h'
  · exact mul_le_mul_of_nonneg_right h'.le (hh _)
  · exact mul_le_mul_of_nonneg_left (le_of_not_gt h') (hh _)

omit [Fintype V] [DecidableEq V] in
private theorem three_moves (f : 𝕊 → X) (u v r : 𝕊) (hh : ∀ u, 0 ≤ h u)
    {A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : q ≤ A * h (better h u v) ^ 2) (hr : q ≤ B * h (better h v r) ^ 2) :
    q * cost f (better h u v) (better h v r) ≤
      B * (conductance h u v * cost f u v) +
      max A B * (conductance h u r * cost f u r) +
      A * (conductance h v r * cost f v r) := by
  have hn (a b : 𝕊) : 0 ≤ conductance h a b * cost f a b :=
    mul_nonneg (conductance_nonneg _ _) (cost_nonneg _ _ _)
  have hn₁ := mul_nonneg hB (hn u v)
  have hn₂ := mul_nonneg (hA.trans (le_max_left A B)) (hn u r)
  have hn₃ := mul_nonneg hA (hn v r)
  unfold better at hu hr ⊢
  split_ifs at hu hr ⊢ with huv hvr
  · have hl := mul_le_mul_of_nonneg_right hu (cost_nonneg f v r)
    have he : conductance h v r = h v ^ 2 :=
      min_eq_left (pow_le_pow_left₀ (hh _) hvr.le 2)
    rw [he]
    linarith only [hn₁, hn₂, hl]
  · rw [cost_self, mul_zero]
    exact add_nonneg (add_nonneg hn₁ hn₂) hn₃
  · have hq : q ≤ max A B * conductance h u r := by
      rw [conductance, mul_min_of_nonneg _ _ (le_max_of_le_left hA)]
      exact le_min (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        (hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    linarith only [hn₁, hn₃, mul_le_mul_of_nonneg_right hq (cost_nonneg f u r)]
  have hl := mul_le_mul_of_nonneg_right hr (cost_nonneg f u v)
  have he : conductance h u v = h v ^ 2 :=
    min_eq_right (pow_le_pow_left₀ (hh _) (le_of_not_gt huv) 2)
  rw [he]
  linarith only [hn₂, hn₃, hl]

/-- The cost of the steps with vertices `x, p, y`, summed over all pairs of edge sets with equal
boundaries, is at most `c_{yp} E_{xp} + max (c_{xp}, c_{yp}) E_{xy} + c_{xp} E_{py}`, where
`c = overlap h` and `E = edgeEnergy h f`. -/
theorem Histories.charge_bound (H : Histories src dst P w h) (f : 𝕊 → X) (x p y : V) :
    collect src dst (fun D F ↦ charge w h f D F x p y) ≤
      overlap h y p * edgeEnergy h f x p +
      max (overlap h x p) (overlap h y p) * edgeEnergy h f x y +
      overlap h x p * edgeEnergy h f p y := by
  have he : edgeEnergy h f p y =
      ∑ u, conductance h (u + pairCharge x p) (u + pairCharge x y) *
        cost f (u + pairCharge x p) (u + pairCharge x y) := by
    refine Fintype.sum_equiv (Equiv.addRight (pairCharge x p)) _ _ ?_ |>.symm
    intro u
    rw [Equiv.coe_addRight, add_assoc, pair_add]
  rw [he, edgeEnergy, edgeEnergy, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  unfold charge
  rw [collect_sum]
  refine sum_le_sum fun u _ ↦ ?_
  rw [collect_mul]
  have hx := overlap_nonneg H.pos x p
  have hy := overlap_nonneg H.pos y p
  refine three_moves f _ _ _ H.pos hx hy ?_ ?_
  · refine le_trans ?_ ((H.mixed_pair (u := u) (x := x) (y := p) rfl).le.trans
      (mul_le_mul_of_nonneg_left (choose_le H.pos _ _) hx))
    exact collect_mono fun D F ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (H.nonneg _ _)
  have hc : u + pairCharge x p = u + pairCharge x y + pairCharge y p := by
    rw [add_assoc, pair_add]
  have hl := choose_le H.pos (u + pairCharge x p) (u + pairCharge x y)
  rw [mul_comm] at hl
  refine le_trans ?_ ((H.mixed_pair hc).le.trans (mul_le_mul_of_nonneg_left hl hy))
  exact collect_mono fun D F ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) (H.nonneg _ _)

end LGT.Ising.Boundary
