/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.ChargeBound
import LGTLean.Examples.IsingBoundary.Spread

/-!
# The variance bounded by weighted energies of pair moves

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

With `c_{xy} = overlap h x y = ∑_u h(u) h(u + δ_x + δ_y)`, the load of the pair `{x, y}` is
`pairLoad P h x y = ∑_{p ∈ P} (c_{xp} + c_{yp} + max (c_{xp}, c_{yp}))`. The result is
`spread h f ≤ 4 ∑_{x,y ∈ P} pairLoad P h x y * edgeEnergy h f x y` for `f` with values in a real
inner product space. It is obtained by summing the bound for the steps with vertices `x, p, y` over
the three terminals.

The load is at most `3 #P mass h`, and it is at most `4 k mass h` if the rows of the overlaps
satisfy `∑_{p ∈ P} c_{xp} ≤ k mass h`, a bound on a susceptibility.

## Main definitions

* `LGT.Ising.Boundary.pairLoad`: the load of a pair.
* `LGT.Ising.Boundary.weightedPairs`: the sum of the energies of the pairs times their loads.

## Main results

* `LGT.Ising.Boundary.Histories.weighted`: `spread h f ≤ 4 * weightedPairs P h f`.
* `LGT.Ising.Boundary.pairLoad_size`, `LGT.Ising.Boundary.pairLoad_susceptibility`: the two bounds
  on the load.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

/-- The load of the pair `{x, y}`: the sum over the third terminal `p ∈ P` of the overlaps
`c_{xp} + c_{yp} + max (c_{xp}, c_{yp})`. -/
def pairLoad (P : Finset V) (h : 𝕊 → ℝ) (x y : V) :=
  ∑ p ∈ P, (overlap h x p + overlap h y p + max (overlap h x p) (overlap h y p))

/-- The sum over `x, y ∈ P` of the energy of the moves by `{x, y}` times the load of this pair. -/
def weightedPairs (P : Finset V) (h : 𝕊 → ℝ) (f : 𝕊 → X) :=
  ∑ x ∈ P, ∑ y ∈ P, pairLoad P h x y * edgeEnergy h f x y

/-- The load is at most three times the number of terminals times `∑_u h(u)²`. -/
theorem pairLoad_size (x y : V) : pairLoad P h x y ≤ 3 * (#P : ℝ) * mass h := by
  calc
    _ ≤ ∑ _p ∈ P, (mass h + mass h + mass h) := sum_le_sum fun p _ ↦
      add_le_add (add_le_add (overlap_le _ _ _) (overlap_le _ _ _))
        (max_le (overlap_le _ _ _) (overlap_le _ _ _))
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- For `h ≥ 0`, if `∑_{p ∈ P} overlap h x p ≤ k * mass h` for all `x ∈ P`, then the load of each
pair in `P` is at most `4 * k * mass h`. -/
theorem pairLoad_susceptibility (hp : ∀ u, 0 ≤ h u) {k : ℝ}
    (hk : ∀ x ∈ P, (∑ p ∈ P, overlap h x p) ≤ k * mass h)
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) : pairLoad P h x y ≤ 4 * k * mass h := by
  calc
    _ ≤ ∑ p ∈ P, 2 * (overlap h x p + overlap h y p) := by
      refine sum_le_sum fun p _ ↦ ?_
      rw [two_mul]
      exact add_le_add le_rfl (max_le (le_add_of_nonneg_right (overlap_nonneg hp _ _))
        (le_add_of_nonneg_left (overlap_nonneg hp _ _)))
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; linarith only [hk x hx, hk y hy]

private theorem count_three (P : Finset V) (g : V → V → ℝ) :
    (∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P,
      (overlap h y p * g x p + max (overlap h x p) (overlap h y p) * g x y +
        overlap h x p * g p y)) =
      ∑ x ∈ P, ∑ y ∈ P, pairLoad P h x y * g x y := by
  simp only [pairLoad, sum_mul, add_mul, sum_add_distrib]
  have h₁ : (∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P, overlap h y p * g x p) =
      ∑ x ∈ P, ∑ y ∈ P, ∑ p ∈ P, overlap h y p * g x y := by
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun p _ ↦ ?_
    rw [overlap_comm h p y]
  have h₂ : (∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P, overlap h x p * g p y) =
      ∑ x ∈ P, ∑ y ∈ P, ∑ p ∈ P, overlap h x p * g x y := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun p _ ↦ ?_
    rw [overlap_comm h p x]
  have h₃ : (∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P, max (overlap h x p) (overlap h y p) * g x y) =
      ∑ x ∈ P, ∑ y ∈ P, ∑ p ∈ P, max (overlap h x p) (overlap h y p) * g x y :=
    sum_congr rfl fun _ _ ↦ sum_comm
  rw [h₁, h₂, h₃]
  ring

/-- The unnormalized variance is at most four times the sum of the energies of the pair moves
weighted by their loads, for functions with values in a real inner product space. -/
theorem Histories.weighted {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : Histories src dst P w h) (f : 𝕊 → Y) : spread h f ≤ 4 * weightedPairs P h f := by
  refine (H.walk f).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [weightedPairs, ← count_three]
  exact sum_le_sum fun x _ ↦ sum_le_sum fun p _ ↦ sum_le_sum fun y _ ↦ H.charge_bound f x p y

end LGT.Ising.Boundary
