/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Movement

/-!
# One step in comparing a large switch with pair moves

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For a graph with edges `e` from `src e` to `dst e`, the boundary `bdry D` of an edge set `D` is its
set of vertices of odd degree, and `CanSwitch src dst D a` means that some subset of `D` has
boundary `a`. Let `P ⊆ V` be a set of terminals. Nonnegative weights `w D u`, for edge sets `D` and
vertex sets `u`, are switchable (`IsSwitchable`) if `w D (u + a) = w D u` for all `a ⊆ P` with
`CanSwitch src dst D a`. In the application `w D u` is the total weight of the pairs of edge sets
with symmetric difference `D` whose first member has boundary `u`.

Let `h` be a function of vertex sets, let `f` map them to a metric space and put
`cost f u v = dist (f u) (f v) ^ 2`. Of two sets, `better h u v` is the one with the larger value of
`h`. The aim of the files that follow is to bound the cost of the jump from `u` to `u + a` by the
costs of moves that each add one pair of terminals. The walk runs in two copies, with edge sets `D`
and `F`, which move alternately: if the remaining moves are `a` in the first copy and `b` in the
second, then the two copies differ by `a + b`, which is a single pair `{x, p}`. This file proves the
estimate for one step, in which the first copy moves by `{x, y}`.

## Main definitions

* `LGT.Ising.Boundary.IsSwitchable`: invariance of the weights under the switches allowed by `D`.
* `LGT.Ising.Boundary.charge`: the weighted cost of one step.
* `LGT.Ising.Boundary.fromVertex`: the sum of the costs of all steps that move a given vertex.
* `LGT.Ising.Boundary.remaining`: the weighted cost of the jump that is left.

## Main results

* `LGT.Ising.Boundary.IsSwitchable.step`: for `a + b = {x, p}` and `n ≥ 0`, `n * remaining D F a b ≤
  (n + 1) * (n * charge D F x p y + remaining F D b (a + {x, y}))`.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E X : Type*} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V}

/-- The weights `w D u` are invariant under switching: `w D (u + a) = w D u` whenever `a ⊆ P` is the
boundary of a subset of the edge set `D`. -/
def IsSwitchable (src dst : E → V) (P : Finset V) (w : Finset E → 𝕊 → ℝ) : Prop :=
  ∀ ⦃D a⦄, CanSwitch src dst D a → Supported P a → ∀ u, w D (u + a) = w D u

variable (P : Finset V) (w : Finset E → (V → ZMod 2) → ℝ) (h : (V → ZMod 2) → ℝ)
  (f : (V → ZMod 2) → X)

/-- The weighted cost of one step of the walk. Before the step the two copies are at `u` and at
`u + {x, p}`; the first one moves by `{x, y}`. The cost is that of passing from the better of the
two copies before the step to the better one after it, and the weight of the first copy is the
smaller of its weights before and after the step. -/
def charge (D F : Finset E) (x p y : V) : ℝ :=
  ∑ u, min (w D u) (w D (u + pairCharge x y)) * w F (u + pairCharge x p) *
    cost f (better h u (u + pairCharge x p)) (better h (u + pairCharge x p) (u + pairCharge x y))

/-- The sum of the step costs `charge w h f D F x p y` over all `p, y ∈ P`, for a fixed vertex `x`.
-/
def fromVertex (D F : Finset E) (x : V) : ℝ :=
  ∑ p ∈ P, ∑ y ∈ P, charge w h f D F x p y

/-- The weighted cost of the jump from the better of the two current sets to the final set `u + a`,
summed over the current set `u` of the first copy. The sets `a` and `b` are the moves that remain in
the first and in the second copy, so the second copy is at `u + a + b`. -/
def remaining (D F : Finset E) (a b : 𝕊) : ℝ :=
  ∑ u, w D u * w F (u + (a + b)) * cost f (better h u (u + (a + b))) (u + a)

variable {P w h f} {D F : Finset E}

theorem charge_nonneg (hw : ∀ D u, 0 ≤ w D u) (D F : Finset E) (x p y : V) :
    0 ≤ charge w h f D F x p y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (le_min (hw _ _) (hw _ _)) (hw _ _))
    (cost_nonneg _ _ _)

theorem fromVertex_nonneg (hw : ∀ D u, 0 ≤ w D u) (D F : Finset E) (x : V) :
    0 ≤ fromVertex P w h f D F x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ charge_nonneg hw _ _ _ _ _

/-- For `a = b` the two copies coincide and the remaining cost is that of the whole jump,
`∑_u w D u * w F u * cost f u (u + a)`. -/
theorem remaining_self (D F : Finset E) (a : 𝕊) :
    remaining w h f D F a a = ∑ u, w D u * w F u * cost f u (u + a) := by
  simp [remaining]

/-- **One step of the walk.** If `a + b = {x, p}` with `x, y ∈ P`, and if the pair `{x, y}` is the
boundary of a subset of `D`, then for every `n ≥ 0` the remaining cost `R` before the step, the cost
`c` of the step and the remaining cost `R'` after it, with the two copies exchanged, satisfy
`n R ≤ (n + 1) (n c + R')`. -/
theorem IsSwitchable.step (hw : ∀ D u, 0 ≤ w D u) (hs : IsSwitchable src dst P w)
    {a b : 𝕊} {x p y : V} (hab : a + b = pairCharge x p)
    (hd : CanSwitch src dst D (pairCharge x y)) (hx : x ∈ P) (hy : y ∈ P)
    {n : ℝ} (hn : 0 ≤ n) :
    n * remaining w h f D F a b ≤ (n + 1) *
      (n * charge w h f D F x p y + remaining w h f F D b (a + pairCharge x y)) := by
  have he := hs hd (supported_pair hx hy)
  unfold remaining charge
  rw [← Equiv.sum_comp (Equiv.addRight (a + b)) (fun u ↦
    w F u * w D (u + (b + (a + pairCharge x y))) *
      cost f (better h u (u + (b + (a + pairCharge x y)))) (u + b))]
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  have h₁ : u + (a + b) + (b + (a + pairCharge x y)) = u + pairCharge x y := by
    simp only [← add_assoc, cancel_pair]
  have h₂ : u + (a + b) + b = u + a := by rw [← add_assoc, cancel_pair]
  simp only [Equiv.coe_addRight, h₁, h₂, he, min_self]
  rw [hab]
  have ht := mul_le_mul_of_nonneg_left
    (cost_step f (better h u (u + pairCharge x p))
      (better h (u + pairCharge x p) (u + pairCharge x y)) (u + a) hn)
    (mul_nonneg (hw D u) (hw F (u + pairCharge x p)))
  linarith only [ht]

end LGT.Ising.Boundary
