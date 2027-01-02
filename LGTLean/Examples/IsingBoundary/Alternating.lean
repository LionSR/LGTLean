/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Pairing

/-!
# One step of an alternating walk through two edge sets

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For an edge set `D` of a graph, `CanSwitch src dst D a` means that some subset of `D` has `a` as its
set of vertices of odd degree.

Suppose two sets `a` and `b` are both to be written as sums of pairs, `a` with pairs realized in an
edge set `D` and `b` with pairs realized in an edge set `F`. One removes pairs alternately from `a`
and from `b`, so that after each step the two remaining sets differ by at most one pair.
`Alternating p a b` is the state of this process: `a + b = {x, p}`, where `p` is the vertex at which
the walk started and `x ∈ a` is its current end. `Alternating.step` removes one pair `{x, y} ⊆ a`
and either closes the walk, when the two remaining sets become equal, or returns the same state with
the roles of `a` and `b` exchanged. No matching of the vertices is chosen in advance.

## Main definitions

* `LGT.Ising.Boundary.Alternating`: the state of an alternating walk.

## Main results

* `LGT.Ising.Boundary.Alternating.step`: one step of the walk.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E : Type*} [DecidableEq V] {src dst : E → V} {D F : Finset E}

local notation "𝕊" => V → ZMod 2

/-- The state of an alternating walk that started at `p`, with remaining vertex sets `a` and `b`:
there is `x ∈ a` with `a + b = δ_x + δ_p`. The case `x = p`, in which `a = b`, is the start of the
walk. -/
def Alternating (p : V) (a b : 𝕊) : Prop :=
  ∃ x, a x ≠ 0 ∧ a + b = pairCharge x p

/-- Let `a + b = δ_x + δ_p` with `x ∈ a`, and let some subset of the edge set `D` have boundary `a`.
Then there is `y ∈ a`, `y ≠ x`, such that some subset of `D` has boundary `{x, y}`. After removing
this pair from `a`, either the two remaining sets `b` and `a + δ_x + δ_y` are equal, or they form
again the state of a walk that started at `p`. -/
theorem Alternating.step [Finite V] {a b : 𝕊} {p : V} (h : Alternating p a b)
    (ha : CanSwitch src dst D a) :
    ∃ x y, a x ≠ 0 ∧ a + b = pairCharge x p ∧
      x ≠ y ∧ a y ≠ 0 ∧ CanSwitch src dst D (pairCharge x y) ∧
      (b = a + pairCharge x y ∨ Alternating p b (a + pairCharge x y)) := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨y, hxy, hy, h₁⟩ := ha.partner hx
  refine ⟨x, y, hx, h, hxy, hy, h₁, ?_⟩
  have hnew : b + (a + pairCharge x y) = pairCharge y p := by
    rw [add_left_comm, ← add_assoc, h, pair_comm x p, pair_add, pair_comm]
  by_cases hyp : y = p
  · exact Or.inl ((add_eq_zero_iff _ _).mp (by rw [hnew, hyp, pair_self]))
  have hby : b y ≠ 0 := by
    intro hy'
    have H := congrFun h y
    rw [Pi.add_apply, hy', add_zero, pair_other hxy.symm hyp] at H
    exact hy H
  exact Or.inr ⟨y, hby, hnew⟩

end LGT.Ising.Boundary
