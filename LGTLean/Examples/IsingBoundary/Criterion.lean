/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTraceBounds

/-!
# The finite criterion for exponential decay at given dimensions

Discretize imaginary time with step `1/(m+1)`. This gives a classical Ising model on a box
`(ℤ/L)² × ℤ/N`, with bond parameter `τ = tanh (a/(m+1))` on spatial bonds and `w = exp (−2b/(m+1))`
(`stepTime b m`) on temporal bonds, where `b = −2β` and `β < 0` is the magnetic coupling of the dual
gauge theory. For a set `S` of vertices and `x ∈ S`, the exit weight `exitWeight _ _ S x` is the
sum, over the bonds `e` leaving `S`, of the parameter of `e` times the correlation of the spins at
`x` and at the end of `e` in `S`, in the model restricted to `S`. The finite criterion
`HasFiniteCriterion a β` says that for some fixed box sizes and infinitely many `m` there are a set
`S`, disjoint from the coordinate planes through the origin (`walls`), and `x ∈ S` with exit weight
at most `1/2`.

`CriterionAt L R a β` is the same condition with the dimensions of the box prescribed: spatial width
`L` and temporal length `R`, which is `R (m+1)` time steps. Keeping track of `R` allows a bound on
the spectral gap of the torus of width `L` in terms of `R`.

## Main definitions

* `LGT.Ising.Boundary.CriterionAt`: the finite criterion for a box of width `L` and length `R`.

## Main results

* `LGT.Ising.Boundary.CriterionAt.finite`: it implies `HasFiniteCriterion a β`.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement

/-- For infinitely many time steps `1/(m+1)`, the box of spatial width `L` and temporal length `R`,
with `R (m+1)` time slices, contains a set of vertices that avoids the coordinate planes through the
origin and has a point with exit weight at most `1/2`. -/
def CriterionAt (L R : ℕ) [NeZero L] [NeZero R] (a β : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ U : Finset (Box (sides L (R * (m + 1)))),
    Disjoint U (walls _) ∧ ∃ x ∈ U, exitWeight _ (stepPlane a β m) U x ≤ 1 / 2

/-- The criterion for a box with given dimensions implies the finite criterion
`HasFiniteCriterion a β`, in which the dimensions are arbitrary. -/
theorem CriterionAt.finite {L R : ℕ} [NeZero L] [NeZero R] {a β : ℝ}
    (h : CriterionAt L R a β) : HasFiniteCriterion a β := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne R)
  exact ⟨l, t, h⟩

end LGT.Ising.Boundary
