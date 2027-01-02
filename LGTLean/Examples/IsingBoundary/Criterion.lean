/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTraceBounds

/-!
# The finite criterion at specified dimensions

Here both parameters in the finite criterion remain visible.
The temporal length R is measured before refining the time mesh.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement

/-- The box has spatial width L and temporal length R. -/
def CriterionAt (L R : ℕ) [NeZero L] [NeZero R] (a β : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ U : Finset (Box (sides L (R * (m + 1)))),
    Disjoint U (walls _) ∧ ∃ x ∈ U, exitWeight _ (stepPlane a β m) U x ≤ 1 / 2

theorem CriterionAt.finite {L R : ℕ} [NeZero L] [NeZero R] {a β : ℝ}
    (h : CriterionAt L R a β) : HasFiniteCriterion a β := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne R)
  exact ⟨l, t, h⟩

end LGT.Ising.Boundary
