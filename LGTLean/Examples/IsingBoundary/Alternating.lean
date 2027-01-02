/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Pairing

/-!
# An alternating walk without a prescribed matching

While traversing one alternating cycle from a fixed p the two unmatched
sets a,b differ by x,p. The active matching continues from x, which
may equal p at the start. Closing the cycle restores equality of the two remaining sets.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E : Type*} [DecidableEq V] {src dst : E → V} {D F : Finset E}

local notation "𝕊" => V → ZMod 2

/-- At the start we require x = p, after which p is fixed. -/
def Alternating (p : V) (a b : 𝕊) : Prop :=
  ∃ x, a x ≠ 0 ∧ a + b = pairCharge x p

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
