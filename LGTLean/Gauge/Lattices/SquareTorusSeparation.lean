/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Gauge.PathSteps
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Different plaquettes of the square torus are separated by a link

A plaquette of the torus `L × L`, `L ≥ 2`, follows its lower link exactly once, and for `L ≥ 3` one
of two different plaquettes has a lower link that the other does not follow. This is the condition
under which the characters of the plaquettes are orthonormal for the Haar measure
(`LGT.CompactGroup.integral_trace_holonomy_mul_sum`).
-/

namespace LGT

variable {L : ℕ}

theorem linkList_squarePlaquette (v : ZMod L × ZMod L) :
    (squarePlaquette v).linkList =
      [(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)] := by
  simp [squarePlaquette]

/-- A plaquette follows its lower link exactly once. -/
theorem count_linkList_squarePlaquette (hL : 2 ≤ L) (v : ZMod L × ZMod L) :
    (squarePlaquette v).linkList.count (v, false) = 1 := by
  have : Fact (1 < L) := ⟨hL⟩
  have h : (v.1, v.2 + 1) ≠ v := fun h ↦ by simpa using congrArg Prod.snd h
  rw [linkList_squarePlaquette]
  simp [h]

/-- **Of two different plaquettes, one follows its lower link and the other does not follow it.** -/
theorem exists_separating_link_squarePlaquette (hL : 3 ≤ L) {v w : ZMod L × ZMod L} (h : v ≠ w) :
    ∃ e, ((squarePlaquette v).linkList.count e = 1 ∧ e ∉ (squarePlaquette w).linkList) ∨
      ((squarePlaquette w).linkList.count e = 1 ∧ e ∉ (squarePlaquette v).linkList) := by
  by_cases hv : v = (w.1, w.2 + 1)
  · refine ⟨(w, false), .inr ⟨count_linkList_squarePlaquette (by lia) w, fun hw ↦ ?_⟩⟩
    simp only [linkList_squarePlaquette, List.mem_cons, Prod.mk.injEq, Bool.false_eq_true,
      and_false, and_true, List.not_mem_nil, or_false, false_or] at hw
    rcases hw with hw | hw
    · exact h hw.symm
    · have h2 := congrArg Prod.snd hw
      rw [hv] at h2
      have h3 : ((2 : ℕ) : ZMod L) = 0 := by
        push_cast
        simp only at h2
        linear_combination -h2
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact absurd (Nat.le_of_dvd two_pos h3) (by lia)
  · refine ⟨(v, false), .inl ⟨count_linkList_squarePlaquette (by lia) v, fun hw ↦ ?_⟩⟩
    simp only [linkList_squarePlaquette, List.mem_cons, Prod.mk.injEq, Bool.false_eq_true,
      and_false, and_true, List.not_mem_nil, or_false, false_or] at hw
    exact hw.elim h hv

end LGT
