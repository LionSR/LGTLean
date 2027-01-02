/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopChain

/-!
# Chain parameters for arbitrary nonzero sectors

Every sector of dimension at least two has a chain parameter with
a positive number of complete circuits, for one of the two choices
of species.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

theorem LoopChain.orient_twice (Q : LoopChain) (s : Bool) :
    (Q.orient s).orient s = Q := by cases s <;> rfl

theorem exists_loopChain {w : Bool × Fin 3 → ℕ} (hw : sector w ≠ ⊥) :
    ∃ (Q : LoopChain) (s : Bool) (n t : ℕ), Q.weight n t s = w := by
  obtain ⟨s, t, a, b, c, d, e, f, h0, rfl⟩ := exists_chain hw
  let n := min d (min e f)
  have hx : ∃ i, ![b, c, a] i = 0 := by
    rcases (show a = 0 ∨ b = 0 ∨ c = 0 by simpa [or_assoc] using h0) with h | h | h
    · exact ⟨2, h⟩
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hy : ∃ i, ![e - n, f - n, d - n] i = 0 := by
    have he : e - n = 0 ∨ f - n = 0 ∨ d - n = 0 := by dsimp [n]; omega
    rcases he with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let Q : LoopChain := ⟨_, _, hx, hy⟩
  refine ⟨Q.orient s, s, n, t, ?_⟩
  rw [LoopChain.weight, LoopChain.orient_twice]
  have hd : n ≤ d := min_le_left _ _
  have he : n ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hf : n ≤ f := (min_le_right _ _).trans (min_le_right _ _)
  simp [Q, triangle, rise, Nat.sub_add_cancel hd, Nat.sub_add_cancel he, Nat.sub_add_cancel hf]

theorem exists_long_chain {w : Bool × Fin 3 → ℕ}
    (hw : 2 ≤ Module.finrank ℂ (sector w)) :
    ∃ (Q : LoopChain) (s : Bool) (n t : ℕ), Q.weight (n + 1) t s = w := by
  have hn : sector w ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hw
    omega
  obtain ⟨Q, s, n, t, rfl⟩ := exists_loopChain hn
  rw [Q.dimension] at hw
  cases n
  · omega
  · exact ⟨Q, s, _, t, rfl⟩

end LGT.SU3Vertex.LoopChart

end
