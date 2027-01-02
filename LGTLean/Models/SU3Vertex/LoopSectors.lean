/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopChain

/-!
# Every nonzero sector is described by a chain

The naive ket `ket n s t` is the harmonic polynomial that agrees modulo `traceIdeal` with
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`. It has `n_IJ` directed links `I → J` and `t` unpaired
determinants of species `s`. The sector `sector w` is the span of the kets with `w (false, I)`
bosons `a` and `w (true, I)` bosons `b` on each leg `I`.

A `LoopChain` `Q` consists of two triples of natural numbers, each with a vanishing entry: the
numbers of links on the three edges, in the two orientations, after all complete circuits have been
removed. The label `Q.weight n t s` is the one of the kets with these residual numbers, `n` complete
circuits and `t` unpaired determinants of species `s`. This file proves that every nonzero sector is
`sector (Q.weight n t s)` for some `Q`, `s`, `n`, `t`, and that `n` can be written as `n' + 1` if
the dimension, which is `n + 1`, is at least two.

## Main results

* `LGT.SU3Vertex.LoopChart.exists_loopChain`, `LGT.SU3Vertex.LoopChart.exists_long_chain`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- Exchanging the two orientations twice gives the same chain. -/
theorem LoopChain.orient_twice (Q : LoopChain) (s : Bool) :
    (Q.orient s).orient s = Q := by cases s <;> rfl

/-- The label of every nonzero sector is `Q.weight n t s` for some residual counts `Q`, a species
`s`, and numbers `n` of complete circuits and `t` of unpaired determinants. -/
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

/-- The label of a sector of dimension at least two is `Q.weight (n + 1) t s`, with at least one
complete circuit. -/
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
