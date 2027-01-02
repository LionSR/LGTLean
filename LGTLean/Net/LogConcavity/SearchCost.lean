/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Locate

/-!
# An instrumented search for the mode

A probe yields a decision and a cost in arbitrary units.
The accumulated cost is bounded by the number of rounds
times the worst cost per comparison.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- The selected index and the total cost of all visited probes. -/
def scan (probe : ℕ → Bool × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => ((a + b) / 2, 0)
  | k + 1, a, b =>
    if b ≤ a + 2 then ((a + b) / 2, 0)
    else
      let i := (a + b - 1) / 2
      let p := probe i
      let q := if p.1 then scan probe k i b else scan probe k a (i + 1)
      (q.1, p.2 + q.2)

theorem scan_spec (probe : ℕ → Bool × ℕ) {C : ℕ} (hc : ∀ i, (probe i).2 ≤ C) (k a b : ℕ) :
    (scan probe k a b).1 = locate (fun i ↦ (probe i).1) k a b ∧
    (scan probe k a b).2 ≤ k * C := by
  induction k generalizing a b with
  | zero => simp [scan, locate]
  | succ k ih =>
    simp only [scan, locate]
    split
    · exact ⟨rfl, Nat.zero_le _⟩
    let i := (a + b - 1) / 2
    have he {j l : ℕ} : (scan probe k j l).1 = locate (fun t ↦ (probe t).1) k j l ∧
        (probe i).2 + (scan probe k j l).2 ≤ (k + 1) * C := by
      rw [Nat.succ_mul, add_comm (k * C)]
      exact ⟨(ih j l).1, add_le_add (hc i) (ih j l).2⟩
    split <;> exact he

end ManyBody.LogConcavity

end
