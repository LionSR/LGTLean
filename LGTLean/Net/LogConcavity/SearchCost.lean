/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Locate

/-!
# The bisection with a count of its cost

The bisection `locate` uses a test at one index in each round. Here a test returns, besides its
answer, a natural number, its cost. The function `scan` carries out the bisection and adds up the
costs of the tests performed. The result agrees with that of `locate`, and if each test costs at
most `C` the total cost for `k` rounds is at most `k C` (`scan_spec`).
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- Bisection of the interval from `a` to `b` in at most `k` rounds, with a test that returns an
answer and a cost. The result is the index found and the sum of the costs of the tests performed. -/
def scan (probe : ℕ → Bool × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => ((a + b) / 2, 0)
  | k + 1, a, b =>
    if b ≤ a + 2 then ((a + b) / 2, 0)
    else
      let i := (a + b - 1) / 2
      let p := probe i
      let q := if p.1 then scan probe k i b else scan probe k a (i + 1)
      (q.1, p.2 + q.2)

/-- The index found is that of `locate`, and if each test costs at most `C` the total cost is at
most `k * C`. -/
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
