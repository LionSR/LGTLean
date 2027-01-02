/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.FourTerms

/-!
# Reversal of a four-term system

The kernel vector `coefficient w N`, `0 ≤ i ≤ N`, of a system of `N` four-term equations is
computed from a pass over the rows from the left and one from the right. If the positions are
numbered from the other end, row `j` becomes row `N - 1 - j` with its four coefficients in opposite
order (`Row.flip`). The two passes are exchanged, and the kernel vector is reversed, with the same
normalization: `coefficient u N (N - i) = coefficient w N i` for the reversed system `u`.

## Main results

* `ManyBody.FourTerm.coefficient_flip`.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

variable {R : Type*} [CommRing R] {u w : ℕ → Row R} {N : ℕ}

private theorem equal_left (h : ∀ j, j < N → u j = w j) {i : ℕ} (hi : i ≤ N) :
    left u i = left w i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [left, left, h i hi, ih (by omega)]

/-- If `u` is the system `w` read from the other end, the kernel vector of `u` at `N - i` equals
that of `w` at `i`. -/
theorem coefficient_flip (h : ∀ j, j < N → u j = (w (N - 1 - j)).flip)
    {i : ℕ} (hi : i ≤ N) : coefficient u N (N - i) = coefficient w N i := by
  have hh : ∀ j, j < N → reverse u N j = w j := by
    intro j hj
    rw [reverse, h _ (by omega), show N - 1 - (N - 1 - j) = j by omega]
    rfl
  rw [coefficient, coefficient, right, right, Nat.sub_sub_self hi,
    equal_left hh hi, equal_left (w := reverse w N) h (Nat.sub_le N i)]
  unfold cut
  ring

end ManyBody.FourTerm

end
