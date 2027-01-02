/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.FourTerms

/-!
# Reversal of the rectangular kernel

Interchanging the two sweeps reverses the coefficients with
no change in normalization.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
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
