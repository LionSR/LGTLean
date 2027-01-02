/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Counts
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity

/-!
# The weight of a neutral defect pattern as a signed sum

The natural number `pattern q k` is defined by cases: `(q - 1) ^ k + (q - 1)` for even `k` and
`(q - 1) ^ k - (q - 1)` for odd `k`. It is `q` times the number of `k`-tuples of nontrivial
elements with product one in a group of order `q`. For `q ≥ 1` its image in any commutative ring
is

    (q - 1) ^ k + (q - 1) (-1) ^ k.

## Main results

* `ManyBody.Syndrome.pattern_formula`: this identity.
-/

namespace ManyBody.Syndrome

/-- For `q ≥ 1`, the image of `pattern q k` in a commutative ring is
`(q - 1) ^ k + (q - 1) (-1) ^ k`. -/
theorem pattern_formula {K : Type*} [CommRing K] {q : ℕ} (hq : 0 < q) (k : ℕ) :
    (pattern q k : K) = ((q : K) - 1) ^ k + (q - 1) * (-1) ^ k := by
  unfold pattern
  split
  · rename_i hk
    rw [(Nat.even_iff.2 hk).neg_one_pow, mul_one]
    push_cast [Nat.cast_sub hq]
    rfl
  · rename_i hk
    have ho := Nat.not_even_iff_odd.1 (mt Nat.even_iff.1 hk)
    have hn : k ≠ 0 := by omega
    rw [Nat.cast_sub (Nat.le_self_pow hn _), Nat.cast_pow, Nat.cast_sub hq,
      Nat.cast_one, ho.neg_one_pow, mul_neg_one, sub_eq_add_neg]

end ManyBody.Syndrome
