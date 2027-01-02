/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Nat.Choose.Basic

/-!
# Integer weights of defect patterns with one global constraint

Let `G` be a finite group of order `q`. The number of `k`-tuples of elements different from `1`
whose product is `1` is `((q - 1) ^ k + (-1) ^ k (q - 1)) / q`. The natural number `pattern q k`
is `q` times this number, written without division and without signs:

    pattern q k = (q - 1) ^ k + (q - 1)  for k even,   (q - 1) ^ k - (q - 1)  for k odd.

It is the weight of a fixed set of `k` defects when the charges of the defects are constrained to
multiply to one. The number `ways q n k = n.choose k * pattern q k` is the total weight of all
sets of `k` defects among `n` sites. This file contains only the definitions, with no analytic
imports, so that the numbers can be computed.

## Main definitions

* `ManyBody.Syndrome.pattern`: the weight of one set of `k` defects.
* `ManyBody.Syndrome.ways`: the weight of all sets of `k` defects among `n` sites.
-/

namespace ManyBody.Syndrome

/-- The number `(q - 1) ^ k + (-1) ^ k (q - 1)`, for `q ≥ 1`. It is `q` times the number of
`k`-tuples of nontrivial elements with product one in a group of order `q`. For odd `k` the
subtraction of natural numbers is exact, also at `q = 1`. -/
def pattern (q k : ℕ) : ℕ :=
  if k % 2 = 0 then (q - 1) ^ k + (q - 1) else (q - 1) ^ k - (q - 1)

/-- The total weight `n.choose k * pattern q k` of the sets of `k` defects among `n` sites. -/
def ways (q n k : ℕ) := n.choose k * pattern q k

end ManyBody.Syndrome
