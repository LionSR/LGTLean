/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticPairModes

/-!
# Reversing one of two directed edges

The directed edges of the complete graph on a linearly ordered set `I` are the elements of
`ManyBody.ArrowPair I`, an unordered pair of distinct vertices with a direction. For two directed
edges `p` and `q` let `ManyBody.ArrowPair.same p q` be the number of coincidences of their initial
points and of their end points, and `ManyBody.ArrowPair.opposite p q` the number of coincidences of
the initial point of one with the end point of the other. Reversing `q` exchanges the two numbers.

Let `A` be a matrix on the directed edges whose entries are `A p q = f (same p q) (opposite p q)`,
with `f = ManyBody.ArrowPair.sample A` real. If `A p (reverse q) = e A p q` for a real number `e`,
whenever `p` and `q` are not the same edge up to direction, then `f b a = e f a b` for `a + b ≤ 1`.
This relates the coefficients of `A` in the basis of `LGTLean/Net/PairCommutant.lean`.

## Main results

* `ManyBody.ArrowPair.same_reverse`, `ManyBody.ArrowPair.opposite_reverse`: the exchange of the two
  numbers.
* `ManyBody.ArrowPair.sample_reverse`: the relation for the entries.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*} [LinearOrder I] {A : Matrix (ArrowPair I) (ArrowPair I) ℂ}

namespace ArrowPair

/-- Reversing `q` turns the coincidences of ends of the same kind into those of ends of opposite
kind. -/
theorem same_reverse (p q : ArrowPair I) : same p (reverse q) = opposite p q := by
  simp [same, opposite]

/-- Reversing `q` turns the coincidences of ends of opposite kind into those of ends of the same
kind. -/
theorem opposite_reverse (p q : ArrowPair I) : opposite p (reverse q) = same p q := by
  simp [same, opposite]

/-- Two directed edges with at most one common vertex are on different unordered pairs. -/
theorem distinct_of_counts {p q : ArrowPair I} (h : same p q + opposite p q ≤ 1) : p.1 ≠ q.1 := by
  obtain ⟨p, s⟩ := p
  obtain ⟨q, t⟩ := q
  change p ≠ q
  rintro rfl
  cases s <;> cases t <;> simp [same, opposite, src, dst, p.property.ne, p.property.ne'] at h

/-- Let the entries of `A` be real and depend only on the numbers `same p q` and `opposite p q`. If
reversing the second of two edges on different pairs multiplies the entry by `e`, then the value of
`A` at the numbers `(b, a)` is `e` times the value at `(a, b)`, for `a + b ≤ 1`. -/
theorem sample_reverse {e : ℝ} (ha : ∀ p q, A p q = (sample A (same p q) (opposite p q) : ℂ))
    (h : ∀ p q : ArrowPair I, p.1 ≠ q.1 → A p (reverse q) = (e : ℂ) * A p q)
    {a b : ℕ} (hab : a + b ≤ 1) : sample A b a = e * sample A a b := by
  classical
  by_cases hx : ∃ x : ArrowPair I × ArrowPair I, same x.1 x.2 = a ∧ opposite x.1 x.2 = b
  · obtain ⟨⟨p, q⟩, rfl, rfl⟩ := hx
    have he := h p q (distinct_of_counts hab)
    rw [ha, ha, same_reverse, opposite_reverse] at he
    exact_mod_cast he
  · have hy : ¬ ∃ x : ArrowPair I × ArrowPair I, same x.1 x.2 = b ∧ opposite x.1 x.2 = a := by
      rintro ⟨⟨p, q⟩, h1, h2⟩
      exact hx ⟨(p, reverse q), (same_reverse p q).trans h2, (opposite_reverse p q).trans h1⟩
    simp [sample, hx, hy]

end ArrowPair

end ManyBody

end
