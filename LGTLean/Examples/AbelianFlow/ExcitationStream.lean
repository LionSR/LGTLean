/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Elementary
import LGTLean.Net.MonotoneSweep
import LGTLean.Net.Syndrome.Counts

/-!
# Computing the numbers of excitation patterns one after another

For natural numbers `q`, `n` and `0 ≤ k ≤ n` let `ways q n k = (n choose k) N(k)`, where
`N(k) = (q - 1) ^ k + (-1) ^ k (q - 1)` for `q ≥ 1`. These numbers weight the sets of `k` nontrivial
fluxes, or charges, on `n` vertices in the spectrum of the abelian gauge model at zero field.

We define a sequential computation of `ways q n k` for `k = 0, 1, …, n`, or in the opposite order
`k = n, n - 1, …, 0` if the flag `rev` is set. Its state consists of two natural numbers, the
binomial coefficient and the power of `q - 1`. One step multiplies the first by `(n - k) / (k + 1)`
and multiplies or divides the second by `q - 1`. All operations are exact in the natural numbers,
including the case `q = 1`.

## Main definitions

* `LGT.AbelianFields.FourierTree.nextPower`: the update of the power.
* `LGT.AbelianFields.FourierTree.stream`: the sequence of states, in the form
  `ManyBody.MonotoneSweep.Row` used by the sweep algorithm for weighted counts.

## Main results

* `LGT.AbelianFields.FourierTree.stream_coeff`: the sequence produces the numbers `ways q n k`.
-/

open Finset ManyBody ManyBody.MonotoneSweep

namespace LGT.AbelianFields.FourierTree

export ManyBody.Syndrome (pattern ways)

/-- A sum over `0, …, n` does not change if the order of the terms is reversed. -/
theorem sum_revIndex (rev : Bool) (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (n + 1), f (revIndex rev n i)) = ∑ i ∈ range (n + 1), f i := by
  cases rev
  · rfl
  · simpa only [Nat.add_sub_cancel, revIndex, ↓reduceIte] using sum_range_reflect f (n + 1)

/-- The next power: multiplication by `b` in the forward order, and division by `b` in the backward
order until the exponent zero is reached. -/
def nextPower (rev : Bool) (n b k x : ℕ) : ℕ :=
  if rev then (if n ≤ k + 1 then 1 else x / b) else x * b

/-- The update maps the power of `b` at the position `k` to the one at the position `k + 1`, in both
orders and also for `b = 0`. -/
theorem nextPower_eq (rev : Bool) (n b k : ℕ) :
    nextPower rev n b k (b ^ revIndex rev n k) = b ^ revIndex rev n (k + 1) := by
  cases rev
  · exact (pow_succ b k).symm
  · by_cases h : n ≤ k + 1
    · simp [nextPower, revIndex, h, Nat.sub_eq_zero_of_le h]
    · have hk : n - k = n - (k + 1) + 1 := by omega
      have hn : n - (k + 1) ≠ 0 := by omega
      simp only [nextPower, revIndex, h, ↓reduceIte, hk, pow_succ]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [zero_pow hn]
      · rw [Nat.mul_div_cancel _ hb]

/-- The sequential computation of the numbers `ways q n k`, in increasing order of `k`, or in
decreasing order if `rev` holds. The state is the pair of the binomial coefficient and the power of
`q - 1`. -/
def stream (rev : Bool) (q n : ℕ) : Row (ℕ × ℕ) where
  state k := (n.choose k, (q - 1) ^ revIndex rev n k)
  advance k p :=
    (p.1 * (n - k) / (k + 1), nextPower rev n (q - 1) k p.2)
  read k p :=
    p.1 * if revIndex rev n k % 2 = 0 then p.2 + (q - 1) else p.2 - (q - 1)
  next k := by
    simp only [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _), nextPower_eq]

/-- The value read at the position `k ≤ n` is `ways q n k`, or `ways q n (n - k)` in the backward
order. -/
theorem stream_coeff (rev : Bool) (q n : ℕ) {k : ℕ} (hk : k ≤ n) :
    (stream rev q n).coeff k = ways q n (revIndex rev n k) := by
  cases rev
  · rfl
  · simp only [stream, Row.coeff, ways, pattern, revIndex, ↓reduceIte, Nat.choose_symm hk]

/-- A sum over the positions of the sequence, in either order, is the sum over `k ≤ n` with the
weights `ways q n k`. -/
theorem stream_sum (rev : Bool) (q n : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ i ∈ range (n + 1), f (revIndex rev n i) ((stream rev q n).coeff i) =
      ∑ i ∈ range (n + 1), f i (ways q n i) := by
  refine Eq.trans ?_ (sum_revIndex rev n (fun k ↦ f k (ways q n k)))
  exact sum_congr rfl fun i hi ↦ by rw [stream_coeff rev q n (Nat.le_of_lt_succ (mem_range.1 hi))]

end LGT.AbelianFields.FourierTree
