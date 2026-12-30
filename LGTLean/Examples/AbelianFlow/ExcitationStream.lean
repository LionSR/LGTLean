/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MonotoneSweep
import LGTLean.Net.Syndrome.Counts

/-!
# Streaming the excitation counts in either direction

Track just one binomial coefficient and one power of the alphabet size
minus one. The update uses the adjacent binomial ratio and remains valid
for the trivial group. This code needs no matrix or group instances.
-/

open Finset ManyBody ManyBody.MonotoneSweep

namespace LGT.AbelianFields.FourierTree

export ManyBody.Syndrome (pattern ways)

/-- Visit the weights in forward or reverse order. -/
def index (rev : Bool) (n k : ℕ) := if rev then n - k else k

theorem sum_index (rev : Bool) (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (n + 1), f (index rev n i)) = ∑ i ∈ range (n + 1), f i := by
  cases rev
  · rfl
  · simpa only [Nat.add_sub_cancel, index, ↓reduceIte] using sum_range_reflect f (n + 1)

/-- Forward in the index multiplies the power by the base. Backward divides
by it until reaching exponent zero. -/
def nextPower (rev : Bool) (n b k x : ℕ) : ℕ :=
  if rev then (if n ≤ k + 1 then 1 else x / b) else x * b

theorem nextPower_eq (rev : Bool) (n b k : ℕ) :
    nextPower rev n b k (b ^ index rev n k) = b ^ index rev n (k + 1) := by
  cases rev
  · exact (pow_succ b k).symm
  · by_cases h : n ≤ k + 1
    · simp [nextPower, index, h, Nat.sub_eq_zero_of_le h]
    · have hk : n - k = n - (k + 1) + 1 := by omega
      have hn : n - (k + 1) ≠ 0 := by omega
      simp only [nextPower, index, h, ↓reduceIte, hk, pow_succ]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [zero_pow hn]
      · rw [Nat.mul_div_cancel _ hb]

/-- Stream the weights for one excitation species. Each stream fits in
two integer registers. `state` is only evaluated at zero in the algorithm. -/
def stream (rev : Bool) (q n : ℕ) : Row (ℕ × ℕ) where
  state k := (n.choose k, (q - 1) ^ index rev n k)
  advance k p :=
    (p.1 * (n - k) / (k + 1), nextPower rev n (q - 1) k p.2)
  read k p :=
    p.1 * if index rev n k % 2 = 0 then p.2 + (q - 1) else p.2 - (q - 1)
  next k := by
    simp only [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _), nextPower_eq]

theorem stream_coeff (rev : Bool) (q n : ℕ) {k : ℕ} (hk : k ≤ n) :
    (stream rev q n).coeff k = ways q n (index rev n k) := by
  cases rev
  · rfl
  · simp only [stream, Row.coeff, ways, pattern, index, ↓reduceIte, Nat.choose_symm hk]

theorem stream_sum (rev : Bool) (q n : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ i ∈ range (n + 1), f (index rev n i) ((stream rev q n).coeff i) =
      ∑ i ∈ range (n + 1), f i (ways q n i) := by
  refine Eq.trans ?_ (sum_index rev n (fun k ↦ f k (ways q n k)))
  exact sum_congr rfl fun i hi ↦ by rw [stream_coeff rev q n (Nat.le_of_lt_succ (mem_range.1 hi))]

end LGT.AbelianFields.FourierTree
