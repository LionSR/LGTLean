/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Maximum
import Mathlib.Tactic.Module

/-!
# Five-diagonal matrices acting on alternating sums

`fiveBand d b c a e i j` is the entry in row `i` and column `j` of a five-diagonal matrix, given
the data of column `j`: the diagonal entry `d`, the entries `-b` and `-c` one and two rows above
it, and the entries `-a` and `-e` one and two rows below it. For vectors `v 0, …, v n` in a vector
space put `alt v i = (-1)^i v i`. Then

  `∑ i, fiveBand i j • alt v i = (-1)^j (d v j + b v (j-1) - c v (j-2) + a v (j+1) - e v (j+2))`,

provided the coefficients of sites outside `0, …, n` vanish (`fiveBand_column`). Thus an operator
with coefficients `d, b, -c, a, -e` in the basis `v` has nonpositive entries off the diagonal in
the basis `alt v`, when `a, b, c, e ≥ 0`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- The entry in row `i` and column `j` of a five-diagonal matrix with diagonal entry `d`, entries
`-b`, `-c` at distance one and two above the diagonal and `-a`, `-e` at distance one and two below
it, all in column `j`. -/
def fiveBand {R : Type*} [AddCommGroup R] (d b c a e : R) (i j : ℕ) :=
  (if i = j then d else 0) -
    ((if i + 1 = j then b else 0) + (if i + 2 = j then c else 0)) -
    ((if j + 1 = i then a else 0) + (if j + 2 = i then e else 0))

/-- The vectors `(-1)^i v i`. -/
def alt (K : Type*) [Field K] [Module K V] (v : ℕ → V) (i : ℕ) := (-1 : K) ^ i • v i

/-- A sum with the single nonzero term `i = j - k`. The coefficient vanishes if `j < k`. -/
theorem sum_left (v : ℕ → V) (j : Fin (n + 1)) (k : ℕ) (b : K) (hb : j.val < k → b = 0) :
    ∑ i : Fin (n + 1), (if i.val + k = j.val then b else 0) • v i.val =
      b • v (j.val - k) := by
  by_cases h : j.val < k
  · simp [hb h]
  let p : Fin (n + 1) := ⟨j.val - k, by omega⟩
  rw [sum_eq_single p]
  · rw [ite_eq_left (show p.val + k = j.val by dsimp [p]; omega)]
  · intro i _ hi
    rw [ite_eq_right (show i.val + k ≠ j.val by
      intro he; apply hi; apply Fin.ext; dsimp [p]; omega), zero_smul]
  · simp

/-- A sum with the single nonzero term `i = j + k`. The coefficient vanishes if `n < j + k`. -/
theorem sum_right (v : ℕ → V) (j : Fin (n + 1)) (k : ℕ) (a : K)
    (ha : n < j.val + k → a = 0) :
    ∑ i : Fin (n + 1), (if j.val + k = i.val then a else 0) • v i.val =
      a • v (j.val + k) := by
  by_cases h : n < j.val + k
  · simp [ha h]
  let p : Fin (n + 1) := ⟨j.val + k, by omega⟩
  rw [sum_eq_single p]
  · rw [ite_eq_left (show j.val + k = p.val from rfl)]
  · intro i _ hi
    rw [ite_eq_right (show j.val + k ≠ i.val by
      intro he; apply hi; apply Fin.ext; dsimp [p]; omega), zero_smul]
  · simp

/-- The combination of the alternating vectors with the coefficients of column `j` of the
five-diagonal matrix, when the coefficients of sites outside `0, …, n` vanish. -/
theorem fiveBand_column (v : ℕ → V) (j : Fin (n + 1)) (d b c a e : K)
    (hb : j.val < 1 → b = 0) (hc : j.val < 2 → c = 0)
    (ha : n < j.val + 1 → a = 0) (he : n < j.val + 2 → e = 0) :
    ∑ i : Fin (n + 1), fiveBand d b c a e i.val j.val • alt K v i.val =
      (-1 : K) ^ j.val • (d • v j.val +
        (b • v (j.val - 1) - c • v (j.val - 2)) +
        (a • v (j.val + 1) - e • v (j.val + 2))) := by
  have hd := sum_left (alt K v) j 0 d (by omega)
  simp only [Nat.add_zero, Nat.sub_zero] at hd
  simp only [fiveBand, sub_smul, add_smul, sum_sub_distrib, sum_add_distrib, hd,
    sum_left _ j 1 b hb, sum_left _ j 2 c hc, sum_right _ j 1 a ha, sum_right _ j 2 e he]
  have hl : b • alt K v (j.val - 1) = -((-1 : K) ^ j.val) • b • v (j.val - 1) := by
    by_cases h : j.val < 1
    · simp [hb h]
    have hp : (-1 : K) ^ j.val = (-1 : K) ^ (j.val - 1) * (-1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [alt, hp, mul_neg, mul_one, neg_neg, smul_comm]
  have hl' : c • alt K v (j.val - 2) = (-1 : K) ^ j.val • c • v (j.val - 2) := by
    by_cases h : j.val < 2
    · simp [hc h]
    have hp : (-1 : K) ^ j.val = (-1 : K) ^ (j.val - 2) := by
      calc
        _ = (-1 : K) ^ (j.val - 2) * (-1) ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ = _ := by rw [neg_one_sq, mul_one]
    rw [alt, hp, smul_comm]
  rw [hl, hl']
  simp only [alt, pow_succ]
  module

end ManyBody.InversePositive

end
