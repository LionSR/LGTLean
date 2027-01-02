/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.TwoSides
import LGTLean.Net.Krylov.LocalVector

/-!
# Blocks of rows that supply ratios with a given accuracy

Let `D : RatioData n` consist of sequences `X, Y, p, q`, positive except for `X 0 = Y (n+1) = 0`,
with `16 X (i+1) q i ≤ p (i+1) p i` and `16 Y (i+1) p (i+1) ≤ q i q (i+1)`, and consider the system

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`,  `0 ≤ i ≤ n`.

Fix a margin `k`. Divide the rows `0, …, n` into groups of `k + 1` consecutive ones: row `i` belongs
to the group `b = i / (k + 1)`. The block of number `b` is the system restricted to this group and
`k` further rows on each side, as far as they exist. It has at most `3 k + 2` unknowns. The kernel
vector `v` of the block gives, for every row `i` of the group, an approximation `v (i+1) / v i` of
the ratio `z (i+1) / z i` of a positive solution `z`, with an error at most `ε = 7^(-k-1)` of the
logarithm.

Multiplication by `1 - ε` turns these into lower bounds for the ratios, with relative error at most
`2 ε`. `D.rates k` contains them for both directions. If `z (i+1)² ≥ exp (2 / (n+3)) z i z (i+2)`,
then `z` also decreases away from the site `D.seek`, which is next to the maximum, on both sides
after the first step. These are the conditions `Rates.Valid` needed to compute integer
approximations of `z` outwards from `D.seek`.

## Main definitions

* `ManyBody.FourTerm.RatioData.block`: the kernel vector of a block.
* `ManyBody.FourTerm.RatioData.rates`: the lower bounds of the ratios.

## Main results

* `ManyBody.FourTerm.RatioData.Fits.block_edge`: the accuracy of the ratios of a block.
* `ManyBody.FourTerm.RatioData.Fits.rates`: the conditions for the outward computation.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n : ℕ} (D : RatioData n)

/-- The first row of block `b`: the first row of its group minus `k`, or zero. -/
def beginRow (n k b : ℕ) := min n ((k + 1) * b) - k

/-- The difference of the last and the first row of block `b`. -/
def extent (n k b : ℕ) := min n ((k + 1) * b + 2 * k) - beginRow n k b

/-- The last row of block `b` is `min n ((k + 1) b + 2 k)`. -/
theorem begin_add_extent (n k b : ℕ) :
    beginRow n k b + extent n k b = min n ((k + 1) * b + 2 * k) := by
  unfold extent beginRow
  omega

/-- A block has at most `min (n + 2) (3 k + 2)` unknowns. -/
theorem extent_bound (n k b : ℕ) :
    extent n k b + 2 ≤ min (n + 2) (3 * k + 2) := by
  unfold extent beginRow
  omega

theorem block_le (n k b : ℕ) : beginRow n k b + extent n k b ≤ n := by
  rw [begin_add_extent]; exact min_le_left _ _

/-- The kernel vector of the system restricted to block `b`, indexed by the sites of the full
system. -/
def block (k b : ℕ) := D.part _ _ (block_le n k b)

/-- Lower bounds for the ratios of a positive solution `z`: for `dir = true` the number
`(1 - ε) v i / v (i+1)`, an approximation of `z i / z (i+1)`, and for `dir = false` the number
`(1 - ε) v (i+1) / v i`, where `v` is the kernel vector of the block containing row `i` and
`ε = 7^(-k-1)`. -/
def rates (k : ℕ) : Rates where
  get dir i :=
    let v := D.block k (i / (k + 1))
    if dir then (1 - precision k) * v i / v (i + 1) else
      (1 - precision k) * v (i + 1) / v i

variable {D} {z : ℕ → ℝ} (h : D.Fits z)

/-- Row `i` is at distance at least `k` from the ends of its block that are not ends of the full
system. -/
theorem block_inside (k i : ℕ) (hi : i ≤ n) :
    Inside n (beginRow n k (i / (k + 1))) (extent n k (i / (k + 1))) k i := by
  have he := Nat.div_add_mod i (k + 1)
  have hm : i % (k + 1) < k + 1 := Nat.mod_lt i (by omega)
  constructor <;> simp only [extent, beginRow] <;> omega

theorem precision_le_one (k : ℕ) : precision k ≤ 1 :=
  pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num)

include h

/-- The ratio of the coordinates `i + 1` and `i` of the kernel vector of the block containing row
`i` agrees with that of `z` up to a factor between `exp (-7^(-k-1))` and `exp (7^(-k-1))`. -/
theorem Fits.block_edge (k i : ℕ) (hi : i ≤ n) :
    Edge (precision k) z (D.block k (i / (k + 1))) i :=
  h.edge _ (block_inside k i hi)

/-- If `z` is a positive solution with `z (i+1)² ≥ exp (2 / (n+3)) z i z (i+2)`, the numbers
`D.rates k` are lower bounds of the ratios of `z` with the accuracy `7^(-k-1)`, and `z` decreases
in both directions away from `D.seek`, after the first step. -/
theorem Fits.rates (hc : Curvature (n + 1) (1 / ((n + 1 : ℕ) + 2 : ℝ)) z) (k : ℕ) :
    (D.rates k).Valid (n + 1) D.seek (precision k) z := by
  obtain ⟨m, hm⟩ := exists_mode (n + 1) z
  obtain ⟨hj, hl, hr⟩ := h.seek hc hm
  apply Rates.valid_of_near hc hm hj hl hr (precision_pos k).le
  · intro i hi
    exact (h.block_edge k i (by omega)).forward (precision_le_one k)
      (hc.pos _ hi.le) (hc.pos _ hi)
  · intro i hi
    exact (h.block_edge k i (by omega)).backward (precision_le_one k)
      (hc.pos _ hi.le) (hc.pos _ hi)

end RatioData

end ManyBody.FourTerm

end
