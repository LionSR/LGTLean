/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.LocalBlocks
import LGTLean.Net.LogConcavity.RoundedWeight

/-!
# Integer approximations of a positive solution with bounded entries

Let `D : RatioData n` consist of sequences `X, Y, p, q`, positive except for `X 0 = Y (n+1) = 0`,
with `16 X (i+1) q i ≤ p (i+1) p i` and `16 Y (i+1) p (i+1) ≤ q i q (i+1)`, and consider the system

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`,  `0 ≤ i ≤ n`.

Let `z 0, …, z (n+1)` be a positive solution (`D.Fits z`) with
`z (i+1)² ≥ exp (2 / (n+3)) z i z (i+2)`. Starting from a site `D.seek` next to the maximum of `z`,
multiply successively by lower bounds of the ratios of `z` (`D.rates k`, computed from local systems
with margin `k`) and round down after every step. The result is a vector of natural numbers
`D.integers k S`. On the sites within distance `w + 1` of `D.seek` (`D.selected w`) its entries are
at most `S`, for `S > 0`, and for a suitable scale `u`

  `∑ i, |u * integers i / z i - 1|² z i ≤ (ε / 2) * ∑ i, z i`,

where the sum on the left runs over these sites, provided `ε > 0`, `S ≥ 8 (K + 1) (2 K + 1) / ε` and
`7^(2k) ε ≥ K²`, with `K = w + 1`. These bounds do not involve `n` or the size of the coefficients.

## Main definitions

* `ManyBody.FourTerm.RatioData.integers`: the vector of natural numbers.
* `ManyBody.FourTerm.RatioData.ceiling`: a sufficient value of `S`.

## Main results

* `ManyBody.FourTerm.RatioData.Fits.integers_bound`: the entries are at most `S`.
* `ManyBody.FourTerm.RatioData.Fits.integers_weighted`: the weighted error bound.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n K S k : ℕ} {ε : ℝ} (D : RatioData n)

/-- The natural numbers obtained from the ratios `D.rates k` by rounding down at each step away
from `D.seek`, with largest admitted value `S`. -/
def integers (k S : ℕ) := (D.rates k).digits (n + 1) D.seek S

/-- The bound `⌈8 (K + 1) (2 K + 1) / ε⌉` on the output sufficient for relative mean-square error
`ε / 2` over `K` steps in each direction. -/
def ceiling (K : ℕ) (ε : ℝ) := ⌈8 * (K + 1 : ℝ) * (2 * K + 1) / ε⌉₊

theorem ceiling_le (he : 0 < ε) :
    ceiling K ε ≤ S ↔ 8 * (K + 1 : ℝ) * (2 * K + 1) ≤ S * ε := by
  rw [ceiling, Nat.ceil_le, div_le_iff₀ he]

theorem ceiling_pos (K : ℕ) (he : 0 < ε) : 0 < ceiling K ε :=
  Nat.ceil_pos.mpr (by positivity)

/-- The margin `k` is at least `padding K √ε` if and only if `K² ≤ 7^(2k) ε`. -/
theorem padding_le (hd : 0 < ε) :
    padding K (Real.sqrt ε) ≤ k ↔ (K : ℝ) ^ 2 ≤ (7 : ℝ) ^ (2 * k) * ε := by
  rw [padding, Nat.clog_le_iff_le_pow (by decide : 1 < 7), Nat.ceil_le,
    div_le_iff₀ (Real.sqrt_pos.mpr hd)]
  push_cast
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt hd.le,
    ← pow_mul, mul_comm k]

/-- If `k` and `S` are as large as required, the bound of the mean-square error is at most
`ε / 2`. -/
theorem integer_budget (he : 0 < ε) (hk : padding K (Real.sqrt ε) ≤ k)
    (hS : ceiling K ε ≤ S) : Rates.budget K S (precision k) ≤ ε / 2 := by
  have hp : 0 < S := (ceiling_pos K he).trans_le hS
  have hl := (padding_le he).mp hk
  have hu := (ceiling_le he).mp hS
  have ht : (2 * K * precision k) ^ 2 ≤ ε / 4 := by
    rw [precision, one_div, inv_pow, ← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity)]
    rw [← pow_mul, mul_comm (k + 1), Nat.mul_add, Nat.mul_one, pow_add]
    linarith only [hl, mul_nonneg he.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 7) (2 * k))]
  have hh : 2 * (K + 1 : ℝ) * (2 * K + 1) / S ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu]
  rw [Rates.budget]
  linarith only [ht, hh]

variable {D} {z : ℕ → ℝ} (h : D.Fits z)
  (hc : Curvature (n + 1) (1 / ((n + 1 : ℕ) + 2 : ℝ)) z)

include h hc

/-- On the selected sites the integers are at most `S`, for every `S > 0`. -/
theorem Fits.integers_bound (hS : 0 < S) {w : ℕ} {i : Fin (n + 2)} (hi : i ∈ D.selected w)
    (k : ℕ) : D.integers k S i ≤ S :=
  ((h.rates hc k).digits_spec hS hi).1

/-- If `7^(2k) ε ≥ (w + 1)²` and `S` is at least `ceiling (w + 1) ε`, a multiple of the integer
vector approximates `z` on the selected sites with squared relative error, weighted by `z`, at most
`ε / 2` times the sum of `z`. -/
theorem Fits.integers_weighted (w : ℕ) (he : 0 < ε)
    (hk : padding (w + 1) (Real.sqrt ε) ≤ k) (hS : ceiling (w + 1) ε ≤ S) :
    ∃ u : ℝ, ∑ i ∈ D.selected w, |u * D.integers k S i / z i - 1| ^ 2 * z i ≤
      ε / 2 * ∑ i : Fin (n + 2), z i.val := by
  refine ⟨_, ((h.rates hc k).weighted ((ceiling_pos _ he).trans_le hS)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (integer_budget he hk hS)
    (sum_nonneg fun i _ ↦ (h.pos _ (by omega)).le)

end RatioData

end ManyBody.FourTerm

end
