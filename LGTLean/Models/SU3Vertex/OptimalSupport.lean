/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundCondition
import LGTLean.Models.SU3Vertex.BinaryFidelity

/-!
# A lower bound for the number of naive kets that approximate the ground state

The ground state of the seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` in a sector of a
trivalent `SU(3)` vertex is its zero mode.

This file treats equal legs: the residual counts are zero (`equalLegs : LoopChain`), so ket `i` of
the chain with `N + 1` kets has the power `i` of each of the three links of one cyclic
orientation, the power `N - i` of the other three, and `t` unpaired determinants. Each leg carries
the irreducible representation `(N + t, N)`. The signed ket is `e_i = (-1)^i ket_i`
(`ketAt N t i`).

For `N = n + 1` the zero mode of the seventh Casimir operator is `g = ∑ i, z_i e_i`
(`equalLegs.ground false (n + 1) t`) with positive integers `z_i = equalLegs.amplitude n t i`.

Let `16 (n + 1)³ ≤ t²`, and let `y ≠ 0` be a complex combination of the kets in a set `S` of `r`
sites, not necessarily an interval.

* If `4 r ≤ n + 1`, then `1 - |⟨y, g⟩|² / (‖g‖² ‖y‖²) ≥ exp(-12 r² / (n + 1)) / 4`.
* If the squared fidelity is at least `1 - ε`, then
  `r ≥ min ((n + 1)/4) √((n + 1) log(1/(4 ε)) / 12)`.

So at sector dimension `d = n + 2` and for `ε ≤ 1/8` at least a constant times
`min(d, √(d log(1/ε)))` kets are needed. For `ε ≥ 1/4` the second bound is empty. The algorithm of
`LoopChain.binary_ground` reaches this order of the number of kets, uniformly in the labels. The
statement concerns expansions in the naive kets only.

The proof combines `EqualLegs.infidelity_lower` with a lower bound for the weight of the zero mode
outside `S`, which comes from a comparison of `z_i` with the cubes of binomial coefficients
(`equalLegs_omission`).

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.sparse_lower`,
  `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.support_lower` — the two bounds.
* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.witness` — the excess `t = 4 (n + 1)²` satisfies
  the hypothesis.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

open ManyBody ManyBody.InversePositive ManyBody.ThreeTerm

variable (n t : ℕ) (S : Finset (Fin (n + 2))) {y : Fock}

/-- Let `16 (n + 1)³ ≤ t²` and let `y ≠ 0` be a complex combination of the kets in `S`, with
`4 |S| ≤ n + 1`. Then the infidelity with the zero mode `g` is at least
`exp(-12 |S|² / (n + 1)) / 4`. -/
theorem sparse_lower (ht : 16 * (n + 1) ^ 3 ≤ t ^ 2) (hy : y ∈ subspace n t S)
    (hn : y ≠ 0) (hs : 4 * S.card ≤ n + 1) :
    let x := equalLegs.ground false (n + 1) t
    Real.exp (-(12 * (S.card : ℝ) ^ 2 / (n + 1))) / 4 ≤
      1 - ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have h := infidelity_lower n t S ht hy hn (equalLegs_omission n t S hs)
  rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- **Lower bound for the support.** Let `16 (n + 1)³ ≤ t²`, `ε > 0`, and let `y ≠ 0` be a complex
combination of the kets in `S` whose squared fidelity with the zero mode `g` is at least `1 - ε`.
Then `|S| ≥ min ((n + 1)/4) √((n + 1) log(1/(4 ε)) / 12)`. -/
theorem support_lower (ht : 16 * (n + 1) ^ 3 ≤ t ^ 2) (hy : y ∈ subspace n t S)
    (hn : y ≠ 0) {ε : ℝ} (he : 0 < ε)
    (hf : let x := equalLegs.ground false (n + 1) t
          1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)) :
    min ((n + 1 : ℝ) / 4) (Real.sqrt ((n + 1 : ℝ) * (-Real.log (4 * ε)) / 12)) ≤ S.card := by
  by_cases hs : 4 * S.card ≤ n + 1
  · apply min_le_of_right_le
    rw [Real.sqrt_le_left (by positivity)]
    have hh := sparse_lower n t S ht hy hn hs
    dsimp only at hf hh
    have he' : Real.exp (-(12 * (S.card : ℝ) ^ 2 / (n + 1))) ≤ 4 * ε := by
      linarith only [hh, hf]
    rw [← Real.le_log_iff_exp_le (by positivity), neg_le, le_div_iff₀ (by positivity)] at he'
    linarith only [he']
  · apply min_le_of_left_le
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by omega : n + 1 ≤ S.card * 4)

/-- The excess `t = 4 (n + 1)²` satisfies the hypothesis `16 (n + 1)³ ≤ t²` of the lower bounds. -/
theorem witness (n : ℕ) : 16 * (n + 1) ^ 3 ≤ (4 * (n + 1) ^ 2) ^ 2 := by
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by decide))

end LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

end
