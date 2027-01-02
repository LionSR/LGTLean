/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundAlgorithm
import LGTLean.Models.SU3Vertex.SupportComparison

/-!
# Correctness of the integer algorithms for the ground state

The naive kets of a sector of a trivalent `SU(3)` vertex form a chain. A term `Q : LoopChain`
consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j` of its chain of
`n + 1` kets has the powers `Q.x i + j` of the three links `L†_{IJ}` of one cyclic orientation,
the powers `Q.y i + n - j` of the three opposite links, and `t` unpaired determinants, `T_A†` for
`s = false` and `T_B†` for `s = true`. The span of the chain is `sector (Q.weight n t s)`. Every
nonzero sector is of this form.

Let `e_i = (-1)^i ket_i` (`Q.signedKet s (n + 1) t i`) be the signed kets, and
`g = Q.ground s (n + 1) t` the zero mode of the seventh Casimir operator
`C_T = (T_A T_B)† T_A T_B` in the sector with `n + 2` kets.

Two functions compute arrays of integers. `Q.compress n t b` returns an array on an interval of
sites, and the number `work` of entries of all tables computed. `Q.fullArray N t` returns `N + 1`
integers. An array stands for the vector with these coefficients in the signed kets, with zero
outside the interval. The results are:

* For `b ≥ 1` the array of `Q.compress n t b` has at most `binarySupport n b` entries, each at
  most `binaryLimit n b`, the work is at most `10 √(n + 1) + 6 (w + 1 + k)` with
  `w = binaryWidth n b`, `k = binaryMargin n b`, and its vector `y` lies in the sector, is not
  zero, and satisfies `|⟨y, g⟩|² / (‖g‖² ‖y‖²) ≥ 1 - 2⁻ᵇ`.
* The vector of `Q.fullArray N t` is the zero mode `Q.ground s N t`.

The inner product is that of the Fock space; no overlaps of kets are computed.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.interpret` — the vector given by an array.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.compress_spec` — the approximate ground state.
* `LGT.SU3Vertex.LoopChart.LoopChain.fullArray_state` — the exact ground state.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

variable (Q : LoopChain) (s : Bool) (n t b : ℕ)

/-- The vector `∑ i, A_i e_i` given by an array `A` of natural numbers, extended by zero, where
`e_i = (-1)^i ket_i`. -/
def interpret (A : DigitArray) :=
  ∑ i : Fin (n + 2), (A.atSite i : ℂ) • Q.signedKet s (n + 1) t i

/-- The vector of the array returned by `Q.compress n t b` is the integer approximation
`Q.integerState` of the zero mode. -/
theorem interpret_compress :
    Q.interpret s n t (Q.compress n t b).array =
      Q.integerState s n t (binaryWidth n b) (binaryMargin n b) (binaryLimit n b) := by
  unfold interpret
  simp only [Q.compress_values, Nat.cast_ite, Nat.cast_zero, ite_smul, zero_smul,
    ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-- **Correctness of the compression.** For `b ≥ 1` the array returned by `Q.compress n t b` has
at most `binarySupport n b` entries, each at most `binaryLimit n b`. The number of table entries
computed is at most `10 √(n + 1) + 6 (w + 1 + k)`, where `w = binaryWidth n b` and
`k = binaryMargin n b`. The vector it represents lies in the sector, is not zero, and has squared
fidelity at least `1 - 2⁻ᵇ` with the zero mode of the seventh Casimir operator. -/
theorem compress_spec (hb : 0 < b) :
    let r := Q.compress n t b
    let x := Q.ground s (n + 1) t
    let y := Q.interpret s n t r.array
    r.array.values.size ≤ binarySupport n b ∧
      (∀ i : Fin (n + 2), r.array.atSite i ≤ binaryLimit n b) ∧
      (r.work : ℝ) ≤ 10 * Real.sqrt (n + 1) +
        6 * (binaryWidth n b + 1 + binaryMargin n b) ∧
      y ∈ sector (Q.weight (n + 1) t s) ∧ y ≠ 0 ∧
      1 - (2 ^ b : ℝ)⁻¹ ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨_, hu, hw, hy⟩ := plan_spec n b Q s t hb
  dsimp only
  rw [interpret_compress]
  refine ⟨IntegerChain.size_le _ _ _ _, ?_, ?_, hy⟩
  · intro i
    rw [compress_values]
    split
    next hi => exact hu _ hi
    · exact Nat.zero_le _
  · rw [compress, (Q.integerChain_models n t).work]
    exact hw

/-- The integers in `Q.fullArray N t` are the coefficients of the zero mode `Q.ground s N t` in
the signed kets. -/
theorem fullArray_state (N : ℕ) :
    (∑ i : Fin (N + 1), ((lookup (Q.fullArray N t) i : ℤ) : ℂ) • Q.signedKet s N t i) =
      Q.ground s N t := by
  rw [ground_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fullArray_spec _ _ _ (by omega)]

end LGT.SU3Vertex.LoopChart.LoopChain

end
