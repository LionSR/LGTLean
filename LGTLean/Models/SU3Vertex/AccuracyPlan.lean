/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BinaryFidelity
import Mathlib.Data.Nat.Sqrt

/-!
# The parameters of the approximation for `b` bits of fidelity

## Setting

The zero eigenvector `ψ` of the seventh Casimir operator on a sector of dimension `d = n + 2`,
described by `Q : LoopChain`, a species `s` and the number `t` of determinant creators, is
approximated by `y = Q.integerState s n t w k S`, a combination of at most `2w + 3` naive kets with
integer coefficients at most `S`. Its coefficients are computed from linear equations on intervals
that are extended by `k` equations on each side.

## Main definitions

For the squared fidelity `1 - 2⁻ᵇ`, all in integer arithmetic:

    w = binaryWidth n b   = ⌈√(7 (d + 1)(b + 1)/10)⌉,
    k = binaryMargin n b  = ⌈log_49 ((w + 1)² 2ᵇ)⌉,
    S = binaryLimit n b   = 8 (w + 2)(2w + 3) 2ᵇ,
    binarySupport n b     = min(d, 2w + 3).

The functions `binaryWidth` and `binaryMargin` are the least natural numbers that satisfy the
conditions of `binary_ground` (`binaryWidth_le`, `binaryMargin_le`).

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.plan_spec`: for `b ≥ 1` the state `y` with these parameters is a
nonzero vector of the sector, has at most `binarySupport n b` terms, and satisfies
`|⟨y, ψ⟩|² ≥ (1 - 2⁻ᵇ) ‖y‖² ‖ψ‖²`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

variable (n b : ℕ)

/-- The width `w = ⌈√(7 (n + 3)(b + 1)/10)⌉`. The coefficients at distance at most `w + 1` from a
computed centre are kept, which is itself within distance one of every maximum. -/
def binaryWidth := Nat.sqrt ((7 * (n + 3) * (b + 1) - 1) / 10) + 1

/-- The number `k = ⌈log_49 ((w + 1)² 2ᵇ)⌉` of equations added on each side of an interval. -/
def binaryMargin := Nat.clog 49 ((binaryWidth n b + 1) ^ 2 * 2 ^ b)

/-- The bound `S = 8 (w + 2)(2w + 3) 2ᵇ` for the integer coefficients. -/
def binaryLimit := 8 * (binaryWidth n b + 2) * (2 * binaryWidth n b + 3) * 2 ^ b

/-- The bound `min(n + 2, 2w + 3)` for the number of naive kets in the approximation. -/
def binarySupport := min (n + 2) (2 * binaryWidth n b + 3)

/-- `binaryWidth n b` is the least `s` with `7 (n + 3)(b + 1) ≤ 10 s²`. -/
theorem binaryWidth_le (s : ℕ) :
    binaryWidth n b ≤ s ↔ 7 * (n + 3) * (b + 1) ≤ 10 * s ^ 2 := by
  rw [binaryWidth, ← Nat.lt_iff_add_one_le, Nat.sqrt_lt', Nat.div_lt_iff_lt_mul (by decide)]
  have hp : 0 < 7 * (n + 3) * (b + 1) := by positivity
  omega

/-- `binaryMargin n b` is the least `k` with `(w + 1)² 2ᵇ ≤ 7^{2k}`, where
`w = binaryWidth n b`. -/
theorem binaryMargin_le (k : ℕ) :
    binaryMargin n b ≤ k ↔ (binaryWidth n b + 1) ^ 2 * 2 ^ b ≤ 7 ^ (2 * k) := by
  rw [binaryMargin, Nat.clog_le_iff_le_pow (by decide : 1 < 49), pow_mul]
  rfl

/-- **Approximation with `b ≥ 1` bits of fidelity.** With the parameters `w = binaryWidth n b`,
`k = binaryMargin n b` and `S = binaryLimit n b`, the state `y = Q.integerState s n t w k S` has at
most `binarySupport n b` terms with coefficients at most `S`, the systems solved have together at
most `10 √(n + 1) + 6(w + 1 + k)` unknowns, and `y` is a nonzero vector of the sector with
`|⟨y, x⟩|² ≥ (1 - 2⁻ᵇ) ‖x‖² ‖y‖²` for the zero eigenvector `x`. -/
theorem plan_spec (Q : LoopChain) (s : Bool) (t : ℕ) (hb : 0 < b) :
    let D := Q.ratioData n t
    let w := binaryWidth n b
    let k := binaryMargin n b
    let S := binaryLimit n b
    let x := Q.ground s (n + 1) t
    let y := Q.integerState s n t w k S
    (D.selected w).card ≤ binarySupport n b ∧
      (∀ i ∈ D.selected w, D.integers k S i ≤ S) ∧
      (D.totalWork w k : ℝ) ≤ 10 * Real.sqrt (n + 1) + 6 * (w + 1 + k) ∧
      y ∈ sector (Q.weight (n + 1) t s) ∧ y ≠ 0 ∧
      1 - (2 ^ b : ℝ)⁻¹ ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) :=
  Q.binary_ground s n t hb ((binaryWidth_le _ _ _).mp le_rfl)
    ((binaryMargin_le _ _ _).mp le_rfl) le_rfl

end LGT.SU3Vertex.LoopChart.LoopChain

end
