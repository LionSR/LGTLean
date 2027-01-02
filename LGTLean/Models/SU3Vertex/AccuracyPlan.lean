/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BinaryFidelity
import Mathlib.Data.Nat.Sqrt

/-!
# Computable choices for a requested number of bits

Round the square root of the rational number
7(d+1)(b+1)/10 upwards using a single integer square root.
Then one integer logarithm fixes the margin.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

variable (n b : ℕ)

/-- Truncation radius before allowing the one-site search error. -/
def binaryWidth := Nat.sqrt ((7 * (n + 3) * (b + 1) - 1) / 10) + 1

/-- Precision chosen by comparing integer powers, with no logarithms of reals. -/
def binaryMargin := Nat.clog 49 ((binaryWidth n b + 1) ^ 2 * 2 ^ b)

/-- Largest allowed output amplitude. -/
def binaryLimit := 8 * (binaryWidth n b + 2) * (2 * binaryWidth n b + 3) * 2 ^ b

/-- Uniform storage bound for the ket window. -/
def binarySupport := min (n + 2) (2 * binaryWidth n b + 3)

theorem binaryWidth_le (s : ℕ) :
    binaryWidth n b ≤ s ↔ 7 * (n + 3) * (b + 1) ≤ 10 * s ^ 2 := by
  rw [binaryWidth, ← Nat.lt_iff_add_one_le, Nat.sqrt_lt', Nat.div_lt_iff_lt_mul (by decide)]
  have hp : 0 < 7 * (n + 3) * (b + 1) := by positivity
  omega

theorem binaryMargin_le (k : ℕ) :
    binaryMargin n b ≤ k ↔ (binaryWidth n b + 1) ^ 2 * 2 ^ b ≤ 7 ^ (2 * k) := by
  rw [binaryMargin, Nat.clog_le_iff_le_pow (by decide : 1 < 49), pow_mul]
  rfl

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
