/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingGrid

/-!
# Coordinates on pairs of ordered triples

## Setting

Along a chain of naive kets of the trivalent `SU(3)` vertex the link quanta form two triples
`X, Y ∈ ℕ³`, and one is added to all entries of `X` and subtracted from all entries of `Y` from one
ket to the next. After sorting, write

    X = (i, i + A, i + A + B),   Y = (j, j + C, j + C + D),   A, B, C, D ≥ 0.

By reversing the chain one may assume `2A + B ≤ 2C + D`. Then `A > C` and `B > D` cannot both hold.

## Main definitions

* `LGT.SU3Vertex.LoopChart.Shooting.Chamber`: the three cases `A ≤ C` and `B ≤ D` (`both`), `A ≤ C`
  and `B ≥ D` (`last`), and `A ≥ C` (`first`).
* `gapA`, `gapB`, `gapC`, `gapD` (in `LGT.SU3Vertex.LoopChart.Shooting`): in each case the gaps
  `A, B, C, D` as linear functions, with nonnegative integer coefficients, of parameters
  `z_0, …, z_3`.
* `left`, `right` (in the same namespace): the triples `X` and `Y` with `i = z_4 + 1` and
  `j = z_5 + 2`. The last parameter `z_6` is the number `t` of determinant creators.

## Main result

`LGT.SU3Vertex.LoopChart.Shooting.chamber`: all real `A, B, C, D, i, j, t ≥ 0` with
`2A + B ≤ 2C + D` are represented by nonnegative parameters in one of the three cases.

So a polynomial inequality for all such pairs of triples follows if in each of the three cases the
polynomial in `z_0, …, z_6` has nonnegative coefficients.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

/-- The three cases for the gaps `A, B` of the first triple and `C, D` of the second, under the
assumption `2A + B ≤ 2C + D`. -/
inductive Chamber
  /-- `A ≤ C` and `B ≤ D`. -/
  | both
  /-- `A ≤ C` and `B ≥ D`. -/
  | last
  /-- `A ≥ C`. -/
  | first

section Coordinates

variable {R : Type*} [Add R] [Mul R] [One R] [OfNat R 2] (c : Chamber) (z : Fin 7 → R)

/-- The first gap `A = X₁ - X₀` of the first triple, in the parameters `z`. -/
def gapA := match c with
  | .both | .last => z 0
  | .first => z 0 + z 2

/-- The second gap `B = X₂ - X₁` of the first triple, in the parameters `z`. -/
def gapB := match c with
  | .last => z 1 + 2 * z 2
  | .both | .first => z 1

/-- The first gap `C = Y₁ - Y₀` of the second triple, in the parameters `z`. -/
def gapC := match c with
  | .both => z 0 + z 2
  | .last => z 0 + z 2 + z 3
  | .first => z 0

/-- The second gap `D = Y₂ - Y₁` of the second triple, in the parameters `z`. -/
def gapD := match c with
  | .both => z 1 + z 3
  | .last => z 1
  | .first => z 1 + 2 * z 2 + z 3

/-- The first triple `(i, i + A, i + A + B)` with `i = z_4 + 1`. Its entries are at least one. -/
def left :=
  let i := z 4 + 1
  ![i, i + gapA c z, i + gapA c z + gapB c z]

/-- The second triple `(j, j + C, j + C + D)` with `j = z_5 + 2`. Its entries are at least two, so
that the chain has two more kets in this direction. -/
def right :=
  let j := z 5 + 2
  ![j, j + gapC c z, j + gapC c z + gapD c z]

/-- The number `2A + B + 2C + D`, the sum of all entries of the two triples after subtracting from
each its least entry. -/
def skew := 2 * gapA c z + gapB c z + 2 * gapC c z + gapD c z

end Coordinates

/-- `2A + B + 2C + D ≥ 0` for nonnegative parameters. -/
theorem skew_nonneg (c : Chamber) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i) :
    0 ≤ skew c z := by
  have := hz 0
  have := hz 1
  have := hz 2
  have := hz 3
  cases c <;> dsimp only [skew, gapA, gapB, gapC, gapD] <;> positivity

/-- **Three cases suffice.** Real numbers `A, B, C, D, i, j, t ≥ 0` with `2A + B ≤ 2C + D` have
nonnegative parameters `z` in one of the three cases, with `z_4 = i`, `z_5 = j`, `z_6 = t`. -/
theorem chamber {A B C D i j t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (h : 2 * A + B ≤ 2 * C + D) (hi : 0 ≤ i) (hj : 0 ≤ j) (ht : 0 ≤ t) :
    ∃ c : Chamber, ∃ z : Fin 7 → ℝ, (∀ k, 0 ≤ z k) ∧
      gapA c z = A ∧ gapB c z = B ∧ gapC c z = C ∧ gapD c z = D ∧
      z 4 = i ∧ z 5 = j ∧ z 6 = t := by
  rcases le_total A C with h₁ | h₁
  · rcases le_total B D with h₂ | h₂
    · refine ⟨.both, ![A, B, C - A, D - B, i, j, t], ?_, ?_⟩
      · intro k; fin_cases k <;> simp <;> linarith
      · simp [gapA, gapB, gapC, gapD]
    · refine ⟨.last, ![A, D, (B - D) / 2, C - A - (B - D) / 2, i, j, t], ?_, ?_⟩
      · intro k; fin_cases k <;> simp <;> linarith
      · simp [gapA, gapB, gapC, gapD]
        ring
  · refine ⟨.first, ![C, B, A - C, D - B - 2 * (A - C), i, j, t], ?_, ?_⟩
    · intro k; fin_cases k <;> simp <;> linarith
    · simp [gapA, gapB, gapC, gapD]

end LGT.SU3Vertex.LoopChart.Shooting

end
