/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingGrid

/-!
# The three ordered chambers

Write two sorted triples as `(i,i+A,i+A+B)` and `(j,j+C,j+C+D)`.
After orientation, `2A+B ≤ 2C+D`. Split according to which of the
two gaps is larger. Seven independent nonnegative parameters then
suffice, including the determinant count.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

/-- There are three possibilities, since both gaps on the left
cannot be strictly larger. -/
inductive Chamber
  | both
  | last
  | first

section Coordinates

variable {R : Type*} [Add R] [Mul R] [One R] [OfNat R 2] (c : Chamber) (z : Fin 7 → R)

def gapA := match c with
  | .both | .last => z 0
  | .first => z 0 + z 2

def gapB := match c with
  | .last => z 1 + 2 * z 2
  | .both | .first => z 1

def gapC := match c with
  | .both => z 0 + z 2
  | .last => z 0 + z 2 + z 3
  | .first => z 0

def gapD := match c with
  | .both => z 1 + z 3
  | .last => z 1
  | .first => z 1 + 2 * z 2 + z 3

/-- The first count in this window is at least one. -/
def left :=
  let i := z 4 + 1
  ![i, i + gapA c z, i + gapA c z + gapB c z]

/-- Two further steps are possible to the right. -/
def right :=
  let j := z 5 + 2
  ![j, j + gapC c z, j + gapC c z + gapD c z]

def skew := 2 * gapA c z + gapB c z + 2 * gapC c z + gapD c z

end Coordinates

theorem skew_nonneg (c : Chamber) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i) :
    0 ≤ skew c z := by
  have := hz 0
  have := hz 1
  have := hz 2
  have := hz 3
  cases c <;> dsimp only [skew, gapA, gapB, gapC, gapD] <;> positivity

/-- The decomposition is over the reals. No parity assumption
on the two gaps is necessary. -/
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
