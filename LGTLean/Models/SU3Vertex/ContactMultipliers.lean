/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingChambers

/-!
# Linear multipliers for a first zero

The same coefficients work in all three chambers. Using separate
global column bounds and a joint tail bound makes linear weights
sufficient for both comparisons.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

section Weights

variable {R : Type*} [Add R] [Mul R] (f : ℕ → R) (s : Bool) (N t S : R)

def weightA := if s then f 22 * N + f 32 * t else f 10 * N + t
def weightB := if s then f 30 * t else f 0
def weightD := if s then S else f 0

end Weights

/-- Length parameter `i+j+3` in the interior. -/
def spanSize {R : Type*} [Add R] [OfNat R 2] [One R] (z : Fin 7 → R) :=
  z 4 + z 5 + 2 + 1

def natReal (a : ℕ) : ℝ := a

theorem weights_pos (s : Bool) {N t S : ℝ} (hn : 0 < N) (ht : 0 ≤ t) (hs : 0 ≤ S) :
    0 < weightA natReal s N t ∧ 0 ≤ weightB natReal s t ∧
    0 ≤ S ∧ 0 ≤ weightD natReal s S := by
  cases s <;> dsimp only [weightA, weightB, weightD, natReal, Bool.false_eq_true,
    ite_true, ite_false] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

end LGT.SU3Vertex.LoopChart.Shooting

end
