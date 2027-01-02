/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailEnvelope

/-!
# One substitution for every tail displacement

Split the distance to the far end into the distance already
travelled and the distance still available. This avoids separate
checks at displacement zero or one.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

private def anchor {R : Type*} [Add R] (u : Fin 8 → R) : Fin 7 → R :=
  ![u 0, u 1, u 2, u 3, u 4, u 5 + u 7, u 6]

def residual (c : Chamber) (s : Bool) : Expr 8 :=
  (tailEnvelope c).bind (anchor Expr.var) -
    wholeMass c s (anchor Expr.var) (.var 4 + .var 7) (.var 5)

theorem evaluate (c : Chamber) (s : Bool) (u : Fin 8 → ℝ) :
    (residual c s).value u =
      (tailEnvelope c).value (anchor u) - wholeMass c s (anchor u) (u 4 + u 7) (u 5) := by
  change ((tailEnvelope c).bind _).value u - _ = _
  rw [Expr.value_bind]
  apply congrArg₂ (· - ·)
  · apply congrArg ((tailEnvelope c).value)
    funext i
    fin_cases i <;> rfl
  · cases c <;> cases s <;> rfl

private theorem transport (c : Chamber) (s : Bool) (z : Fin 7 → ℝ) (r : ℝ) :
    massAt c s z r = wholeMass c s (tailInputs z (z 4 + 1) (z 5 + 2))
      (z 4 + 1 + r) (z 5 + 2 - r) := by
  unfold wholeMass massAt
  congr 1
  · funext i
    cases c <;> fin_cases i <;> simp [wholeLeft, left, tailInputs, gapA, gapB] <;> ring
  · funext i
    cases c <;> fin_cases i <;> simp [wholeRight, right, tailInputs, gapC, gapD] <;> ring

private theorem upper (E : Expr 7) (z : Fin 7 → ℝ) :
    (E.bind (tailInputs Expr.var (.var 4 + 1) (.var 5 + 2))).value z =
      E.value (tailInputs z (z 4 + 1) (z 5 + 2)) := by
  rw [Expr.value_bind]
  apply congrArg (E.value)
  funext i
  fin_cases i <;> rfl

theorem bound_of_input (c : Chamber) (s : Bool) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i)
    (check : tail.input (residual c s) = true)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ z 5 + 2) :
    massAt c s z r ≤ (envelope c).value z := by
  let u : Fin 8 → ℝ := ![z 0, z 1, z 2, z 3, z 4 + 1, z 5 + 2 - r, z 6, r]
  have hu (i) : 0 ≤ u i := by
    fin_cases i
    · exact hz 0
    · exact hz 1
    · exact hz 2
    · exact hz 3
    · exact add_nonneg (hz 4) zero_le_one
    · exact sub_nonneg.mpr hr'
    · exact hz 6
    · exact hr
  have he : anchor u = tailInputs z (z 4 + 1) (z 5 + 2) := by
    simp [anchor, u, tailInputs]
  have hm := Grid.nonneg tail_good check u hu
  rw [evaluate, he, sub_nonneg] at hm
  rw [transport, envelope, upper]
  exact hm

end LGT.SU3Vertex.LoopChart.Shooting

end
