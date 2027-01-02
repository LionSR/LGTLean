/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailEnvelope

/-!
# Whole-chain column bounds

For the absolute column sums of either factor take an envelope in
the total length and four gaps. The two distances are arbitrary
nonnegative reals in this check, including either endpoint.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

private def majorant (c : Chamber) (s : Bool) : Expr 7 :=
  whole c s (.var 4 + .var 5) - wholeMass c s Expr.var (.var 4) (.var 5)

private theorem check (c : Chamber) (s : Bool) :
    short.input (majorant c s) = true := by
  cases c <;> cases s <;> decide +kernel

theorem whole_column (c : Chamber) (s : Bool) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i)
    {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    wholeMass c s z i j ≤ wholeValue c s z (i + j) := by
  let y : Fin 7 → ℝ := ![z 0, z 1, z 2, z 3, i, j, z 6]
  have hy (k) : 0 ≤ y k := by
    fin_cases k <;> simp only [y] <;> first | exact hi | exact hj | exact hz _
  have hh := Grid.nonneg short_good (check c s) y hy
  have he : (majorant c s).value y = wholeValue c s z (i + j) - wholeMass c s z i j := by
    change (whole c s _).value y - _ = _
    rw [whole_value]
    apply congrArg₂ (· - ·)
    · rfl
    · cases c <;> cases s <;> rfl
  rwa [he, sub_nonneg] at hh

end LGT.SU3Vertex.LoopChart.Shooting

end
