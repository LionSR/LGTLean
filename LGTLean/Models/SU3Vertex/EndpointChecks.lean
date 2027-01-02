/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailEnvelope
import LGTLean.Models.SU3Vertex.ContactCoefficients

/-!
# The first two jumps dominate the global spectral bound

Here the length is two plus a free nonnegative parameter. A
degree-twelve check controls the first site in all sectors where
a second jump is present.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

/-- No displacement variable is needed at the endpoint. This smaller
grid has only 426,049 positions. -/
private def initial : Plan 6 where
  small := ⟨![1466, 1334, 1309, 249, 243, 47], 1466, 6, 37⟩
  large := ⟨![35504, 33160, 28891, 2405, 917, 250], 35504, 12, 63⟩
  period := 10788
  levels := 5

private theorem initial_good : initial.good = true := by decide +kernel

private def params : Fin 7 → Expr 6 :=
  ![.var 0, .var 1, .var 2, .var 3, .var 4, .var 4, .var 5]

private def capacity (c : Chamber) : Circuit 6 :=
  let x := wholeLeft c params (.lit 0)
  let y := wholeRight c params (.var 4 + 2)
  let t := Expr.var 5
  Circuit.of (front false x y t * opposite false x y t) * Circuit.of (siteValue false x y t)

private def term (c : Chamber) (s : Bool) :=
  (fullEnvelope c s).bind (fullInputs params (.var 4 + 2))

private def normProduct (c : Chamber) : Circuit 6 :=
  Circuit.of (term c false) * Circuit.of (term c true)

set_option Elab.async false
set_option maxRecDepth 4000

private theorem product_ready (c : Chamber) : (normProduct c).ready initial = true := by
  cases c <;> decide +kernel

private theorem capacity_ready (c : Chamber) : (capacity c).ready initial = true := by
  cases c <;> decide +kernel

private theorem both : (normProduct .both).check initial (capacity .both) = true :=
  by decide +kernel

private theorem last : (normProduct .last).check initial (capacity .last) = true :=
  by decide +kernel

private theorem first : (normProduct .first).check initial (capacity .first) = true :=
  by decide +kernel

theorem endpoint_bound (c : Chamber) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i) :
    let x := wholeLeft c z 0
    let y := wholeRight c z (z 4 + 2)
    wholeValue c false z (z 4 + 2) * wholeValue c true z (z 4 + 2) ≤
      front false x y (z 6) * opposite false x y (z 6) * siteValue false x y (z 6) := by
  let y : Fin 6 → ℝ := ![z 0, z 1, z 2, z 3, z 4, z 6]
  have hy (i) : 0 ≤ y i := by fin_cases i <;> simp only [y] <;> exact hz _
  have ht : (normProduct c).check initial (capacity c) = true := by
    cases c
    · exact both
    · exact last
    · exact first
  have h := Circuit.le initial_good (product_ready c) (capacity_ready c) ht y hy
  have hv (s : Bool) : wholeValue c s z (z 4 + 2) = (term c s).value y := by
    rw [wholeValue, term, Expr.value_bind]
    apply congrArg ((fullEnvelope c s).value)
    funext i
    fin_cases i <;> rfl
  dsimp only
  rw [hv, hv]
  cases c <;> exact h

end LGT.SU3Vertex.LoopChart.Shooting

end
