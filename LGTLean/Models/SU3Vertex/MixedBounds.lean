/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.KetLoops
import LGTLean.Models.SU3Vertex.LoopFactors
import LGTLean.Net.PolynomialCertificate.Packed

/-!
# A uniform factor of 7/2 in the two-step comparison

The two nearest entries of successive blocks dominate a diagonal
entry times a two-step jump by more than a factor of 7/2. The
common falling factorial is removed first. Each remaining polynomial
has degree six in seven variables. Two evaluations certify its
coefficient signs simultaneously on the entire nonnegative orthant.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- Twice a product of nearest terms minus seven times the direct
two-step term, with the falling factorial removed. `s` selects the
first block and `rev` the direction on the chain. -/
def margin {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (s rev : Bool) (x y : Fin 3 → R) (t : R) :=
  let r := factors x (y + 1 + 1) (t + 1)
  let g := factors x (y + 1 + 1) (t + 2)
  let p := if rev then y + 1 + 1 else x
  let q := if rev then x else y + 1 + 1
  if s then
    2 * (passiveNear g (x + 1) (y + 1) * activeNear r (x + 1 + 1) y (t + 1)) -
      (2 + 2 + 2 + 1 : R) * passiveCenter g p q
  else
    2 * (activeNear r (x + 1) (y + 1) (t + 1) * passiveNear g (x + 1 + 1) y) -
      (2 + 2 + 2 + 1 : R) * activeCenter r p q (t + 1)

def marginExpr (s rev : Bool) : Expr 7 :=
  margin s rev ![Expr.var 0, Expr.var 1, Expr.var 2] ![Expr.var 3, Expr.var 4, Expr.var 5]
    (Expr.var 6)

/-- All four comparisons by kernel arithmetic. Twenty-eight bits suffice
for each unsigned part. -/
theorem margin_check (s rev : Bool) :
    ((marginExpr s rev).minus (.lit 1)).check 28 = true := by
  cases s <;> cases rev <;> decide +kernel

theorem margin_pos (s rev : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < margin s rev x y t := by
  let v : Fin 7 → ℝ := ![x 0, x 1, x 2, y 0, y 1, y 2, t]
  have hv (i : Fin 7) : 0 ≤ v i := by
    fin_cases i
    · exact hx 0
    · exact hx 1
    · exact hx 2
    · exact hy 0
    · exact hy 1
    · exact hy 2
    · exact ht
  have he : (marginExpr s rev).value v = margin s rev x y t := by
    cases s <;> cases rev <;> rfl
  rw [← he]
  exact Expr.pos _ (margin_check s rev) v hv

end LGT.SU3Vertex.LoopChart

end
