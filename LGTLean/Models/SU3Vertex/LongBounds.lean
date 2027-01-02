/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.MixedBounds
import LGTLean.Models.SU3Vertex.CasimirFactors

/-!
# A comparison across three consecutive edges

Two smaller checks suffice for the extra term produced by deflation.
Keeping the degree at most six reduces the number of packed slots by
more than a factor of twelve compared with direct expansion.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

section Raw

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s rev : Bool) (x y : Fin 3 → R) (t : R)

/-- Nearest coefficient as an expression in the seven counts. -/
def edgeValue :=
  if s then passiveNear (factors x y (t + 2)) x y
  else activeNear (factors x y (t + 1)) x y (t + 1)

def siteValue :=
  if s then passiveCenter (factors x y (t + 2)) x y
  else activeCenter (factors x y (t + 1)) x y (t + 1)

/-- Compare the first and last edges with a center of the same block. -/
def longMargin :=
  2 * (edgeValue s (x + 1) (y + 1 + 1) t * edgeValue s (x + 1 + 1 + 1) y t) -
    (2 + 2 + 2 + 1 : R) * siteValue s (if rev then y + 1 + 1 + 1 else x)
      (if rev then x else y + 1 + 1 + 1) t

/-- Uniform control on the drop of a nearest coefficient. -/
def slopeMargin :=
  (2 + 1 : R) * edgeValue s (x + 1 + 1) (y + 1) t -
    2 * edgeValue s (x + 1) (y + 1 + 1) t

end Raw

def packedMargin (s rev long : Bool) : Expr 7 :=
  let x := ![Expr.var 0, Expr.var 1, Expr.var 2]
  let y := ![Expr.var 3, Expr.var 4, Expr.var 5]
  if long then longMargin s rev x y (Expr.var 6)
  else slopeMargin s x y (Expr.var 6)

theorem packedMargin_check (s rev long : Bool) :
    ((packedMargin s rev long).minus (.lit 1)).check 28 = true := by
  cases long <;> cases s <;> cases rev <;> decide +kernel

theorem packedMargin_pos (s rev long : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 < if long then longMargin s rev x y t else slopeMargin s x y t := by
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
  have he : (packedMargin s rev long).value v =
      if long then longMargin s rev x y t else slopeMargin s x y t := by
    cases long <;> cases s <;> cases rev <;> rfl
  rw [← he]
  exact Expr.pos _ (packedMargin_check s rev long) v hv

theorem edgeValue_counts (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    edgeValue s (counts x) (counts y) (t : ℝ) = adjacent s x y t := by
  cases s <;> simp [edgeValue, adjacent, rates]

theorem siteValue_counts (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    siteValue s (counts x) (counts y) (t : ℝ) = center s x y t := by
  cases s <;> simp [siteValue, center, rates]

end LGT.SU3Vertex.LoopChart

end
