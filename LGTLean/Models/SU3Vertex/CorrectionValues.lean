/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.MinorValues
import LGTLean.Models.SU3Vertex.PassiveValues

/-!
# One formula for the Capelli correction

The sum of three principal minors and the shifted traces has only
three terms. The two moving coefficients separate the orientations.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

section Scalars

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (r x y : Fin 3 → R)

def volume := r 0 * r 1 * r 2

def perimeter := x 0 + x 1 + x 2

/-- Contribution of the minors to a nearest neighbour. -/
def drift :=
  r 0 * r 1 + r 1 * r 2 + r 2 * r 0 -
    (r 0 * (x 0 - 1) + r 1 * (x 1 - 1) + r 2 * (x 2 - 1))

/-- The unshifted entry of the correction. -/
def stay (t : R) :=
  r 2 * minorStay r x y 0 1 2 + r 0 * minorStay r x y 1 2 0 + r 1 * minorStay r x y 2 0 1 +
    volume r * (t + 1) * (perimeter x + perimeter y + (t + 2))

end Scalars

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}
variable {x y : Fin 3 → ℂ}

/-- Replace one circuit by the reverse. -/
def shift (s : Bool) (F : PairPoly) := loop (!s) 0 1 2 * cut s 0 1 2 F

theorem Powers.off_row_eq (h : Powers false i j k x y (off F)) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    off (rowOp 0 i i F) = C (x k + y j) * off F := by
  have h₁ : X (i, j) * pderiv (i, j) (off F) = C (x k) * off F := h.c
  have h₂ : X (i, k) * pderiv (i, k) (off F) = C (y j) * off F := h.v
  rw [off_row hij hik hjk, h₁, h₂, map_add, add_mul]

theorem IsVertexPolynomial.minor_value (h : IsVertexPolynomial t w F)
    (g : Powers false i j k x y (off F)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (H w) * off (minor i j F) =
      C (legFactor w k) * (C (minorStay (legFactor w) x y i j k) * off F +
      C (legFactor w j - (x k - 1)) * (loop true i j k * cut false i j k (off F)) +
      C (legFactor w i - (y k - 1)) * (loop false i j k * cut true i j k (off F))) := by
  have he : H w = legFactor w k * (legFactor w i * legFactor w j) := by
    have hu : Finset.univ = {k, i, j} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        simp [hij, hik.symm, hjk.symm])).symm
    have hp : H w = ∏ a, legFactor w a := (Fin.prod_univ_three _).symm
    rw [hp, hu]
    simp [hij, hik.symm, hjk.symm]
  rw [he, map_mul, map_mul, mul_assoc, h.numerator_minor hij hik hjk, g.minor_expansion hij hik hjk]

theorem IsVertexPolynomial.correction_value (h : IsVertexPolynomial t w F)
    (g : Powers false 0 1 2 x y (off F)) :
    C (H w) * off (correction t F) =
      C (stay (legFactor w) x y t) * off F +
      C (drift (legFactor w) x) * shift false (off F) +
      C (drift (legFactor w) y) * shift true (off F) := by
  have ha : (0 : Fin 3) ≠ 1 := by decide
  have hb : (0 : Fin 3) ≠ 2 := by decide
  have hc : (1 : Fin 3) ≠ 2 := by decide
  rw [correction, minor_symm 0 2, map_add, map_add, map_add, map_add,
    mul_add, mul_add, mul_add, mul_add, h.minor_value g ha hb hc,
    h.minor_value g.rot hc ha.symm hb.symm, h.minor_value g.rot.rot hb.symm hc.symm ha]
  simp only [shift, Bool.not_false, Bool.not_true, map_mul, map_add, map_natCast, map_one,
    map_ofNat, g.off_row_eq ha hb hc, g.rot.off_row_eq hc ha.symm hb.symm,
    g.rot.rot.off_row_eq hb.symm hc.symm ha, loop_rot _ 1 2 0, loop_rot _ 0 1 2,
    cut_rot _ 1 2 0, cut_rot _ 0 1 2, stay, volume, H, drift, perimeter, map_sub]
  ring

end LGT.SU3Vertex.LoopChart

end
