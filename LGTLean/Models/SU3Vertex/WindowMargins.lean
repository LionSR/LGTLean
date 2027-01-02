/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactCoefficients
import LGTLean.Models.SU3Vertex.ShootingMargins

/-!
# Checking one window of four consecutive sites

The first zero estimates require a drop bound, a separation
between the product of two edges and the diagonal, and control
of the preceding diagonal. All follow at degree six or less.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

open ManyBody.InversePositive

inductive Test
  | drop
  | strength
  | separate

section Raw

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

def localMargin (test : Test) :=
  let p := front s x y t
  let r := edgeValue (!s) x y t + volume (x - 1)
  let u := p * opposite s x y t - siteValue (!s) x y t
  let a : R := 2 + 2 + 2
  match test with
  | .drop => edgeValue s x y t - p
  | .strength => edgePair s x y t - a * prior s x y t
  | .separate => if s then (a + 2) * u - (2 + 1 : R) * p * (p + r)
    else a * u - p * (p + r)

end Raw

variable (s : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

def checkAt (i : Test) : Expr 7 :=
  localMargin s (stages inputX + 1) (stages inputY + 1 + 1) inputT i

theorem check_local (i : Test) : short.input (checkAt s i - 1) = true := by
  cases i <;> cases s <;> decide +kernel

private theorem eval_test (i : Test) (a b : Fin 3 → ℝ) (t : ℝ) :
    (checkAt s i).value (inputs a b t) =
      localMargin s (stages a + 1) (stages b + 1 + 1) t i := by
  cases i <;> cases s <;> rfl

theorem local_margins (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ho : InOrder x) (ho' : InOrder y) :
    front s (x + 1) (y + 1 + 1) t ≤ edgeValue s (x + 1) (y + 1 + 1) t ∧
      strength s (x + 1) (y + 1 + 1) t ∧ separation s (x + 1) (y + 1 + 1) t := by
  have hp (i : Test) : 0 < localMargin s (x + 1) (y + 1 + 1) t i := by
    obtain ⟨a, ha, rfl⟩ := ho.exists_stages hx
    obtain ⟨b, hb, rfl⟩ := ho'.exists_stages hy
    rw [← eval_test]
    exact Grid.pos short_good (check_local s i) _ (inputs_nonneg ha hb ht)
  refine ⟨(sub_pos.mp (hp .drop)).le, ?_, ?_⟩
  · have h := hp .strength
    dsimp only [localMargin] at h
    unfold strength
    linarith only [h]
  · have h := hp .separate
    cases s <;>
      simp only [localMargin, separation, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;>
      linarith only [h]

private theorem gap_arithmetic (s : Bool) {P Q K R D E : ℝ}
    (hp : 0 < P) (hk : 0 < K) (hr : 0 ≤ R)
    (he : 6 * E < K * P)
    (hs : (if s then 3 * P / 8 else P / 6) * (P + R) < P * Q - D) :
    (P + R) * E < K * (P * Q - D) := by
  have hm : P / 6 * (P + R) < P * Q - D := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (add_nonneg hp.le hr)) hs
    split <;> linarith only [hp]
  linarith only [mul_lt_mul_of_pos_left hm hk,
    mul_lt_mul_of_pos_right he (add_pos_of_pos_of_nonneg hp hr)]

theorem gap_test (hp : 0 < front s x y t) (hk : 0 < edgeValue s x y t)
    (hr : 0 ≤ edgeValue (!s) x y t + volume (x - 1))
    (he : strength s x y t) (hs : separation s x y t) :
    (front s x y t + (edgeValue (!s) x y t + volume (x - 1))) * prior s x y t <
    edgeValue s x y t * (front s x y t * opposite s x y t - siteValue (!s) x y t) :=
  gap_arithmetic s hp hk hr he hs

end LGT.SU3Vertex.LoopChart.Shooting

end
