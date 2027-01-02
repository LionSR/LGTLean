/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingMargins
import LGTLean.Models.SU3Vertex.ProductBound

/-!
# Permuting the residual counts independently

The denominator-cleared entries are symmetric in the two triples
separately. The denominators themselves need not be invariant.
Only the cleared product will be transported to an ordered chain.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

namespace Shooting

def permuteNear {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (s b rev : Bool) (x y : Fin 3 → R) (t : R) :=
  if rev then edgeValue s y (interchange b x) t - edgeValue s y x t
  else edgeValue s (interchange b x) y t - edgeValue s x y t

theorem near_test (s b rev : Bool) :
    short.input (permuteNear s b rev inputX inputY inputT) = true := by
  cases s <;> cases b <;> cases rev <;> decide +kernel

theorem near_zero (s b rev : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : permuteNear s b rev x y t = 0 := by
  have aux (z : Fin 3 → ℝ) (hz : 0 ≤ z) : 0 ≤ permuteNear s b rev z y t := by
    have h : (permuteNear s b rev inputX inputY inputT).value (inputs z y t) =
        permuteNear s b rev z y t := by cases s <;> cases b <;> cases rev <;> rfl
    rw [← h]
    exact Grid.nonneg short_good (near_test s b rev) _ (inputs_nonneg hz hy ht)
  refine le_antisymm ?_ (aux _ hx)
  have hh := aux _ (interchange_nonneg b hx)
  unfold permuteNear at hh ⊢
  rw [interchange_twice] at hh
  split_ifs at hh ⊢ <;> linarith

end Shooting

variable (s b : Bool) (x y : Fin 3 → ℕ) (t : ℕ)

theorem counts_interchange :
    counts (interchange b x) = (interchange b (counts x) : Fin 3 → ℝ) := by
  funext i
  cases b <;> fin_cases i <;> rfl

theorem volume_interchange (z : Fin 3 → ℝ) : volume (interchange b z) = volume z := by
  cases b
  · exact congrArg (· * z 2) (mul_comm (z 1) (z 0))
  · exact mul_right_comm (z 0) (z 2) (z 1)

theorem second_interchange :
    (secondSize (interchange b x) : ℝ) = secondSize x := by
  have h : interchange b x - 1 = interchange b (x - 1) := by
    funext i; cases b <;> fin_cases i <;> rfl
  rw [secondSize, secondSize, h, counts_interchange, counts_interchange,
    volume_interchange, volume_interchange]

theorem first_interchange :
    (firstEntry s (interchange b x) y t : ℝ) = firstEntry s x y t ∧
    (firstEntry s y (interchange b x) t : ℝ) = firstEntry s y x t := by
  have h := sub_eq_zero.mp (Shooting.near_zero s b false (counts_nonneg x)
    (counts_nonneg y) (Nat.cast_nonneg t))
  have h' := sub_eq_zero.mp (Shooting.near_zero s b true (counts_nonneg x)
    (counts_nonneg y) (Nat.cast_nonneg t))
  simp only [firstEntry, ← edgeValue_counts, counts_interchange, volume_interchange, h, h',
    and_self]

theorem center_interchange : (center s (interchange b x) y t : ℝ) = center s x y t := by
  have h := colMass_interchange s b (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  rw [← counts_interchange, colMass_eq, colMass_eq, (first_interchange s b x y t).1,
    (first_interchange s b x y t).2, second_interchange] at h
  exact add_right_cancel (add_right_cancel h)

theorem center_symm : (center s x y t : ℝ) = center s y x t := by
  have h := colMass_symm s (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  rw [colMass_eq, colMass_eq] at h
  linarith only [h]

end LGT.SU3Vertex.LoopChart

end
