/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopMatrix
import LGTLean.Models.SU3Vertex.MixedBounds

/-!
# Comparisons on three consecutive loop states

The falling factorial common to both paths is strictly positive even
at either end of a run. Thus the polynomial comparison applies without
an exceptional boundary case.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.InversePositive

theorem margin_eq (s rev : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    margin s rev (counts x) (counts y) (t : ℝ) =
      2 * (adjacent s (x + 1) (y + 1) t * adjacent (!s) (x + 1 + 1) y t) -
        7 * center s (if rev then y + 1 + 1 else x) (if rev then x else y + 1 + 1) t := by
  cases s <;> cases rev <;>
    simp only [margin, adjacent, center, rates, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, counts_add_one, factors_left, factors_right,
      show (2 + 2 + 2 + 1 : ℝ) = 7 by norm_num] <;>
    rw [factors_symm (counts (R := ℝ) y) (counts x)]

theorem mixed_entries (s rev : Bool) (x y : Fin 3 → ℕ) (t : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 7 / 2) :
    0 < firstEntry s (x + 1) (y + 1) t * firstEntry (!s) (x + 1 + 1) y t -
      a * center s (if rev then y + 1 + 1 else x) (if rev then x else y + 1 + 1) t *
        secondSize (x + 1 + 1) := by
  have he := margin_pos s rev (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  rw [margin_eq] at he
  have hx : ∀ i, 0 < (x + 1) i := fun _ ↦ Nat.succ_pos _
  have hx' : ∀ i, 0 < (x + 1 + 1) i := fun _ ↦ Nat.succ_pos _
  have hp := mul_pos (adjacent_pos s _ (y + 1) t hx) (adjacent_pos (!s) _ y t hx')
  have h :
      0 < adjacent s (x + 1) (y + 1) t * adjacent (!s) (x + 1 + 1) y t -
        a * center s (if rev then y + 1 + 1 else x) (if rev then x else y + 1 + 1) t := by
    generalize center (R := ℝ) s _ _ t = d at *
    rcases le_total d 0 with hd | hd
    · exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ha hd).trans_lt hp)
    · apply sub_pos.mpr
      apply (mul_le_mul_of_nonneg_right ha' hd).trans_lt
      linarith only [he]
  apply (mul_pos h (mul_pos (volume_pos _ hx) (volume_pos _ hx'))).trans_eq
  have hc : (x + 1 + 1) - 1 = x + 1 := by
    funext i
    exact Nat.add_sub_cancel _ _
  rw [firstEntry, firstEntry, secondSize, hc]
  ring

end LGT.SU3Vertex.LoopChart

end
