/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopMatrix
import LGTLean.Models.SU3Vertex.MixedBounds

/-!
# Two single steps against one step of length two

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of a
trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive kets,
taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators cleared. The
chain has triples `X, Y` of link quanta for the two orientations of a closed circuit, and the
determinant creator of `A` occurs `t` times for `M_A` and `t + 1` times for `M_B`.

The entry of `M_s` for one step at the triples `(X, Y)` is `-e_s(X, Y)`, with
`e_s = firstEntry s = V(X) p_s(X, Y)` and `V(X) = X₀ X₁ X₂`. The entry for a step of length two is
`-V(X) V(X - 1)` (`secondSize X`), for both species, and `d_s = center s` is the diagonal entry.
Write `s'` for the species other than `s`.

## Main result

`LGT.SU3Vertex.LoopChart.mixed_entries`: for `x, y ∈ ℕ³`, `t ∈ ℕ` and `0 ≤ a ≤ 7/2`,

    e_s(x + 1, y + 1) e_{s'}(x + 2, y) > a d_s(x, y + 2) V(x + 2) V(x + 1),

and the same with `d_s(y + 2, x)`. This is the polynomial inequality `margin_pos` multiplied by
`V(x + 1) V(x + 2)`, which is positive also if entries of `x` are zero.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.InversePositive

/-- At natural numbers the polynomial `margin` is
`2 p_s(x + 1, y + 1) p_{s'}(x + 2, y) - 7 d_s(x, y + 2)`, in terms of the matrix entries `adjacent`
and `center`. -/
theorem margin_eq (s rev : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    margin s rev (counts x) (counts y) (t : ℝ) =
      2 * (adjacent s (x + 1) (y + 1) t * adjacent (!s) (x + 1 + 1) y t) -
        7 * center s (if rev then y + 1 + 1 else x) (if rev then x else y + 1 + 1) t := by
  cases s <;> cases rev <;>
    simp only [margin, adjacent, center, rates, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, counts_add_one, factors_left, factors_right,
      show (2 + 2 + 2 + 1 : ℝ) = 7 by norm_num] <;>
    rw [factors_symm (counts (R := ℝ) y) (counts x)]

/-- **Two steps against one.** For `0 ≤ a ≤ 7/2`,
`e_s(x + 1, y + 1) e_{s'}(x + 2, y) > a d_s(x, y + 2) V(x + 2) V(x + 1)`, and for `rev = true` the
same with the arguments of `d_s` interchanged. -/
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
