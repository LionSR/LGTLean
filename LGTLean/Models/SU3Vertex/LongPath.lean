/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ThreeEdges
import LGTLean.Models.SU3Vertex.LoopComparison
import LGTLean.Net.InversePositive.LongComparison

/-!
# An inequality for the two factors of the seventh Casimir operator on four consecutive sites

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`. In the sector with
`n + 2` kets, `Q.lift s n t ξ = ∑ j, ξ_j (e_j - e_{j+1})` maps `ℂ^(n+1)` bijectively onto the
orthogonal complement of the one-dimensional kernel of `C_T`, and
`N • C_T (Q.lift s n t ξ) = Q.lift s n t (A B ξ)`. Here `A = Q.mat false n t` and
`B = Q.mat true n t` are the real five-diagonal matrices of `T_A T_A†` and `T_B T_B†`, with
denominators cleared, in chains of `n + 1` signed kets, which have `t` unpaired determinants for `A`
and `t + 1` for `B`. Their off-diagonal entries are nonpositive, and `N = Q.totalScale n t > 0`.

The result is the property `ManyBody.InversePositive.LongCross` for both orders of the factors:
for four consecutive indices `i, j, k, l`, increasing or decreasing,

  `B_{ii} (A_{ik} B_{kl} + A_{ij} B_{jl}) < (A_{jk} B_{kl} + A_{jj} B_{jl}) (-B_{ij})`,

and the same with `A` and `B` exchanged. Together with a similar inequality for three sites it
implies that the three smallest eigenvalues of `A B` are simple (`ThirdLevel.lean`).

After dividing by a positive product of link numbers the inequality is `three_edge` in
`ThreeEdges.lean`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.longCross` — the inequality for the matrices.
* `LGT.SU3Vertex.LoopChart.long_entries` — the same in terms of the link numbers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.InversePositive

/-- The inequality `three_edge` multiplied by the products of link numbers that occur in the
matrix entries. Here `firstEntry` and `secondSize` are the absolute values of the entries at
distance one and two from the diagonal. -/
theorem long_entries (s rev : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    (center (!s) (if rev then y + 1 + 1 + 1 else x) (if rev then x else y + 1 + 1 + 1) t : ℝ) *
        (secondSize (x + 1 + 1) * firstEntry (!s) (x + 1 + 1 + 1) y t +
          firstEntry s (x + 1) (y + 1 + 1) t * secondSize (x + 1 + 1 + 1)) <
      (firstEntry s (x + 1 + 1) (y + 1) t * firstEntry (!s) (x + 1 + 1 + 1) y t -
        center s (if rev then y + 1 + 1 else x + 1) (if rev then x + 1 else y + 1 + 1) t *
          secondSize (x + 1 + 1 + 1)) * firstEntry (!s) (x + 1) (y + 1 + 1) t := by
  have hc (u : Fin 3 → ℕ) : u + 1 - 1 = u := funext fun _ ↦ Nat.add_sub_cancel _ _
  have hu (u : Fin 3 → ℕ) : (0 : ℝ) < volume (counts (u + 1)) := volume_pos _ fun _ ↦ Nat.succ_pos _
  have he := mul_lt_mul_of_pos_right (three_edge s rev x y t)
    (mul_pos (mul_pos (hu x) (hu (x + 1))) (hu (x + 1 + 1)))
  simp only [firstEntry, secondSize, hc]
  exact lt_of_sub_pos (by convert sub_pos.mpr he using 1; ring)

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- For four consecutive sites `i, j, k, l` in either direction one has

  `B_{ii} (A_{ik} B_{kl} + A_{ij} B_{jl}) < (A_{jk} B_{kl} + A_{jj} B_{jl}) (-B_{ij})`,

where `A = Q.mat s n t` and `B` is the other factor. -/
theorem longCross : LongCross (Q.mat s n t) (Q.mat (!s) n t) := by
  intro i j k l hp
  rw [Q.diagonal, Q.diagonal]
  rcases hp with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · rw [Q.right_two s _ _ _ _ (by omega), Q.right_one _ _ _ _ _ h₃, Q.right_one _ _ _ _ _ h₁,
      Q.right_two _ _ _ _ _ (by omega), Q.right_one s _ _ _ _ h₂, Q.right_one _ _ _ _ _ h₁,
      show n - i.val = n - j.val + 1 by omega, show n - j.val = n - k.val + 1 by omega,
      show n - k.val = n - l.val + 1 by omega]
    rw [show rise Q.x l.val = rise Q.x k.val + 1 from h₃ ▸ rise_succ _ _,
      show rise Q.x k.val = rise Q.x j.val + 1 from h₂ ▸ rise_succ _ _,
      show rise Q.x j.val = rise Q.x i.val + 1 from h₁ ▸ rise_succ _ _]
    simp only [rise_succ, neg_mul_neg, neg_neg]
    rw [mul_neg, ← sub_eq_add_neg]
    exact long_entries s false _ _ _
  · rw [Q.left_two s _ _ _ _ (by omega), Q.left_one _ _ _ _ _ h₁, Q.left_one _ _ _ _ _ h₃,
      Q.left_two _ _ _ _ _ (by omega), Q.left_one s _ _ _ _ h₂, Q.left_one _ _ _ _ _ h₃,
      show n - l.val = n - k.val + 1 by omega, show n - k.val = n - j.val + 1 by omega,
      show n - j.val = n - i.val + 1 by omega]
    rw [show rise Q.x i.val = rise Q.x j.val + 1 from h₃ ▸ rise_succ _ _,
      show rise Q.x j.val = rise Q.x k.val + 1 from h₂ ▸ rise_succ _ _,
      show rise Q.x k.val = rise Q.x l.val + 1 from h₁ ▸ rise_succ _ _]
    simp only [rise_succ, neg_mul_neg, neg_neg]
    rw [mul_neg, ← sub_eq_add_neg]
    exact long_entries s true _ _ _

end LoopChain

end LGT.SU3Vertex.LoopChart

end
