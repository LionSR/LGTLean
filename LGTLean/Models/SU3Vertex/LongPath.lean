/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ThreeEdges
import LGTLean.Models.SU3Vertex.LoopComparison
import LGTLean.Net.InversePositive.LongComparison

/-!
# The four-site comparison on the entire loop chain

The common factor is now the product of the three falling factorials
at the three edges. It is positive for every path that fits.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.InversePositive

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
