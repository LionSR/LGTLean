/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SortedLabels

/-!
# Changing the direction of the loop chain

Exchanging the residual counts and reversing the coordinates
conjugates both denominator-cleared factors by the same permutation.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem reverse_mat (i j : Fin (n + 1)) :
    (Q.reverse.mat s n t i j : ℝ) = Q.mat s n t i.rev j.rev := by
  simp only [mat, reverse, Matrix.of_apply]
  rw [show j.rev.val = n - j.val by simp [Fin.val_rev],
    show n - (n - j.val) = j.val by omega, center_symm]
  have hi : i.rev.val = n - i.val := by simp [Fin.val_rev]
  rw [fiveBand, fiveBand, hi]
  simp only [show (n - i.val = n - j.val) = (i.val = j.val) by apply propext; omega,
    show (n - i.val + 1 = n - j.val) = (j.val + 1 = i.val) by apply propext; omega,
    show (n - i.val + 2 = n - j.val) = (j.val + 2 = i.val) by apply propext; omega,
    show (n - j.val + 1 = n - i.val) = (i.val + 1 = j.val) by apply propext; omega,
    show (n - j.val + 2 = n - i.val) = (i.val + 2 = j.val) by apply propext; omega]
  exact sub_right_comm _ _ _

theorem reverse_action (v : Fin (n + 1) → ℂ) :
    (Q.reverse.mat s n t).map Complex.ofRealHom *ᵥ (v ∘ Fin.rev) =
      ((Q.mat s n t).map Complex.ofRealHom *ᵥ v) ∘ Fin.rev := by
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct, Matrix.map_apply, Q.reverse_mat]
  exact Equiv.sum_comp Fin.revPerm
    (fun j ↦ Complex.ofRealHom (Q.mat s n t i.rev j) * v j)

theorem reverse_eigen {r : ℝ} {v : Fin (n + 1) → ℂ}
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) :
    (Q.reverse.product n t).map Complex.ofRealHom *ᵥ (v ∘ Fin.rev) =
      (r : ℂ) • (v ∘ Fin.rev) := by
  rw [product, Matrix.map_mul, ← mulVec_mulVec] at he ⊢
  rw [Q.reverse_action, Q.reverse_action, he]
  rfl

end LGT.SU3Vertex.LoopChart.LoopChain

end
