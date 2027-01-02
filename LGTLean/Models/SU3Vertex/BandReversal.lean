/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SortedLabels

/-!
# Reversing a chain

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

On the sector with `n + 2` kets the positive eigenvalues of the seventh Casimir operator are, up to
a positive factor, those of `Q.product n t = M_A M_B`, the product of two five-diagonal matrices
`M_s = Q.mat s n t` of order `n + 1`. The chain `Q.reverse` has the triples `(y, x)`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.reverse_mat`: the entry `(i, j)` of `M_s` for `Q.reverse` is
  the entry `(n - i, n - j)` of `M_s` for `Q`.
* `LGT.SU3Vertex.LoopChart.LoopChain.reverse_eigen`: if `v` is an eigenvector of `M_A M_B` for `Q`,
  then `(v_n, …, v_0)` is one for `Q.reverse`, with the same eigenvalue.

So one may assume that `Σ_i x_i ≤ Σ_i y_i`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The matrix `M_s` of the reversed chain is that of the chain with rows and columns in reverse
order. -/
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

/-- The matrix `M_s` of the reversed chain maps the reversed vector to the reversed image. -/
theorem reverse_action (v : Fin (n + 1) → ℂ) :
    (Q.reverse.mat s n t).map Complex.ofRealHom *ᵥ (v ∘ Fin.rev) =
      ((Q.mat s n t).map Complex.ofRealHom *ᵥ v) ∘ Fin.rev := by
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct, Matrix.map_apply, Q.reverse_mat]
  exact Equiv.sum_comp Fin.revPerm
    (fun j ↦ Complex.ofRealHom (Q.mat s n t i.rev j) * v j)

/-- Reversing the entries maps eigenvectors of `M_A M_B` for the chain to eigenvectors for the
reversed chain with the same eigenvalue. -/
theorem reverse_eigen {r : ℝ} {v : Fin (n + 1) → ℂ}
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) :
    (Q.reverse.product n t).map Complex.ofRealHom *ᵥ (v ∘ Fin.rev) =
      (r : ℂ) • (v ∘ Fin.rev) := by
  rw [product, Matrix.map_mul, ← mulVec_mulVec] at he ⊢
  rw [Q.reverse_action, Q.reverse_action, he]
  rfl

end LGT.SU3Vertex.LoopChart.LoopChain

end
