/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Preorder.Finite
import Mathlib.Basic.Real.Basic

/-!
# Uniqueness of an ordered and normalized real eigenbasis

Let `A` be a real square matrix with a linearly ordered index set, and suppose that `V` and `W` are
matrices of eigenvectors, `A V = V diag x` and `A W = W diag y`, with `V` invertible and with `x`
and `y` strictly decreasing. If a linear functional `w` with all `w i ≠ 0` takes the value `w i` on
the `i`th column of both `V` and `W`, then `x = y` and `V = W`.

The distinct numbers `y i` are eigenvalues of `A`, which has exactly the eigenvalues `x i`; since
both lists are decreasing they agree. The eigenspaces are then one-dimensional and the functional
fixes the scalar. The theorem is used for the rescaling in the seventh Casimir problem in
`docs/conjectures/seventh_casimir.md`.

## Main results

* `ManyBody.ordered_basis_unique`.
-/

open Matrix

noncomputable section

namespace ManyBody

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Two matrices `V`, `W` of eigenvectors of `A`, with `V` invertible, strictly decreasing
eigenvalues and the same nonzero values `w i` of the functional `w` on the `i`th columns, are
equal, and so are the eigenvalues. -/
theorem ordered_basis_unique {A V W : Matrix ι ι ℝ} {x y w : ι → ℝ}
    (hv : IsUnit V) (hw : ∀ i, w i ≠ 0) (hnv : w ᵥ* V = w) (hnw : w ᵥ* W = w)
    (hx : StrictAnti x) (hy : StrictAnti y)
    (h₁ : A * V = V * diagonal x) (h₂ : A * W = W * diagonal y) :
    x = y ∧ V = W := by
  let E := V⁻¹ * W
  have he : V * E = W := mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det V).mp hv)
  have hl : w ᵥ* E = w := by rw [← hnv, vecMul_vecMul, he, hnw, hnv]
  have hd : diagonal x * E = E * diagonal y := by
    apply hv.mul_right_inj.mp
    rw [← Matrix.mul_assoc, ← h₁, Matrix.mul_assoc, he, h₂, ← Matrix.mul_assoc, he]
  have hxy (i j : ι) (hij : E i j ≠ 0) : x i = y j := by
    have e := Matrix.ext_iff.mpr hd i j
    rw [diagonal_mul, mul_diagonal, mul_comm (E i j)] at e
    exact mul_right_cancel₀ hij e
  have hex (j : ι) : ∃ i, E i j ≠ 0 := by
    by_contra! h
    exact hw j (by rw [← hl]; simp [vecMul, dotProduct, h])
  choose f hf using hex
  have hf' : StrictMono f := by
    intro i j hij
    rw [← hx.lt_iff_gt, hxy _ _ (hf j), hxy _ _ (hf i)]
    exact hy hij
  have e : x = y := by
    funext j
    simpa [hf'.eq_id] using hxy _ _ (hf j)
  have hdiag : E = diagonal (fun i ↦ E i i) := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    rw [diagonal_apply_ne _ hij]
    by_contra h
    exact hij (hy.injective (by rw [← e]; exact (hxy i j h).trans (congrFun e j).symm))
  have hone (i : ι) : E i i = 1 := by
    have h := congrFun hl i
    rw [hdiag, vecMul_diagonal] at h
    exact mul_left_cancel₀ (hw i) (h.trans (mul_one _).symm)
  rw [hdiag, show (fun i ↦ E i i) = (fun _ ↦ (1 : ℝ)) from funext hone, diagonal_one, mul_one] at he
  exact ⟨e, he⟩

end ManyBody
