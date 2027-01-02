/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Simplicity
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The criterion for the transposed product on complex vectors

Let `A` be a real square matrix and `u` a real number. The eigenspace of `A` at `u` on complex
vectors has at most the dimension of the one on real vectors, and the eigenspaces of `A` and of its
transpose have the same dimension. Consequently, if the coefficients of two real five-diagonal
matrices satisfy the inequalities `Certificate n μ k P`, the transpose of their product has an
eigenspace of dimension at most one at `μ²` on complex vectors. The transpose occurs if the action
of an operator is given on a basis, in columns.

## Main results

* `ManyBody.Pentadiagonal.finrank_eigenspace_ofReal_le`,
  `ManyBody.Pentadiagonal.finrank_eigenspace_transpose`.
* `ManyBody.Pentadiagonal.Certificate.finrank_complex_transpose_le_one`.
-/

open Module Matrix

noncomputable section

namespace ManyBody.Pentadiagonal

variable {ι : Type*} [Fintype ι]

private theorem restrict_eigenvector (A : Matrix ι ι ℝ) (u : ℝ)
    (f : ℂ →ₗ[ℝ] ℝ) (x : ι → ℂ)
    (hx : x ∈ End.eigenspace (A.map (↑)).mulVecLin (u : ℂ)) :
    (fun i ↦ f (x i)) ∈ End.eigenspace A.mulVecLin u := by
  rw [End.mem_eigenspace_iff] at hx ⊢
  funext i
  have he := congrArg f (congrFun hx i)
  simp only [mulVecLin_apply, mulVec, dotProduct, map_apply, Pi.smul_apply,
    smul_eq_mul, map_sum] at he ⊢
  simpa only [← Complex.real_smul, map_smul, smul_eq_mul] using he

/-- At a real eigenvalue, the eigenspace of a real matrix on complex vectors has at most the
dimension of the eigenspace on real vectors. -/
theorem finrank_eigenspace_ofReal_le (A : Matrix ι ι ℝ) (u : ℝ) :
    finrank ℂ (End.eigenspace (A.map (↑)).mulVecLin (u : ℂ)) ≤
      finrank ℝ (End.eigenspace A.mulVecLin u) := by
  let E := End.eigenspace (A.map (↑)).mulVecLin (u : ℂ)
  let F := End.eigenspace A.mulVecLin u
  let l (f : ℂ →ₗ[ℝ] ℝ) : E →ₗ[ℝ] F :=
    LinearMap.codRestrict F (LinearMap.pi fun i ↦
      f.comp ((LinearMap.proj i).comp (E.subtype.restrictScalars ℝ)))
      fun x ↦ restrict_eigenvector A u f _ x.property
  let g := (l Complex.reCLM.toLinearMap).prod (l Complex.imCLM.toLinearMap)
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    funext i
    exact Complex.ext
      (congrArg (fun z : F × F ↦ (z.1 : ι → ℝ) i) he)
      (congrArg (fun z : F × F ↦ (z.2 : ι → ℝ) i) he)
  have h := LinearMap.finrank_le_finrank_of_injective hg
  rw [finrank_prod, ← finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex] at h
  change finrank ℂ E ≤ finrank ℝ F
  omega

/-- The eigenspaces of a matrix and of its transpose at the same scalar have the same dimension. -/
theorem finrank_eigenspace_transpose {K : Type*} [Field K] (A : Matrix ι ι K) (u : K) :
    finrank K (End.eigenspace Aᵀ.mulVecLin u) =
      finrank K (End.eigenspace A.mulVecLin u) := by
  classical
  have ht := ((A - u • (1 : Matrix ι ι K))ᵀ.mulVecLin).finrank_range_add_finrank_ker
  have ha := ((A - u • (1 : Matrix ι ι K)).mulVecLin).finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, rank_transpose, transpose_sub, transpose_smul, transpose_one] at ht
  rw [finrank_range_mulVecLin] at ha
  have he := Nat.add_left_cancel (ht.trans ha.symm)
  have hlin (B : Matrix ι ι K) :
      (B - u • (1 : Matrix ι ι K)).mulVecLin = B.mulVecLin - u • 1 := by
    ext x i
    simp
  rw [hlin, hlin] at he
  rw [End.eigenspace_def, End.eigenspace_def]
  exact he

/-- Under the inequalities `Certificate n μ k P`, the eigenspace at `μ²` of the transpose of the
product of the two five-diagonal matrices, on complex vectors, has dimension at most one. -/
theorem Certificate.finrank_complex_transpose_le_one {n : ℕ} {k : ℤ} {μ : ℝ} {P : Bool → Rows}
    (c : Certificate n μ k P) :
    finrank ℂ (End.eigenspace
      ((LinearMap.toMatrix' (operator n (P true) * operator n (P false))).map (↑))ᵀ.mulVecLin
        ((μ ^ 2 : ℝ) : ℂ)) ≤ 1 := by
  rw [finrank_eigenspace_transpose]
  refine (finrank_eigenspace_ofReal_le _ _).trans ?_
  rw [LinearMap.mulVecLin_toMatrix']
  exact c.finrank_eigenspace_le_one

end ManyBody.Pentadiagonal
