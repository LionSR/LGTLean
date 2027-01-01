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
# Complex eigenvectors in the column convention

The coupled equations use a real matrix acting on the values of a sequence.
The corresponding statement for its transpose over the complex numbers
is convenient for actions given on a basis of kets.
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

/-- Extending scalars to the complex numbers, then taking the eigenspace
at the same real eigenvalue, gives at most the original dimension. -/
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

/-- The transpose has the same geometric multiplicities. -/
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

/-- Complex form of the criterion for the transpose of the product. -/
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
