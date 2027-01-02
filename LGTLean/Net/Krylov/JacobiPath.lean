/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.JacobiSpectrum

/-!
# Continuous eigenbases of tridiagonal matrices up to a triangular limit

Let `tri n l d r` be the real tridiagonal matrix of order `n + 1` with diagonal `d`, subdiagonal `l`
and superdiagonal `r`. If `l i < 0` and `r i < 0` for `i < n`, a positive diagonal similarity makes
the matrix symmetric, with both off-diagonals equal to `coupling l r i = -√(l i * r i)`. Hence its
eigenvalues are real and simple; they are `levels n l d r`, in decreasing order.

When the subdiagonal tends to zero the similarity becomes singular, but the numbers `levels` depend
continuously on `l`, `d`, `r`, and so do the solutions of the three-term recurrence as long as no
`r i`, `i < n`, vanishes. The matrix `frame l d r a` has as its `j`th column the solution of the
recurrence at the `j`th level, multiplied by `a j`; its first row is therefore `a`. It is continuous
in the parameters, and for negative off-diagonals and `a j ≠ 0` it is an invertible matrix of
eigenvectors.

The application is to the matrix of a cubic operator in the signed Pascal basis for the
missing-label problem of arXiv:2407.19181v2, lines 687–691.

## Main definitions

* `ManyBody.ThreeTerm.levels`: the eigenvalues of the symmetrized matrix.
* `ManyBody.ThreeTerm.frame`: the eigenvectors with prescribed first row.

## Main results

* `ManyBody.ThreeTerm.continuous_levels`, `ManyBody.ThreeTerm.continuous_frame`: continuity.
* `ManyBody.ThreeTerm.frame_eigen`, `ManyBody.ThreeTerm.frame_isUnit`: the columns of `frame` are an
  eigenbasis.
* `ManyBody.ThreeTerm.frame_eq`: an eigenbasis for `levels` is determined by its first row.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.ThreeTerm

variable {n : ℕ} {l d r : ℕ → ℝ} {a : Fin (n + 1) → ℝ}

/-- The common off-diagonal entry `-√(l i * r i)` of the symmetrized tridiagonal matrix. -/
def coupling (l r : ℕ → ℝ) (i : ℕ) : ℝ := -Real.sqrt (l i * r i)

/-- The eigenvalues, in decreasing order, of the symmetric tridiagonal matrix with diagonal `d` and
off-diagonal entries `-√(l i * r i)`. For negative `l` and `r` these are the eigenvalues of
`tri n l d r`. -/
def levels (n : ℕ) (l d r : ℕ → ℝ) : Fin (n + 1) → ℝ :=
  ordered (tri_symm n (coupling l r) d)

/-- The matrix whose `j`th column is `a j` times the solution of the three-term recurrence at the
`j`th level. -/
def frame (l d r : ℕ → ℝ) (a : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  .of fun i j ↦ solution l d r (levels n l d r j) i * a j

/-- The first row of `frame l d r a` is `a`. -/
theorem frame_zero (j : Fin (n + 1)) : frame l d r a 0 j = a j := by
  simp [frame, solution]

/-- If `l = 0` and the diagonal is decreasing, the levels are the diagonal entries. -/
theorem levels_zero (hl : ∀ i, l i = 0) (hd : Antitone fun i : Fin (n + 1) ↦ d i) :
    levels n l d r = fun i : Fin (n + 1) ↦ d i := by
  have he : tri n (coupling l r) d (coupling l r) =
      diagonal (fun i : Fin (n + 1) ↦ d i) := by
    ext i j
    simp [tri, coupling, hl, diagonal_apply]
  unfold levels
  have h {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      (ha : A.IsHermitian) (hb : B.IsHermitian) (he : A = B) : ordered ha = ordered hb := by
    subst B
    rfl
  exact (h _ _ he).trans (ordered_diagonal hd)

section Continuity

variable {α : Type*} [TopologicalSpace α] {l d r : α → ℕ → ℝ}
  (hl : ∀ i, Continuous fun s ↦ l s i) (hd : ∀ i, Continuous fun s ↦ d s i)
  (hr : ∀ i, Continuous fun s ↦ r s i)

include hl hd hr

/-- The levels depend continuously on the entries of the matrix. -/
theorem continuous_levels (j : Fin (n + 1)) :
    Continuous fun s ↦ levels n (l s) (d s) (r s) j := by
  refine continuous_ordered (fun s ↦ tri_symm n (coupling (l s) (r s)) (d s)) ?_ j
  apply continuous_matrix
  intro i k
  simp only [tri, of_apply, coupling]
  split_ifs <;> fun_prop (disch := assumption)

/-- If no `r i`, `i < n`, vanishes, the matrix `frame` depends continuously on the entries of the
matrix. -/
theorem continuous_frame (hn : ∀ s i, i < n → r s i ≠ 0) :
    Continuous fun s ↦ frame (l s) (d s) (r s) a := by
  apply continuous_matrix
  intro i j
  exact (continuous_solution hl hd hr hn (continuous_levels hl hd hr j)
    (Nat.le_of_lt_succ i.isLt)).mul continuous_const

end Continuity

section Columns

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X V : Matrix ι ι ℝ} {x : ι → ℝ}

/-- `X * V = V * diagonal x` says that the `j`th column of `V` is an eigenvector of `X` at `x j`,
or zero. -/
theorem eigen_columns :
    X * V = V * diagonal x ↔ ∀ j, X *ᵥ V.col j = x j • V.col j := by
  simp only [← Matrix.ext_iff, mul_diagonal]
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul,
    col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm (x _)]
  exact forall_comm

/-- A square matrix whose columns are nonzero eigenvectors at distinct eigenvalues is invertible. -/
theorem eigen_isUnit (hx : Function.Injective x) (hV : X * V = V * diagonal x)
    (hn : ∀ j, V.col j ≠ 0) : IsUnit V := by
  apply linearIndependent_col_iff_isUnit.mp
  apply Module.End.eigenvectors_linearIndependent' X.toLin' x hx
  intro j
  exact ⟨Module.End.mem_eigenspace_iff.mpr ((eigen_columns.mp hV) j), hn j⟩

end Columns

/-- If no `r i`, `i < n`, vanishes and the columns of `V` satisfy the eigenvalue equations at the
levels, then `V` is the matrix `frame` with the same first row. -/
theorem frame_eq (hr : ∀ i < n, r i ≠ 0)
    {V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hv : tri n l d r * V = V * diagonal (levels n l d r))
    (ha : ∀ j, V 0 j = a j) : frame l d r a = V := by
  ext i j
  rw [frame, of_apply, ← ha]
  exact (solution_eq hr (eigen_columns.mp hv j) i).symm

section Negative

variable (hl : ∀ i < n, l i < 0) (hr : ∀ i < n, r i < 0)

include hl hr

theorem coupling_ne_zero (i : ℕ) (hi : i < n) : coupling l r i ≠ 0 :=
  neg_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (hl i hi) (hr i hi))).ne'

/-- For negative off-diagonals the levels are strictly decreasing. -/
theorem levels_strictAnti : StrictAnti (levels n l d r) :=
  ordered_strictAnti (tri_symm _ _ _) (coupling_ne_zero hl hr)

private theorem symmetrize :
    ∃ b : ℕ → ℝ, b 0 = 1 ∧ tri n l d r * diagonal (fun i : Fin (n + 1) ↦ b i) =
      diagonal (fun i : Fin (n + 1) ↦ b i) * tri n (coupling l r) d (coupling l r) := by
  let c := coupling l r
  let b := fun i ↦ ∏ k ∈ range i, c k / r k
  have step (i : ℕ) : b (i + 1) = b i * (c i / r i) := prod_range_succ _ i
  have hu (i : ℕ) (hi : i < n) : r i * b (i + 1) = b i * c i := by
    rw [step, mul_left_comm, mul_div_cancel₀ _ (hr i hi).ne]
  have hl' (i : ℕ) (hi : i < n) : l i * b i = b (i + 1) * c i := by
    have hc : c i ^ 2 = l i * r i := by
      rw [show c i = -Real.sqrt (l i * r i) from rfl, neg_sq, Real.sq_sqrt]
      exact (mul_pos_of_neg_of_neg (hl i hi) (hr i hi)).le
    rw [step, mul_assoc, div_mul_eq_mul_div, ← sq, hc, mul_div_cancel_right₀ _ (hr i hi).ne,
      mul_comm]
  refine ⟨b, by simp [b], ?_⟩
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [tri, of_apply, add_mul, mul_add, ite_mul, mul_ite, mul_zero, zero_mul]
  congr 1
  · congr 1
    · split
      · rename_i h
        rw [h]
        exact hl' j (by omega)
      · rfl
    · split
      · subst j
        exact mul_comm _ _
      · rfl
  · split
    · rename_i h
      rw [h]
      exact hu i (by omega)
    · rfl

/-- For negative off-diagonals the columns of `frame l d r a` satisfy the eigenvalue equations of
`tri n l d r` at the levels. -/
theorem frame_eigen :
    tri n l d r * frame l d r a = frame l d r a * diagonal (levels n l d r) := by
  obtain ⟨b, hb, he⟩ := symmetrize (d := d) hl hr
  apply eigen_columns.mpr
  intro j
  obtain ⟨v, hv, hn⟩ := ordered_eigen (tri_symm n (coupling l r) d) j
  let B := diagonal (fun i : Fin (n + 1) ↦ b i)
  have he' : tri n l d r *ᵥ B *ᵥ v = levels n l d r j • (B *ᵥ v) := by
    rw [mulVec_mulVec, show tri n l d r * B =
      B * tri n (coupling l r) d (coupling l r) from he,
      ← mulVec_mulVec, hv, mulVec_smul]
    rfl
  have hn' : B *ᵥ v ≠ 0 := by
    intro h
    apply first_ne_zero (coupling_ne_zero hl hr) hv hn
    simpa [B, mulVec_diagonal, hb] using congrFun h 0
  have hs := solution_eigen (fun i hi ↦ (hr i hi).ne) he' hn'
  have hc : (frame l d r a).col j =
      a j • fun i : Fin (n + 1) ↦ solution l d r (levels n l d r j) i := by
    ext i
    exact mul_comm _ _
  rw [hc, mulVec_smul, hs, smul_comm]

/-- For negative off-diagonals and a first row without zeros, `frame l d r a` is invertible. -/
theorem frame_isUnit (ha : ∀ j, a j ≠ 0) : IsUnit (frame l d r a) := by
  apply eigen_isUnit (levels_strictAnti hl hr).injective (frame_eigen hl hr)
  intro j h
  exact ha j (by simpa only [col_apply, frame_zero, Pi.zero_apply] using congrFun h 0)

end Negative

end ManyBody.ThreeTerm
