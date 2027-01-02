/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.Jacobi
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Eigenvalues of a Jacobi matrix in decreasing order

For a path of real symmetric matrices, the ordered eigenvalues are continuous.
For a Jacobi matrix, one nonzero off-diagonal suffices at each step of the
three-term recurrence to determine the eigenvector from its first coordinate.
This proves simplicity when all the successive couplings are nonzero.

The application to the missing-label problem of arXiv:2407.19181v2,
lines 687–691, also needs the endpoint of the path, where the symmetric
matrix becomes diagonal. Its
spectrum there is read off in the order in which the diagonal is written.
-/

open Matrix Finset Filter Topology

noncomputable section

namespace ManyBody.ThreeTerm

variable {n : ℕ}

section Symmetric

variable {A : Matrix (Fin n) (Fin n) ℝ}

/-- The ordered eigenvalues with the indices of the matrix. -/
def ordered (hA : A.IsHermitian) (i : Fin n) : ℝ :=
  hA.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm i)

theorem ordered_antitone (hA : A.IsHermitian) : Antitone (ordered hA) :=
  fun _ _ h ↦ hA.eigenvalues₀_antitone h

private theorem complexify (hA : A.IsHermitian) :
    (A.map Complex.ofRealHom).IsHermitian :=
  hA.map _ (by intro x; simp)

private theorem complexify_values (hA : A.IsHermitian) :
    (complexify hA).eigenvalues₀ = hA.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← (complexify hA).sort_roots_charpoly_eq_eigenvalues₀,
    ← hA.sort_roots_charpoly_eq_eigenvalues₀, charpoly_map,
    hA.splits_charpoly.roots_map_of_injective (i := Complex.ofRealHom)
      Complex.ofReal_injective, Multiset.map_map]
  rfl

theorem continuous_ordered {α : Type*} [TopologicalSpace α]
    {M : α → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ s, (M s).IsHermitian)
    (hc : Continuous M) (i : Fin n) : Continuous fun s ↦ ordered (hM s) i := by
  have hc' : Continuous (fun s ↦ (M s).map Complex.ofRealHom) :=
    continuous_matrix fun j k ↦ Complex.continuous_ofReal.comp (hc.matrix_elem j k)
  apply continuous_iff_continuousAt.mpr
  intro s
  simp only [ContinuousAt, ordered, ← complexify_values]
  exact IsHermitian.eigenvalues₀_tendsto (fun u ↦ complexify (hM u)) (complexify (hM s))
      hc'.continuousAt (Fin.cast (Fintype.card_fin _).symm i)

theorem ordered_diagonal {d : Fin n → ℝ} (hd : Antitone d) :
    ordered (isHermitian_diagonal d) = d := by
  have he : (diagonal d).charpoly.roots = univ.val.map d := by
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [← List.ofFn_inj]
  unfold ordered
  rw [← List.ofFn_congr (Fintype.card_fin n),
    ← (isHermitian_diagonal d).sort_roots_charpoly_eq_eigenvalues₀, he,
    Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≥ ·) hd.sortedGE_ofFn.pairwise

private def position (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem position_val (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvalues (position n i) = ordered hA i := by
  simp [IsHermitian.eigenvalues, position, ordered]

theorem ordered_eigen (hA : A.IsHermitian) (i : Fin n) :
    ∃ v : Fin n → ℝ, A *ᵥ v = ordered hA i • v ∧ v ≠ 0 := by
  rw [← position_val]
  exact ⟨_, hA.mulVec_eigenvectorBasis _, (WithLp.ofLp_eq_zero 2).ne.mpr
    (hA.eigenvectorBasis.orthonormal.ne_zero _)⟩

end Symmetric

variable {l d r : ℕ → ℝ}

theorem tri_symm (n : ℕ) (c d : ℕ → ℝ) : (tri n c d c).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, tri_transpose]

theorem ordered_strictAnti (hA : (tri n l d r).IsHermitian) (hr : ∀ i < n, r i ≠ 0) :
    StrictAnti (ordered hA) := by
  intro i j hij
  refine lt_of_le_of_ne (ordered_antitone hA hij.le) ?_
  rw [← position_val, ← position_val]
  intro e
  apply hij.ne
  apply (position (n + 1)).injective
  let u := position (n + 1) i
  let v := position (n + 1) j
  have hu := hA.mulVec_eigenvectorBasis u
  have hv := hA.mulVec_eigenvectorBasis v
  rw [show hA.eigenvalues v = hA.eigenvalues u from e] at hv
  have hn := first_ne_zero hr hv ((WithLp.ofLp_eq_zero 2).ne.mpr
    (hA.eigenvectorBasis.orthonormal.ne_zero _))
  refine hA.eigenvectorBasis.orthonormal.linearIndependent.eq_of_smul_apply_eq_smul_apply
    _ (hA.eigenvectorBasis u 0) u v hn ?_
  ext k
  change hA.eigenvectorBasis v 0 * hA.eigenvectorBasis u k =
    hA.eigenvectorBasis u 0 * hA.eigenvectorBasis v k
  rw [solution_eq hr hu k, solution_eq hr hv k]
  ring

end ManyBody.ThreeTerm
