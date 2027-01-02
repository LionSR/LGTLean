/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FieldResponse

/-!
# A variational principle with symmetry constraints

Let `M` be a real symmetric matrix. For a nonzero invariant subspace,
the best upper bound on the Rayleigh quotient is attained by an
eigenvector of `M` in that subspace. This remains true if one only assumes
that the admissible vectors are closed under `f ↦ M f - t f` for each
scalar `t`. Apply such factors to eliminate all but one eigenvalue,
keeping the whole eigenspace at that value.

The proof uses the real coefficient formulas of
`LGTLean.Net.SimpleTopEigenvalue`. It belongs in QICLean with those formulas.
-/

open Matrix Finset

noncomputable section

namespace LGT.FieldResponse

variable {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    {P : (X → ℝ) → Prop}

private theorem coeff_shift (hM : M.IsHermitian) (f : X → ℝ) (t : ℝ) (i : X) :
    hM.realCoefficient (M *ᵥ f - t • f) i =
      (hM.eigenvalues i - t) * hM.realCoefficient f i := by
  have ht : Mᵀ = M := by
    ext x y
    simpa only [star_trivial, transpose_apply] using hM.apply x y
  change hM.eigenfunction i ⬝ᵥ (M *ᵥ f - t • f) =
    (hM.eigenvalues i - t) * (hM.eigenfunction i ⬝ᵥ f)
  rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, ht, hM.mulVec_eigenfunction,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_mul]

private theorem eq_zero_of_coeff_zero (hM : M.IsHermitian)
    {f : X → ℝ} (h : ∀ i, hM.realCoefficient f i = 0) : f = 0 :=
  funext fun x ↦ by rw [hM.eq_sum_realCoefficient f x]; simp [h]

/-- Every eigenvalue with a nonzero coefficient in an admissible vector has
an admissible eigenvector. The index `i` specifies the eigenvalue only. -/
theorem exists_eigenvector_on (hM : M.IsHermitian)
    (hP : ∀ f, P f → ∀ t : ℝ, P (M *ᵥ f - t • f)) {f : X → ℝ} (hf : P f)
    {i : X} (hi : hM.realCoefficient f i ≠ 0) :
    ∃ g, P g ∧ g ≠ 0 ∧ M *ᵥ g = hM.eigenvalues i • g := by
  have aux (S : Finset X) : ∃ g, P g ∧ hM.realCoefficient g i ≠ 0 ∧
      ∀ k ∈ S, hM.eigenvalues k ≠ hM.eigenvalues i → hM.realCoefficient g k = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, hf, hi, by simp⟩
    | @insert j S _ ih =>
      obtain ⟨g, hg, hg0, hk⟩ := ih
      by_cases hj : hM.eigenvalues j = hM.eigenvalues i
      · refine ⟨g, hg, hg0, fun k h hki ↦ ?_⟩
        rcases mem_insert.mp h with rfl | h
        · exact (hki hj).elim
        · exact hk k h hki
      refine ⟨_, hP g hg (hM.eigenvalues j), ?_, fun k h hki ↦ ?_⟩
      · rw [coeff_shift]
        exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hj)) hg0
      · rw [coeff_shift]
        rcases mem_insert.mp h with rfl | h
        · rw [sub_self, zero_mul]
        · rw [hk k h hki, mul_zero]
  obtain ⟨g, hg, hg0, hk⟩ := aux univ
  refine ⟨g, hg, fun h ↦ hg0 (by simp [h, Matrix.IsHermitian.realCoefficient]), ?_⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_coeff_zero hM
  intro k
  rw [coeff_shift]
  by_cases he : hM.eigenvalues k = hM.eigenvalues i
  · rw [he, sub_self, zero_mul]
  · rw [hk k (mem_univ _) he, mul_zero]

omit [DecidableEq X] in
/-- The best quadratic form bound with the constraint `P` is attained.
In particular one can impose several commuting symmetries at once. -/
theorem exists_max_on (hM : M.IsHermitian) (hP : ∀ f, P f → ∀ t : ℝ, P (M *ᵥ f - t • f))
    {f : X → ℝ} (hf : P f) (hn : f ≠ 0) :
    ∃ (v : ℝ) (g : X → ℝ), P g ∧ g ≠ 0 ∧ M *ᵥ g = v • g ∧
      ∀ u, P u → form M u ≤ v * ∑ x, u x ^ 2 := by
  classical
  let S := univ.filter (fun i ↦ ∃ g, P g ∧ hM.realCoefficient g i ≠ 0)
  have he (i : X) : i ∈ S ↔ ∃ g, P g ∧ hM.realCoefficient g i ≠ 0 := by simp [S]
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, hM.realCoefficient f i ≠ 0 := by
      by_contra! h
      exact hn (eq_zero_of_coeff_zero hM h)
    exact ⟨i, (he i).mpr ⟨f, hf, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image S hM.eigenvalues hs
  obtain ⟨g, hg, hg0⟩ := (he i).mp hi
  obtain ⟨w, hw, hw0, hev⟩ := exists_eigenvector_on hM hP hg hg0
  refine ⟨_, w, hw, hw0, hev, fun u hu ↦ ?_⟩
  rw [form, hM.sum_mul_mulVec, hM.sum_sq, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  by_cases hk : hM.realCoefficient u k = 0
  · simp [hk]
  · exact mul_le_mul_of_nonneg_right (hmax _ ((he k).mpr ⟨u, hu, hk⟩)) (sq_nonneg _)

omit [DecidableEq X] in
/-- A bound on the form gives a bound on the eigenvalue. -/
theorem le_of_form_le {f : X → ℝ} {v u : ℝ} (hn : f ≠ 0) (he : M *ᵥ f = v • f)
    (hu : form M f ≤ u * ∑ x, f x ^ 2) : v ≤ u := by
  have hp : 0 < ∑ x, f x ^ 2 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_ne_zero hx⟩
  have ht : form M f = v * ∑ x, f x ^ 2 := by
    rw [form, he, mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
  exact le_of_mul_le_mul_right (ht ▸ hu) hp

end LGT.FieldResponse
