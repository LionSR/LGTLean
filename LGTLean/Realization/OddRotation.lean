/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SpecialOrthogonalGap
import LGTLean.Rep.PairedSign

/-!
# A nonzero vector polynomial on the odd orthogonal group

The polynomial of `Matrix.OddDeterminant`, evaluated on a rotation through a quarter turn
on each of `m` orthogonal planes, has a strictly positive component along the remaining axis.
For each nonzero summand the signs from the reversed pairs cancel the permutation sign.
This supplies the local vector for the screening question of arXiv:1701.06941, §4.2.
-/

open Matrix Equiv Equiv.Perm LGT.RepFunctions

noncomputable section

namespace Matrix.OddDeterminant

variable {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (e : Positions m ≃ n)

private theorem cast_sign_mul {R : Type*} [CommRing R] (s : ℤˣ) :
    ((s : ℤ) : R) * ((s : ℤ) : R) = 1 := by
  rw [← Int.cast_mul]
  change (((s * s : ℤˣ) : ℤ) : R) = 1
  rw [Int.units_mul_self]
  simp

private theorem cast_prod_sign {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (f : ι → ℤˣ) :
    (((∏ i, f i : ℤˣ) : ℤ) : R) = ∏ i, ((f i : ℤ) : R) := by
  change (((Units.coeHom ℤ) (∏ i, f i) : ℤ) : R) = _
  rw [map_prod, Int.cast_prod]
  rfl

/-- A quarter turn in each coordinate plane and the identity on the remaining axis. -/
def quarterTurn (e : Positions m ≃ n) : specialOrthogonalGroup n ℝ :=
  ⟨reindex e e ((diagonal fun i ↦ ((rowSign i : ℤ) : ℝ)).submatrix id (mate m).symm),
    mem_specialOrthogonal_iff_transpose.mpr (by
      constructor
      · rw [transpose_reindex, ← reindex_mul, transpose_submatrix, submatrix_mul_equiv,
          diagonal_transpose, diagonal_mul_diagonal]
        simp [cast_sign_mul]
      · rw [det_reindex_self, det_permute', sign_symm, sign_mate, det_diagonal,
          ← cast_prod_sign, cast_sign_mul])⟩

theorem quarterTurn_apply (i j : Positions m) :
    specialOrthogonalHom n (quarterTurn e) (e i) (e j) =
      if mate m i = j then ((rowSign i : ℤ) : ℂ) else 0 := by
  simp [specialOrthogonalHom_apply, quarterTurn, reindex_apply, diagonal_apply,
    Equiv.eq_symm_apply, apply_ite]
  grind

private theorem contraction_term (σ : Perm n) (h : σ (e (.inl ())) = e (.inl ()))
    (hp : ∀ j : Fin m, specialOrthogonalHom n (quarterTurn e) (σ (e (.inr (j, false))))
      (σ (e (.inr (j, true)))) ≠ 0) :
    ((sign σ : ℤ) : ℂ) * ∏ j : Fin m, specialOrthogonalHom n (quarterTurn e)
      (σ (e (.inr (j, false)))) (σ (e (.inr (j, true)))) = 1 := by
  let τ : Perm (Positions m) := (e.trans σ).trans e.symm
  have he (i : Positions m) : e (τ i) = σ (e i) := e.apply_symm_apply _
  have hτ : τ (.inl ()) = .inl () := e.injective ((he _).trans h)
  have ht (j : Fin m) : τ (.inr (j, true)) = mate m (τ (.inr (j, false))) := by
    have h₁ := hp j
    rw [← he, ← he (.inr (j, true)), quarterTurn_apply] at h₁
    exact (of_not_not fun hne ↦ h₁ (ite_eq_right hne)).symm
  rw [← sign_eq_sign_of_equiv τ σ e he, sign_eq_prod_rowSign τ hτ ht]
  convert cast_sign_mul (R := ℂ) (∏ j : Fin m, rowSign (τ (.inr (j, false)))) using 2
  rw [cast_prod_sign]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [← he, ← he (.inr (j, true)), quarterTurn_apply, ht, ite_eq_left rfl]

/-- At the indicated rotation every nonzero summand in the axial component is one. -/
theorem vector_quarterTurn_pos :
    0 < (vector e (specialOrthogonalHom n (quarterTurn e)) (e (.inl ()))).re := by
  unfold vector pairing
  simp_rw [← smul_eq_mul, sum_detTensor_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_pos' (fun σ _ ↦ ?_) ⟨1, Finset.mem_univ _, ?_⟩
  · rw [Pi.single_apply]
    by_cases h : σ (e (.inl ())) = e (.inl ())
    · rw [ite_eq_left h, one_mul]
      by_cases hp : ∀ j : Fin m, specialOrthogonalHom n (quarterTurn e)
          (σ (e (.inr (j, false)))) (σ (e (.inr (j, true)))) ≠ 0
      · rw [contraction_term e σ h hp]
        simp
      · push Not at hp
        obtain ⟨j, hj⟩ := hp
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
        simp
    · simp [h]
  · simp [quarterTurn_apply]

end Matrix.OddDeterminant
