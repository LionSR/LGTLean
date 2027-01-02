/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A maximum principle in an arbitrary basis

The matrix need not be Hermitian in the coordinate inner product.
A single positive supersolution suffices for the comparison argument.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x y : ι → ℝ}

/-- An irreducible matrix with nonpositive off-diagonal entries. -/
structure ConnectedZ {ι : Type*} (A : Matrix ι ι ℝ) : Prop where
  off : ∀ i j, i ≠ j → A i j ≤ 0
  connected : ∀ Z : Set ι, Z.Nonempty →
    (∀ i ∈ Z, ∀ j, A i j < 0 → j ∈ Z) → Z = Set.univ

omit [Fintype ι] in
theorem ConnectedZ.term_nonpos (h : ConnectedZ A) (hx : 0 ≤ x) {i : ι}
    (hi : x i = 0) (j : ι) : A i j * x j ≤ 0 := by
  by_cases he : i = j
  · rw [← he, hi, mul_zero]
  · exact mul_nonpos_of_nonpos_of_nonneg (h.off i j he) (hx j)

/-- A nonnegative supersolution at the zeros is either strictly positive
or identically zero. This form also applies to nonnegative eigenvectors. -/
theorem ConnectedZ.strong (h : ConnectedZ A) (hx : 0 ≤ x) (hne : x ≠ 0)
    (hz : ∀ i, x i = 0 → 0 ≤ (A *ᵥ x) i) : ∀ i, 0 < x i := by
  intro i
  refine lt_of_le_of_ne (hx i) fun hi ↦ hne ?_
  have he : {j | x j = 0} = Set.univ := by
    refine h.connected _ ⟨i, hi.symm⟩ ?_
    intro j hj k hjk
    have h₁ : ∑ l, A j l * x l = 0 :=
      le_antisymm (sum_nonpos fun l _ ↦ h.term_nonpos hx hj l) (hz j hj)
    have h₂ := (sum_eq_zero_iff_of_nonpos fun l _ ↦ h.term_nonpos hx hj l).mp h₁ k
      (mem_univ k)
    exact (mul_eq_zero.mp h₂).resolve_left hjk.ne
  ext j
  exact (show j ∈ {k | x k = 0} by rw [he]; exact Set.mem_univ j)

/-- Scale by a positive test vector and compare at a minimum of the ratios. -/
theorem ConnectedZ.maximum [Nonempty ι] (h : ConnectedZ A)
    (hy : ∀ i, 0 < y i) (hAy : ∀ i, 0 < (A *ᵥ y) i) (hx : 0 ≤ A *ᵥ x) : 0 ≤ x := by
  obtain ⟨i, hi⟩ := Finite.exists_min fun j ↦ x j / y j
  let r := x i / y i
  have hz : 0 ≤ x - r • y := fun j ↦ sub_nonneg.mpr ((le_div_iff₀ (hy j)).mp (hi j))
  have he : (x - r • y) i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (x i) (hy i).ne').symm
  have ha : (A *ᵥ (x - r • y)) i ≤ 0 :=
    sum_nonpos fun j _ ↦ h.term_nonpos hz he j
  rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left ((hx i).trans (sub_nonpos.mp ha)) (hAy i)
  exact (smul_nonneg hr (fun j ↦ (hy j).le : 0 ≤ y)).trans (sub_nonneg.mp hz)

theorem connectedZ_fin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : ∀ i j, i ≠ j → M i j ≤ 0)
    (h₂ : ∀ i j : Fin n, i.val + 1 = j.val ∨ j.val + 1 = i.val → M i j < 0) :
    ConnectedZ M := by
  refine ⟨h₁, fun Z ⟨i, hi⟩ hZ ↦ Set.eq_univ_of_forall fun j ↦ ?_⟩
  suffices h : ∀ m : ℕ, ∀ k : Fin n, k.val ≤ i.val + m → i.val ≤ k.val + m → k ∈ Z by
    exact h n j (by omega) (by omega)
  intro m
  induction m with
  | zero =>
    intro k hk hk'
    rwa [show k = i by omega]
  | succ m ih =>
    intro k hk hk'
    rcases lt_trichotomy k i with hl | he | hr
    · let u : Fin n := ⟨k.val + 1, by omega⟩
      exact hZ u (ih u (by dsimp [u]; omega) (by dsimp [u]; omega)) k (h₂ u k (Or.inr rfl))
    · rwa [he]
    · let u : Fin n := ⟨k.val - 1, by omega⟩
      exact hZ u (ih u (by dsimp [u]; omega) (by dsimp [u]; omega)) k
        (h₂ u k (Or.inl (by dsimp [u]; omega)))

end ManyBody.InversePositive

end
