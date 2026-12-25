/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpinFlipSum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spin states given by a determinant that is linear in the spins

For two families `u i`, `v j` of functions on the sites, with `i` and `j` in the same finite set
`I`, the function
```
Φ(σ) = det ( Σ_a s_a(σ) u_i(a) v_j(a) )_{i j} ,   s_a(σ) = ±1 the spin at a ,
```
is an eigenvector of the sum of the spin flips with the eigenvalue `n - 2 |I|`
(`ManyBody.flipSum_detState`): the determinant is linear in every `s_a`, because the matrix that
multiplies `s_a` has rank one, and homogeneous of degree `|I|`, so this is the identity of Euler.
If `Σ_a u_i(a) v_j(a) = 0` for all `i, j`, then `Φ` vanishes on the configurations with fewer than
`|I|` spins up and on those with fewer than `|I|` spins down
(`ManyBody.card_le_of_detState_ne_zero`).

Like `LGTLean/Net/SpinFlipSum.lean` this belongs in QICLean; it is used for the quantum link model.

## Main definitions

* `ManyBody.detState`.

## Main results

* `ManyBody.det_add_vecMulVec` — the determinant of a perturbation of rank one, for any matrix.
* `ManyBody.flipSum_detState`, `ManyBody.detState_eq`, `ManyBody.card_le_of_detState_ne_zero`.
-/

open Finset Matrix

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The determinant of a perturbation of rank one**, for a matrix that need not be invertible. -/
theorem det_add_vecMulVec {R : Type*} [CommRing R] (L : Matrix I I R) (x y : I → R) :
    (L + vecMulVec x y).det = L.det + ∑ i, x i * (L.updateRow i y).det := by
  -- add the perturbation row by row
  have h (s : Finset I) : (Matrix.of fun i j ↦ L i j + if i ∈ s then x i * y j else 0).det =
      L.det + ∑ i ∈ s, x i * (L.updateRow i y).det := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [notMem_empty, ite_false, add_zero, sum_empty]
      rfl
    | insert k s hk ih =>
      set A : Matrix I I R := Matrix.of fun i j ↦ L i j + if i ∈ s then x i * y j else 0 with hA
      have h1 : (Matrix.of fun i j ↦ L i j + if i ∈ insert k s then x i * y j else 0) =
          A.updateRow k (L k + x k • y) := by
        ext i j
        by_cases hi : i = k
        · subst hi
          simp
        · simp [hA, hi]
      have h2 : A.updateRow k (L k) = A := by
        ext i j
        by_cases hi : i = k
        · subst hi
          simp [hA, hk]
        · simp [updateRow_ne hi]
      have h3 : (A.updateRow k y).det = (L.updateRow k y).det := by
        refine det_eq_of_forall_row_eq_smul_add_const (fun i ↦ if i ∈ s then x i else 0) k
          (by simp [hk]) fun i j ↦ ?_
        by_cases hi : i = k
        · subst hi
          simp [hk]
        · by_cases his : i ∈ s <;> simp [updateRow_ne hi, hA, his]
      rw [h1, det_updateRow_add, det_updateRow_smul, h2, h3, ih, sum_insert hk]
      ring
  have h1 := h univ
  simp only [mem_univ, ite_true] at h1
  exact h1

variable {A : Type*} [DecidableEq A]

/-- The value `±1` of the spin at a site. -/
def spin (σ : Finset A) (a : A) : ℂ :=
  if a ∈ σ then 1 else -1

theorem spin_symmDiff (σ : Finset A) (a b : A) :
    spin (symmDiff σ {a}) b = spin σ b + if b = a then -2 * spin σ a else 0 := by
  by_cases hb : b = a
  · subst hb
    by_cases h : b ∈ σ <;> simp [spin, mem_symmDiff, h] <;> norm_num
  · simp [spin, mem_symmDiff, hb]

variable [Fintype A]

/-- **The determinant state** `Φ(σ) = det (Σ_a s_a(σ) u_i(a) v_j(a))`. -/
def detState (u v : I → A → ℂ) (σ : Finset A) : ℂ :=
  (Matrix.of fun i j ↦ ∑ a, spin σ a * (u i a * v j a)).det

/-- **The determinant state is an eigenvector of the sum of the spin flips** with the eigenvalue
`n - 2 |I|`. -/
theorem flipSum_detState (u v : I → A → ℂ) :
    flipSum (detState u v) = ((Fintype.card A : ℂ) - 2 * Fintype.card I) • detState u v := by
  funext σ
  set L : Matrix I I ℂ := Matrix.of fun i j ↦ ∑ a, spin σ a * (u i a * v j a) with hL
  have h1 (a : A) : detState u v (symmDiff σ {a}) =
      L.det + ∑ i, (-2 * spin σ a * u i a) * (L.updateRow i fun j ↦ v j a).det := by
    rw [← det_add_vecMulVec, detState]
    congr 1
    ext i j
    simp only [of_apply, spin_symmDiff, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true, hL, Matrix.add_apply, vecMulVec_apply]
    ring
  have h2 (i : I) : ∑ a, (spin σ a * u i a) * (L.updateRow i fun j ↦ v j a).det = L.det := by
    have h3 := (detRowAlternating (R := ℂ) (n := I)).toMultilinearMap.map_update_sum univ i
      (fun a ↦ (spin σ a * u i a) • fun j ↦ v j a) L
    have h4 : (∑ a, (spin σ a * u i a) • fun j ↦ v j a) = L i := by
      funext j
      simp [hL, Finset.sum_apply, mul_assoc]
    rw [h4] at h3
    have h5 : (L.updateRow i (L i)).det = L.det := by rw [updateRow_eq_self]
    refine Eq.trans ?_ (h3.symm.trans h5)
    refine sum_congr rfl fun a _ ↦ ?_
    exact (det_updateRow_smul L i (spin σ a * u i a) fun j ↦ v j a).symm
  rw [flipSum_apply, sum_congr rfl fun a _ ↦ h1 a, sum_add_distrib, sum_const, sum_comm]
  have h5 (i : I) : ∑ a, -2 * spin σ a * u i a * (L.updateRow i fun j ↦ v j a).det =
      -2 * L.det := by
    rw [← h2 i, mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [sum_congr rfl fun i _ ↦ h5 i, sum_const, Pi.smul_apply, card_univ, card_univ, detState]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

/-- **The determinant state in terms of the spins that point up**, if the two families are
orthogonal. -/
theorem detState_eq {u v : I → A → ℂ} (h : ∀ i j, ∑ a, u i a * v j a = 0) (σ : Finset A) :
    detState u v σ = 2 ^ Fintype.card I * (Matrix.of fun i j ↦ ∑ a ∈ σ, u i a * v j a).det := by
  rw [← det_smul, detState]
  congr 1
  ext i j
  have h1 (a : A) : spin σ a * (u i a * v j a) =
      2 * (if a ∈ σ then u i a * v j a else 0) - u i a * v j a := by
    by_cases ha : a ∈ σ
    · simp [spin, ha]
      ring
    · simp [spin, ha]
  simp only [of_apply, h1, sum_sub_distrib, h, sub_zero, ← mul_sum, Matrix.smul_apply, smul_eq_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

omit [DecidableEq A] [Fintype A] in
private theorem card_le_of_det_ne_zero {u v : I → A → ℂ} {σ : Finset A}
    (h : (Matrix.of fun i j ↦ ∑ a ∈ σ, u i a * v j a).det ≠ 0) : Fintype.card I ≤ #σ := by
  have h1 : (Matrix.of fun i j ↦ ∑ a ∈ σ, u i a * v j a) =
      (Matrix.of fun (i : I) (a : σ) ↦ u i a) * (Matrix.of fun (a : σ) (j : I) ↦ v j a) := by
    ext i j
    rw [Matrix.mul_apply, of_apply]
    exact (sum_coe_sort σ fun a ↦ u i a * v j a).symm
  have h2 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  rw [h1] at h2
  have h3 := (rank_mul_le_left (Matrix.of fun (i : I) (a : σ) ↦ u i a)
    (Matrix.of fun (a : σ) (j : I) ↦ v j a)).trans (rank_le_card_width _)
  rwa [h2, Fintype.card_coe] at h3

/-- **The support of the determinant state**: at least `|I|` spins point up and at least `|I|`
down, if the two families are orthogonal. -/
theorem card_le_of_detState_ne_zero {u v : I → A → ℂ} (h : ∀ i j, ∑ a, u i a * v j a = 0)
    {σ : Finset A} (hσ : detState u v σ ≠ 0) :
    Fintype.card I ≤ #σ ∧ Fintype.card I ≤ #σᶜ := by
  rw [detState_eq h] at hσ
  have h1 := right_ne_zero_of_mul hσ
  refine ⟨card_le_of_det_ne_zero h1, card_le_of_det_ne_zero (u := u) (v := v) fun h2 ↦ h1 ?_⟩
  have h3 : (Matrix.of fun i j ↦ ∑ a ∈ σ, u i a * v j a) =
      -Matrix.of fun i j ↦ ∑ a ∈ σᶜ, u i a * v j a := by
    ext i j
    rw [Matrix.neg_apply, of_apply, of_apply, eq_neg_iff_add_eq_zero, sum_add_sum_compl, h]
  rw [h3, det_neg, h2, mul_zero]

/-- The determinant state vanishes on a configuration if a combination of the rows does. -/
theorem detState_eq_zero_of_row {u v : I → A → ℂ} {σ : Finset A} {w : I → ℂ} (hw : w ≠ 0)
    (h : ∀ j, ∑ a, spin σ a * ((∑ i, w i * u i a) * v j a) = 0) : detState u v σ = 0 := by
  refine exists_vecMul_eq_zero_iff.mp ⟨w, hw, funext fun j ↦ ?_⟩
  rw [Pi.zero_apply, ← h j]
  simp only [vecMul, dotProduct, of_apply, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun i _ ↦ by ring

omit [DecidableEq A] in
/-- The determinant state is symmetric in the two families. -/
theorem detState_comm [DecidableEq A] (u v : I → A → ℂ) : detState u v = detState v u := by
  funext σ
  rw [detState, detState, ← det_transpose]
  congr 1
  ext i j
  simp only [transpose_apply, of_apply, mul_comm (u j _)]

/-- **Two families with sum zero.** Let `u` and `v` be orthogonal families indexed by `P`, each with
sum zero, and take the determinant state of the families without the member `p₀`. It vanishes on
every configuration that is constant on the support of a member of `u`, `p₀` included. -/
theorem detState_eq_zero_of_const {P : Type*} [Fintype P] [DecidableEq P] [Nontrivial P]
    {u v : P → A → ℂ} (hu : ∀ a, ∑ p, u p a = 0) (h : ∀ p q, ∑ a, u p a * v q a = 0) (p₀ p : P)
    {σ : Finset A} {t : ℂ} (hσ : ∀ a, u p a ≠ 0 → spin σ a = t) :
    detState (fun i : {p // p ≠ p₀} ↦ u i.val) (fun i : {p // p ≠ p₀} ↦ v i.val) σ = 0 := by
  have h1 (q : P) : ∑ a, spin σ a * (u p a * v q a) = 0 := by
    rw [← mul_zero t, ← h p q, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : u p a = 0
    · simp [ha]
    · rw [hσ a ha]
  by_cases hp : p = p₀
  · subst hp
    obtain ⟨q, hq⟩ := exists_ne p
    refine detState_eq_zero_of_row (w := 1) (fun h ↦ one_ne_zero (congrFun h ⟨q, hq⟩)) fun j ↦ ?_
    have h2 (a : A) : ∑ i : {q // q ≠ p}, (1 : {q // q ≠ p} → ℂ) i * u i.val a = -u p a := by
      have h3 := Fintype.sum_eq_add_sum_subtype_ne (fun q ↦ u q a) p
      rw [hu a] at h3
      simp only [Pi.one_apply, one_mul]
      linear_combination -h3
    simp only [h2, neg_mul, mul_neg, sum_neg_distrib, h1, neg_zero]
  · refine detState_eq_zero_of_row (w := Pi.single ⟨p, hp⟩ 1) (by simp) fun j ↦ ?_
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, h1]

end ManyBody

end
