/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Net.SchriefferWolff.RelativeDiagonal

/-!
# Products and finite families of adjoint monomial operators

A monomial operator maps every vector of a basis to a multiple of a vector of the basis,
`A b_k = a_k b_{σ k}`.

* **Products.** If `(A, B)` and `(A', B')` are adjoint pairs of monomial operators, then so is
  `(A A', B' B)` (`ManyBody.IsAdjointPair.mul`). A hopping term of a lattice model is a product of
  one operator for each end of the link and one for the link.
* **Finite families.** Let `V = Σ_j A_j` be a sum of monomial operators with coefficients `a_j` and
  maps `σ_j`, such that the adjoint of every `A_j` is in the family. Let
  `S(k) = Σ_j |a_j(k)|`. If `Σ_j |a_j(k)| S(σ_j k) ≤ w(k)²`, then `‖V x‖ ≤ ‖w x‖`
  (`ManyBody.norm_toL2_sum_monomial_le`). This is the Schur test for the matrix of `V`. For
  operators whose coefficients grow it is better than the sum of the bounds of the pairs: where `S`
  changes little under the maps `σ_j`, the bound is about the sum `S(k)` of the coefficients at the
  same configuration, while the triangle inequality adds the norms of `a_j x`.

The file states no gauge theory and belongs in QICLean. The statements are not taken from a source.
-/

open Finset LGT
open scoped lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

namespace IsAdjointPair

variable {A B A' B' : Module.End ℂ M} {a a' c c' : κ → ℂ} {σ σ' τ τ' : κ → κ}

/-- **The product of two adjoint pairs of monomial operators is an adjoint pair**, with the factors
of the adjoint in the opposite order. -/
theorem mul (h : IsAdjointPair b A B a a' σ σ') (h' : IsAdjointPair b A' B' c c' τ τ') :
    IsAdjointPair b (A * A') (B' * B) (fun k ↦ c k * a (τ k)) (fun k ↦ a' k * c' (σ' k))
      (fun k ↦ σ (τ k)) (fun k ↦ τ' (σ' k)) where
  left k := by rw [mul_apply_eq_comp, h'.left, map_smul, h.left, smul_smul]
  right k := by rw [mul_apply_eq_comp, h.right, map_smul, h'.right, smul_smul]
  left_inv k hk := by
    obtain ⟨h1, h2⟩ := h'.left_inv k (left_ne_zero_of_mul hk)
    obtain ⟨h3, h4⟩ := h.left_inv _ (right_ne_zero_of_mul hk)
    exact ⟨by rw [h3, h1], by rw [h3, h2, h4, star_mul']; ring⟩
  right_inv k hk := by
    obtain ⟨h1, h2⟩ := h.right_inv k (left_ne_zero_of_mul hk)
    obtain ⟨h3, h4⟩ := h'.right_inv _ (right_ne_zero_of_mul hk)
    exact ⟨by rw [h3, h1], by rw [h3, h2, h4, star_mul']; ring⟩

/-- The coefficients of the image of a vector: `(A x)_k = conj(a'_k) x_{σ' k}`. -/
theorem repr_apply (h : IsAdjointPair b A B a a' σ σ') (x : M) (k : κ) :
    b.repr (A x) k = star (a' k) * b.repr x (σ' k) := by
  rw [← basisInner_basis_left (b := b), ← h.symm.basisInner_apply, h.right, map_smulₛₗ,
    LinearMap.smul_apply, basisInner_basis_left]
  rfl

end IsAdjointPair

/-- **A bound for a sum of monomial operators whose adjoints are in the family** (the Schur test):
if `Σ_j |a_j(k)| Σ_i |a_i(σ_j k)| ≤ w(k)²` for every `k`, then `‖(Σ_j A_j) x‖ ≤ ‖w x‖`. Here `θ j`
is the index of the adjoint of `A_j`. -/
theorem norm_toL2_sum_monomial_le {J : Type*} [Fintype J] {A : J → Module.End ℂ M}
    {a : J → κ → ℂ} {σ : J → κ → κ} {θ : J → J} (hθ : Function.Bijective θ)
    (h : ∀ j, IsAdjointPair b (A j) (A (θ j)) (a j) (a (θ j)) (σ j) (σ (θ j))) {w : κ → ℝ}
    (hw : ∀ k, ∑ j, ‖a j k‖ * ∑ i, ‖a i (σ j k)‖ ≤ w k ^ 2) (x : M) :
    ‖toL2 b ((∑ j, A j) x)‖ ≤ ‖toL2 b (diagonalEnd b (fun k ↦ (w k : ℂ)) x)‖ := by
  classical
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  set S : κ → ℝ := fun k ↦ ∑ j, ‖a j k‖ with hS
  have hS0 : ∀ k, 0 ≤ S k := fun k ↦ sum_nonneg fun j _ ↦ norm_nonneg _
  set y := (∑ j, A j) x with hy
  -- the coefficients of the image
  have h1 : ∀ k, ‖b.repr y k‖ ^ 2 ≤ ∑ j, S k * (‖a j k‖ * ‖b.repr x (σ j k)‖ ^ 2) := fun k ↦ by
    have h2 : b.repr y k = ∑ j, star (a j k) * b.repr x (σ j k) := by
      rw [hy, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply, ← hθ.sum_comp]
      exact sum_congr rfl fun j _ ↦ (h j).symm.repr_apply x k
    have h3 : ‖b.repr y k‖ ≤ ∑ j, √‖a j k‖ * (√‖a j k‖ * ‖b.repr x (σ j k)‖) := by
      rw [h2]
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ ?_)
      rw [norm_mul, norm_star, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans
      ((sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    rw [← mul_sum]
    simp only [mul_pow, Real.sq_sqrt (norm_nonneg _), hS]
  rw [norm_toL2_sq y _ subset_rfl, norm_toL2_sq _ (b.repr x).support fun k hk ↦ by
    rw [Finsupp.mem_support_iff, repr_diagonalEnd] at hk
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk)]
  refine (sum_le_sum fun k _ ↦ h1 k).trans ?_
  rw [sum_comm]
  -- the sum over the configurations that `σ_j` maps to the support of `x`
  have h4 : ∀ j, ∑ k ∈ (b.repr y).support, S k * (‖a j k‖ * ‖b.repr x (σ j k)‖ ^ 2) ≤
      ∑ k ∈ (b.repr x).support, ‖a (θ j) k‖ * S (σ (θ j) k) * ‖b.repr x k‖ ^ 2 := fun j ↦ by
    set s := (b.repr y).support.filter fun k ↦ a j k ≠ 0 ∧ b.repr x (σ j k) ≠ 0 with hs
    have h5 : Set.InjOn (σ j) s := (h j).injOn.mono fun k hk ↦ (mem_filter.mp hk).2.1
    calc _ = ∑ k ∈ s, S k * (‖a j k‖ * ‖b.repr x (σ j k)‖ ^ 2) := by
          refine (sum_subset (filter_subset _ _) fun k hk hk' ↦ ?_).symm
          have h6 : ¬(a j k ≠ 0 ∧ b.repr x (σ j k) ≠ 0) := fun h ↦ hk' (mem_filter.mpr ⟨hk, h⟩)
          by_cases h7 : a j k = 0
          · simp [h7]
          · simp [not_not.mp fun h8 ↦ h6 ⟨h7, h8⟩]
      _ = ∑ k ∈ s.image (σ j), ‖a (θ j) k‖ * S (σ (θ j) k) * ‖b.repr x k‖ ^ 2 := by
          rw [sum_image h5]
          refine sum_congr rfl fun k hk ↦ ?_
          obtain ⟨h6, h7⟩ := (h j).left_inv k (mem_filter.mp hk).2.1
          rw [h6, h7, norm_star]
          ring
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦
            mul_nonneg (mul_nonneg (norm_nonneg _) (hS0 _)) (sq_nonneg _)
          obtain ⟨k', hk', rfl⟩ := mem_image.mp hk
          exact Finsupp.mem_support_iff.mpr (mem_filter.mp hk').2.2
  refine (sum_le_sum fun j _ ↦ h4 j).trans ?_
  rw [hθ.sum_comp (fun j ↦ ∑ k ∈ (b.repr x).support, ‖a j k‖ * S (σ j k) * ‖b.repr x k‖ ^ 2),
    sum_comm]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← sum_mul, repr_diagonalEnd, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hw k) (sq_nonneg _)

/-- A sum of monomial operators whose adjoints are in the family is bounded relative to `ω - c` with
the constants `α`, `β` if `Σ_j |a_j(k)| Σ_i |a_i(σ_j k)| ≤ (α + β |ω_k - c|)²` for every `k`. -/
theorem IsRelL2Bounded.of_family {J : Type*} [Fintype J] {A : J → Module.End ℂ M}
    {a : J → κ → ℂ} {σ : J → κ → κ} {θ : J → J} (hθ : Function.Bijective θ)
    (h : ∀ j, IsAdjointPair b (A j) (A (θ j)) (a j) (a (θ j)) (σ j) (σ (θ j))) {ω : κ → ℝ}
    {c α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hw : ∀ k, ∑ j, ‖a j k‖ * ∑ i, ‖a i (σ j k)‖ ≤ (α + β * |ω k - c|) ^ 2) :
    IsRelL2Bounded b ω c (∑ j, A j) α β := fun x ↦
  (norm_toL2_sum_monomial_le hθ h hw x).trans
    (IsRelL2Bounded.of_basis (σ := id) (diagonalEnd_basis _) Function.injective_id.injOn hα hβ
      (fun k ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]) x)

end ManyBody

end
