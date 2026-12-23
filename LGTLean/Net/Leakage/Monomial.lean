/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Configurations

/-!
# Pairs of adjoint monomial operators

An operator is monomial in a basis `b` if it sends every basis vector to a multiple of a basis
vector, `A b_k = a_k b_{σ k}`; hopping terms, Wilson loops and ladder operators have this form.
This file collects what the bounds of `LGTLean/Net/Leakage/Configurations.lean` need for such
operators: when two of them are adjoint for the inner product in which `b` is orthonormal
(`ManyBody.IsAdjointPair.basisInner_apply`), and that the norm of `A + A†` is at most `C`, not
`2 C`, if `|a_k| ≤ C` and no basis vector is moved by both
(`ManyBody.IsAdjointPair.isL2Bounded_add`), as for the hopping of a particle between two
places that hold one.

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- Two operators are adjoint if they are on the basis. -/
theorem basisInner_apply_of_basis {A B : Module.End ℂ M}
    (h : ∀ k j, basisInner b (A (b k)) (b j) = basisInner b (b k) (B (b j))) (x y : M) :
    basisInner b (A x) y = basisInner b x (B y) := by
  have h1 : ∀ k, (basisInner b (A (b k))) = (basisInner b (b k)).comp B := fun k ↦
    b.ext fun j ↦ h k j
  have h2 : ((basisInner b).flip y).comp A = (basisInner b).flip (B y) := b.ext fun k ↦ by
    change basisInner b (A (b k)) y = basisInner b (b k) (B y)
    rw [h1]; rfl
  exact LinearMap.congr_fun h2 x

/-- **Adjoint monomial operators**: `A b_k = a_k b_{σ k}` and `B b_k = a'_k b_{σ' k}`, where `σ'`
undoes `σ` and `a'` is the conjugate of `a`, wherever the coefficients do not vanish. -/
structure IsAdjointPair (b : Module.Basis κ ℂ M) (A B : Module.End ℂ M) (a a' : κ → ℂ)
    (σ σ' : κ → κ) : Prop where
  /-- The action of `A`. -/
  left : ∀ k, A (b k) = a k • b (σ k)
  /-- The action of `B`. -/
  right : ∀ k, B (b k) = a' k • b (σ' k)
  /-- `B` undoes `A`. -/
  left_inv : ∀ k, a k ≠ 0 → σ' (σ k) = k ∧ a' (σ k) = star (a k)
  /-- `A` undoes `B`. -/
  right_inv : ∀ k, a' k ≠ 0 → σ (σ' k) = k ∧ a (σ' k) = star (a' k)

namespace IsAdjointPair

variable {A B : Module.End ℂ M} {a a' : κ → ℂ} {σ σ' : κ → κ}

theorem symm (h : IsAdjointPair b A B a a' σ σ') : IsAdjointPair b B A a' a σ' σ :=
  ⟨h.right, h.left, h.right_inv, h.left_inv⟩

/-- Scalars multiply the two operators by conjugate factors. -/
theorem smul (h : IsAdjointPair b A B a a' σ σ') (c : ℂ) :
    IsAdjointPair b (c • A) (star c • B) (fun k ↦ c * a k) (fun k ↦ star c * a' k) σ σ' where
  left k := by rw [LinearMap.smul_apply, h.left, smul_smul]
  right k := by rw [LinearMap.smul_apply, h.right, smul_smul]
  left_inv k hk := by
    obtain ⟨h1, h2⟩ := h.left_inv k (right_ne_zero_of_mul hk)
    exact ⟨h1, by rw [h2, star_mul']⟩
  right_inv k hk := by
    obtain ⟨h1, h2⟩ := h.right_inv k (right_ne_zero_of_mul hk)
    exact ⟨h1, by rw [h2, star_mul', star_star]⟩

theorem basisInner_apply (h : IsAdjointPair b A B a a' σ σ') (x y : M) :
    basisInner b (A x) y = basisInner b x (B y) := by
  classical
  refine basisInner_apply_of_basis (fun k j ↦ ?_) x y
  rw [h.left, h.right]
  simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply]
  rw [basisInner_basis, basisInner_basis, starRingEnd_apply, smul_eq_mul, smul_eq_mul]
  by_cases hk : a k = 0
  · by_cases hj : a' j = 0
    · rw [hk, hj]; simp
    · obtain ⟨h1, h2⟩ := h.right_inv j hj
      have : k ≠ σ' j := fun e ↦ hj (by
        rw [← e, hk] at h2; exact star_eq_zero.1 h2.symm)
      rw [hk, ite_eq_right this]; simp
  · obtain ⟨h1, h2⟩ := h.left_inv k hk
    by_cases e : σ k = j
    · subst e
      rw [h1, h2]; simp
    · have : a' j ≠ 0 → k ≠ σ' j := fun hj e' ↦ e (by rw [e']; exact (h.right_inv j hj).1)
      rw [ite_eq_right e]
      by_cases hj : a' j = 0
      · rw [hj]; simp
      · rw [ite_eq_right (this hj)]; simp

/-- The sum of an adjoint pair is symmetric. -/
theorem basisInner_add_apply (h : IsAdjointPair b A B a a' σ σ') (x y : M) :
    basisInner b ((A + B) x) y = basisInner b x ((A + B) y) := by
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply,
    h.basisInner_apply, h.symm.basisInner_apply, add_comm]

theorem injOn (h : IsAdjointPair b A B a a' σ σ') : Set.InjOn σ {k | a k ≠ 0} :=
  fun k hk j hj e ↦ by rw [← (h.left_inv k hk).1, e, (h.left_inv j hj).1]

theorem isL2Bounded (h : IsAdjointPair b A B a a' σ σ') {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) : IsL2Bounded b A C := isL2Bounded_of_basis h.left h.injOn hC ha

/-- The norms of the coefficients of the adjoint. -/
theorem norm_right_le (h : IsAdjointPair b A B a a' σ σ') {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) (k : κ) : ‖a' k‖ ≤ C := by
  by_cases hk : a' k = 0
  · rw [hk, norm_zero]; exact hC
  · rw [← norm_star, ← (h.right_inv k hk).2]; exact ha _

/-- The sum of an adjoint pair has norm at most `2 C`. -/
theorem isL2Bounded_add_two (h : IsAdjointPair b A B a a' σ σ') {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) : IsL2Bounded b (A + B) (2 * C) := by
  rw [two_mul]
  exact (h.isL2Bounded hC ha).add (h.symm.isL2Bounded hC (h.norm_right_le hC ha))

/-- **The sum of an adjoint pair with disjoint supports has norm at most `C`**: if no basis vector
is moved by both operators, `A + B` is again monomial. -/
theorem isL2Bounded_add (h : IsAdjointPair b A B a a' σ σ') {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) (hd : ∀ k, a k ≠ 0 → a' k = 0) : IsL2Bounded b (A + B) C := by
  classical
  refine isL2Bounded_of_basis (a := fun k ↦ if a k = 0 then a' k else a k)
    (σ := fun k ↦ if a k = 0 then σ' k else σ k) (fun k ↦ ?_) ?_ hC fun k ↦ ?_
  · rw [LinearMap.add_apply, h.left, h.right]
    split_ifs with hk
    · rw [hk, zero_smul, zero_add]
    · rw [hd k hk, zero_smul, add_zero]
  · -- images of the two operators are disjoint
    have hdis : ∀ k j, a k ≠ 0 → a' j ≠ 0 → σ k ≠ σ' j := fun k j hk hj e ↦ by
      have h1 : a' (σ k) ≠ 0 := by rw [(h.left_inv k hk).2]; exact star_ne_zero.2 hk
      have h2 : a (σ' j) ≠ 0 := by rw [(h.right_inv j hj).2]; exact star_ne_zero.2 hj
      rw [e] at h1
      exact h1 (hd _ h2)
    intro k hk j hj e
    simp only [Set.mem_ofPred_eq] at hk hj e
    split_ifs at hk hj e with h1 h2 h2
    · exact h.symm.injOn hk hj e
    · exact (hdis j k hj hk e.symm).elim
    · exact (hdis k j hk hj e).elim
    · exact h.injOn hk hj e
  · split_ifs
    · exact h.norm_right_le hC ha k
    · exact ha k

/-- The coefficients of the image of a basis vector under the sum of an adjoint pair. -/
theorem of_repr_add_ne_zero (h : IsAdjointPair b A B a a' σ σ') {k j : κ}
    (hj : b.repr ((A + B) (b k)) j ≠ 0) : (a k ≠ 0 ∧ j = σ k) ∨ (a' k ≠ 0 ∧ j = σ' k) := by
  classical
  rw [LinearMap.add_apply, h.left, h.right, map_add, map_smul, map_smul, b.repr_self, b.repr_self,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply,
    Finsupp.single_apply] at hj
  by_contra hcon
  push Not at hcon
  refine hj ?_
  have h1 : a k • (if σ k = j then (1 : ℂ) else 0) = 0 := by
    by_cases hk : a k = 0
    · rw [hk, zero_smul]
    · rw [ite_eq_right (Ne.symm (hcon.1 hk)), smul_zero]
  have h2 : a' k • (if σ' k = j then (1 : ℂ) else 0) = 0 := by
    by_cases hk : a' k = 0
    · rw [hk, zero_smul]
    · rw [ite_eq_right (Ne.symm (hcon.2 hk)), smul_zero]
  rw [h1, h2, add_zero]

end IsAdjointPair

end ManyBody

end
