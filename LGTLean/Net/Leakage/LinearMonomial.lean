/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GeneratorClosure
import LGTLean.Net.Leakage.LinearTruncation
import LGTLean.Net.Leakage.Monomial
import LGTLean.Net.QuadraticForm

/-!
# Linear rates for Hamiltonians with monomial terms

Let `H = ω + ∑_j (A_j + A_j†)` on the finite combinations of a basis of configurations, with a real
function `ω` of the configurations and finitely many operators `A_j b_k = a_{j,k} b_{σ_j k}`. The
hopping of bosons, the creation of pairs and Wilson loops have this form. This file states the
theorems of `LGTLean/Net/Leakage/LinearRate.lean` and `LinearTruncation.lean` with conditions on the
coefficients `a_j` and the maps `σ_j` only.

* A function `F ≥ 0` of the configurations has a linear rate if every term changes it at most by one
  and `∑_j (|a_{j,k}| |F(σ_j k) - F k| + |a'_{j,k}| |F(σ'_j k) - F k|) ≤ γ F k + β`, where `a'_j`
  and `σ'_j` belong to `A_j†` (`ManyBody.IsLinearRate.of_adjointPairs`).
* For a set `p`, the intersection of the cutoffs `P_i`, the part of `p H (1 - p)` that comes from
  outside `P_i` has the amplitude `∑_j 2 C_j`. The sum is over the terms that change the condition
  `P_i`, and `C_j` bounds `|a_{j,k}|` for the `k` with `k ∈ p` or `σ_j k ∈ p`
  (`ManyBody.norm_cross_le_of_adjointPairs`).
* **The truncation error** (`ManyBody.IsGeneratedBy.truncation_of_adjointPairs`): if the functions
  `F_i` have the rates `γ F_i + β` and `F_i ≤ ℓ` in the state `x`, if `F_i ≥ Λ` outside `P_i`, and
  the amplitudes are at most `c (Λ + 1)`, then `‖e^{-itH} x - e^{-it p H p} x‖ ≤ ε ‖x‖` for
  `Λ + β/γ ≥ (13/6) e^{γ |t|} (ℓ + β/γ + γ |t| + log (4 N (1 + c |t|) / (3 ε)))`, with the number
  `N` of cutoffs. The function `ω` does not enter.
* If the coefficients are bounded in `p`, then `p H p` is essentially self-adjoint for every `ω`
  (`ManyBody.isSelfAdjoint_closure_cutoff_of_adjointPairs`).

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source.
-/

open LGT
open scoped lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {U U' : UnitaryFlow ℓ²(κ, ℂ)}

/-- A rate may be replaced by a larger one. -/
theorem IsLinearRate.mono {B : Type*} {π : κ → B} {F : B → ℝ} {a : B → B → ℝ} {γ γ' β β' : ℝ}
    (h : IsLinearRate b H π F a γ β) (hγ : γ ≤ γ') (hβ : β ≤ β') :
    IsLinearRate b H π F a γ' β' :=
  { h with
    sum_le := fun i s ↦ (h.sum_le i s).trans
      (add_le_add (mul_le_mul_of_nonneg_right hγ (h.nonneg i)) hβ) }

/-- The projection after the sum of an adjoint pair has norm at most `2 C` if the coefficients are
at most `C` wherever the operator begins or ends in `p`. -/
theorem IsAdjointPair.norm_cutoff_add_le {A A' : Module.End ℂ M} {a a' : κ → ℂ} {σ σ' : κ → κ}
    (h : IsAdjointPair b A A' a a' σ σ') {p : κ → Prop} [DecidablePred p] {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, p k ∨ p (σ k) → ‖a k‖ ≤ C) (x : M) :
    ‖toL2 b (cutoffEnd b p ((A + A') x))‖ ≤ 2 * C * ‖toL2 b x‖ := by
  have key : ∀ {A A' : Module.End ℂ M} {a a' : κ → ℂ} {σ σ' : κ → κ},
      IsAdjointPair b A A' a a' σ σ' → (∀ k, p (σ k) → ‖a k‖ ≤ C) →
        IsL2Bounded b (cutoffEnd b p * A) C := fun {A A' a a' σ σ'} h ha ↦ by
    refine isL2Bounded_of_basis (a := fun k ↦ if p (σ k) then a k else 0) (σ := σ) (fun k ↦ ?_)
      (fun k hk j hj e ↦ h.injOn (fun h0 ↦ hk (by simp [h0])) (fun h0 ↦ hj (by simp [h0])) e) hC
      fun k ↦ ?_
    · rw [mul_apply_eq_comp, h.left, map_smul, cutoffEnd_basis]
      split_ifs <;> simp
    · split_ifs with hk
      · exact ha k hk
      · rwa [norm_zero]
  have h1 := (key h fun k hk ↦ ha k (.inr hk)).add (key h.symm fun k hk ↦ by
    by_cases h0 : a' k = 0
    · rwa [h0, norm_zero]
    · rw [← norm_star, ← (h.right_inv k h0).2]
      exact ha _ (.inl hk))
  rw [← mul_add, ← two_mul] at h1
  exact h1 x

section Pairs

variable {J : Type*} [Fintype J] {ω : κ → ℝ} {A A' : J → Module.End ℂ M} {a a' : J → κ → ℂ}
  {σ σ' : J → κ → κ} (h : ∀ j, IsAdjointPair b (A j) (A' j) (a j) (a' j) (σ j) (σ' j))
include h

/-- **The rate of a diagonal operator plus adjoint pairs of monomial operators**: if every term
changes `F ≥ 0` at most by one and
`∑_j (|a_{j,k}| |F(σ_j k) - F k| + |a'_{j,k}| |F(σ'_j k) - F k|) ≤ γ F k + β`, then `H` changes `F`
at the rate `γ F + β`. -/
theorem IsLinearRate.of_adjointPairs {F : κ → ℝ} {γ β : ℝ} (h0 : ∀ k, 0 ≤ F k)
    (h1 : ∀ j k, a j k ≠ 0 → |F (σ j k) - F k| ≤ 1)
    (h2 : ∀ k, ∑ j, (‖a j k‖ * |F (σ j k) - F k| + ‖a' j k‖ * |F (σ' j k) - F k|) ≤
      γ * F k + β) :
    IsLinearRate b (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) id F
      (fun j k ↦ ‖b.repr ((diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) (b k)) j‖)
      γ β := by
  refine IsLinearRate.of_monomials (ι := J ⊕ J) (ω := fun k ↦ (ω k : ℂ)) (c := Sum.elim a a')
    (σ := Sum.elim σ σ') (fun x y ↦ ?_) (fun k ↦ ?_) h0 ?_ fun k ↦ ?_
  · rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply,
      isAdjoint_diagonalEnd_ofReal ω x y, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
      map_sum, LinearMap.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (h j).basisInner_add_apply x y)
  · rw [LinearMap.add_apply, diagonalEnd_basis, LinearMap.sum_apply, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [LinearMap.add_apply, (h j).left, (h j).right]; rfl)
  · rintro (j | j) k hk
    · exact h1 j k hk
    · obtain ⟨h3, h4⟩ := (h j).right_inv k hk
      have h5 := h1 j (σ' j k) (by rw [h4]; exact star_ne_zero.mpr hk)
      rw [h3, abs_sub_comm] at h5
      exact h5
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact h2 k

/-- The matrix elements away from the diagonal. -/
theorem exists_of_repr_adjointPairs_ne_zero {k l : κ}
    (hl : b.repr ((diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) (b k)) l ≠ 0) :
    l = k ∨ ∃ j, (a j k ≠ 0 ∧ l = σ j k) ∨ (a' j k ≠ 0 ∧ l = σ' j k) := by
  classical
  by_contra! h1
  refine hl ?_
  rw [LinearMap.add_apply, diagonalEnd_basis, LinearMap.sum_apply, map_add, map_smul, map_sum,
    Finsupp.add_apply, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_of_ne h1.1, smul_zero,
    zero_add, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_contra h2
  rcases (h j).of_repr_add_ne_zero h2 with h3 | h3
  exacts [(h1.2 j).1 h3.1 h3.2, (h1.2 j).2 h3.1 h3.2]

/-- The sum of the absolute values of the matrix elements away from the diagonal is at most the sum
of the coefficients. -/
theorem sum_norm_repr_le_of_adjointPairs {k : κ} {s : Finset κ} (hk : k ∉ s) :
    ∑ l ∈ s, ‖b.repr ((diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) (b k)) l‖ ≤
      ∑ j, (‖a j k‖ + ‖a' j k‖) := by
  classical
  have h1 : ∀ (c : ℂ) (i : κ), ∑ l ∈ s, ‖b.repr (c • b i) l‖ ≤ ‖c‖ := fun c i ↦ by
    simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun l _ ↦ show ‖if i = l then c else 0‖ = if i = l then ‖c‖ else 0 by
      split_ifs <;> simp, Finset.sum_ite_eq]
    split_ifs
    exacts [le_rfl, norm_nonneg c]
  have h2 : ∀ l ∈ s, ‖b.repr ((diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) (b k)) l‖ ≤
      ∑ j, (‖b.repr (a j k • b (σ j k)) l‖ + ‖b.repr (a' j k • b (σ' j k)) l‖) := fun l hl ↦ by
    have h3 : l ≠ k := fun e ↦ hk (e ▸ hl)
    rw [LinearMap.add_apply, diagonalEnd_basis, LinearMap.sum_apply, map_add, map_smul, map_sum,
      Finsupp.add_apply, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_of_ne h3, smul_zero,
      zero_add, Finsupp.finsetSum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [LinearMap.add_apply, (h j).left, (h j).right, map_add, Finsupp.add_apply]
    exact norm_add_le _ _
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (h1 _ _) (h1 _ _)

section Truncated

variable {p : κ → Prop} [DecidablePred p] {C : J → ℝ} (hC0 : ∀ j, 0 ≤ C j)
  (hC : ∀ j k, p k ∨ p (σ j k) → ‖a j k‖ ≤ C j)
include hC0 hC

/-- The projection after the sum of the terms is bounded. -/
private theorem isL2Bounded_cutoff_mul_sum (q : κ → Prop) [DecidablePred q] :
    IsL2Bounded b (cutoffEnd b p * (∑ j, (A j + A' j)) * cutoffEnd b q) (∑ j, 2 * C j) :=
  fun x ↦ by
    have h1 : ‖toL2 b (cutoffEnd b q x)‖ ≤ ‖toL2 b x‖ := by
      rw [toL2_cutoffEnd]
      exact (cutoffSpace q).norm_starProjection_apply_le _
    have h2 : IsL2Bounded b (∑ j, cutoffEnd b p * (A j + A' j)) (∑ j, 2 * C j) :=
      IsL2Bounded.sum _ fun j _ ↦ (h j).norm_cutoff_add_le (hC0 j) (hC j)
    rw [← Finset.mul_sum] at h2
    exact (h2 _).trans (mul_le_mul_of_nonneg_left h1
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg zero_le_two (hC0 j)))

/-- **The truncated Hamiltonian is essentially self-adjoint**, for every diagonal part, if the
coefficients of the terms are bounded in `p`. -/
theorem isSelfAdjoint_closure_cutoff_of_adjointPairs :
    IsSelfAdjoint (operatorOn (toL2 b) (cutoffEnd b p *
      (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) * cutoffEnd b p)).closure := by
  refine isSelfAdjoint_closure_diagonal_add (ω := fun k ↦ if p k then ω k else 0) (fun k ↦ ?_)
    (isL2Bounded_cutoff_mul_sum h hC0 hC p) (basisInner_cutoff p fun x y ↦ ?_)
  · rw [mul_add, add_mul, LinearMap.add_apply]
    congr 1
    rw [mul_apply_eq_comp, mul_apply_eq_comp, cutoffEnd_basis]
    by_cases hk : p k <;> simp [hk, diagonalEnd_basis, cutoffEnd_basis]
  · rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (h j).basisInner_add_apply x y

/-- The steps across the boundary of `p` are bounded if the coefficients are bounded in `p`. -/
theorem isL2Bounded_cross_of_adjointPairs :
    IsL2Bounded b (cutoffEnd b p * (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) *
      cutoffEnd b fun k ↦ ¬p k) (∑ j, 2 * C j) := by
  have h1 : cutoffEnd b p * diagonalEnd b (fun k ↦ (ω k : ℂ)) * cutoffEnd b (fun k ↦ ¬p k) = 0 :=
    b.ext fun k ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, cutoffEnd_basis]
      by_cases hk : p k <;> simp [hk, diagonalEnd_basis, cutoffEnd_basis]
  rw [mul_add, add_mul, h1, zero_add]
  exact isL2Bounded_cutoff_mul_sum h hC0 hC _

end Truncated

variable {I : Type*} [Fintype I] [DecidableEq I] {p : κ → Prop} [DecidablePred p]
  {P : I → κ → Prop} [∀ i, DecidablePred (P i)] (hp : ∀ k, p k ↔ ∀ i, P i k) {S : J → Finset I}
  (hS : ∀ j k, a j k ≠ 0 → ∀ i ∉ S j, (P i (σ j k) ↔ P i k)) {C : J → ℝ} (hC0 : ∀ j, 0 ≤ C j)
  (hC : ∀ j k, p k ∨ p (σ j k) → ‖a j k‖ ≤ C j)
include hp hS hC0 hC

/-- **The steps across the boundary of a cutoff**: let `p` be the intersection of the cutoffs `P i`,
let the term `j` change only the conditions `P i` with `i ∈ S j`, and let `C j` bound its
coefficients where it begins or ends in `p`. Then
`‖p H (1 - p) x‖ ≤ ∑_i (∑_{j : i ∈ S j} 2 C_j) ‖(1 - P_i) x‖`. -/
theorem norm_cross_le_of_adjointPairs (x : M) :
    ‖toL2 b ((cutoffEnd b p * (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) *
        cutoffEnd b fun k ↦ ¬p k) x)‖ ≤
      ∑ i, (∑ j with i ∈ S j, 2 * C j) * ‖toL2 b x - toL2 b (cutoffEnd b (P i) x)‖ := by
  classical
  refine norm_cross_le_sum rfl (fun k j hk hj ↦ ?_) hp (fun j k k' hk i hi hi' ↦ ?_)
    (fun j ↦ mul_nonneg zero_le_two (hC0 j)) (fun j ↦ (h j).norm_cutoff_add_le (hC0 j) (hC j)) x
  · rw [diagonalEnd_basis, map_smul, Finsupp.smul_apply, b.repr_self,
      Finsupp.single_eq_of_ne (by rintro rfl; exact hk hj), smul_zero]
  · rcases (h j).of_repr_add_ne_zero hk with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact (hS j k h1 i hi).mp hi'
    · obtain ⟨h2, h3⟩ := (h j).right_inv k h1
      have h4 := hS j (σ' j k) (by rw [h3]; exact star_ne_zero.mpr h1) i hi
      rw [h2] at h4
      exact h4.mpr hi'

omit [∀ i, DecidablePred (P i)] in
/-- **The truncation error for a Hamiltonian with monomial terms that grow linearly.** Let
`H = ω + ∑_j (A_j + A_j†)` have a self-adjoint closure, and let `p` be the intersection of the
cutoffs `P_i`. Let `F_i ≥ 0` be functions of the configurations with `F_i ≥ Λ` outside `P_i` that
every term changes at most by one, at the rate
`∑_j (|a_{j,k}| |F_i(σ_j k) - F_i k| + |a'_{j,k}| |F_i(σ'_j k) - F_i k|) ≤ γ F_i k + β`. Let the
term `j` change only the conditions `P_i` with `i ∈ S_j`, let `C_j` bound its coefficients where it
begins or ends in `p`, and let `∑_{j : i ∈ S_j} 2 C_j ≤ c (Λ + 1)` for every `i`. If `F_i ≤ ℓ` in
the state `x` and
`Λ + β/γ ≥ (13/6) e^{γ |t|} (ℓ + β/γ + γ |t| + log (4 |I| (1 + c |t|) / (3 ε)))`, then
`‖e^{-itH} x - e^{-it p H p} x‖ ≤ ε ‖x‖`. -/
theorem IsGeneratedBy.truncation_of_adjointPairs [Nonempty I]
    (hU : IsGeneratedBy b U (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)))
    (hH : IsSelfAdjoint (operatorOn (toL2 b)
      (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j))).closure)
    (hU' : IsGeneratedBy b U' (cutoffEnd b p *
      (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) * cutoffEnd b p))
    {F : I → κ → ℝ} {γ β ℓ Λ c ε : ℝ} (h0 : ∀ i k, 0 ≤ F i k)
    (h1 : ∀ i j k, a j k ≠ 0 → |F i (σ j k) - F i k| ≤ 1)
    (h2 : ∀ i k, ∑ j, (‖a j k‖ * |F i (σ j k) - F i k| + ‖a' j k‖ * |F i (σ' j k) - F i k|) ≤
      γ * F i k + β) (hγ : 0 < γ) (hβ : 0 ≤ β) (hP : ∀ i k, ¬P i k → Λ ≤ F i k) (hc : 0 ≤ c)
    (hCc : ∀ i, ∑ j with i ∈ S j, 2 * C j ≤ c * (Λ + 1)) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, x ∈ cutoffSpace fun k ↦ F i k ≤ ℓ) (hℓ : 0 ≤ ℓ) (hΛ0 : 0 ≤ Λ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {t : ℝ}
    (hΛ : 13 / 6 * Real.exp (γ * |t|) * (ℓ + β / γ + γ * |t| +
      Real.log (4 * Fintype.card I * (1 + c * |t|) / (3 * ε))) ≤ Λ + β / γ) :
    ‖U t x - U' t x‖ ≤ ε * ‖x‖ := by
  classical
  -- the initial state is inside the cutoffs
  have h3 : ℓ < Λ := by
    have hN : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    have h4 : 1 < 4 * Fintype.card I * (1 + c * |t|) / (3 * ε) := by
      rw [one_lt_div (by positivity)]
      nlinarith [mul_nonneg hc (abs_nonneg t)]
    have h5 := Real.log_pos h4
    have h6 : 0 ≤ γ * |t| := by positivity
    have h7 := Real.one_le_exp h6
    have h8 : 0 ≤ β / γ := by positivity
    have h9 := mul_le_mul_of_nonneg_right (show 1 ≤ 13 / 6 * Real.exp (γ * |t|) by linarith)
      (show 0 ≤ ℓ + β / γ + γ * |t| + Real.log (4 * Fintype.card I * (1 + c * |t|) / (3 * ε)) by
        positivity)
    linarith
  have hxp : x ∈ cutoffSpace p := fun k hk ↦ by
    rw [hp] at hk
    obtain ⟨i, hi⟩ := not_forall.mp hk
    exact hx i k (not_le.mpr (h3.trans_le (hP i k hi)))
  exact IsLinearRate.truncation_le (fun i ↦ IsLinearRate.of_adjointPairs h (h0 i) (h1 i) (h2 i))
    hγ hβ hU hH hU' (fun k ↦ (hp k).mpr) hP
    (fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg zero_le_two (hC0 j))
    (norm_cross_le_of_adjointPairs h hp hS hC0 hC) hc hCc hx hxp hℓ hΛ0 hε hε1 hΛ

end Pairs

end ManyBody
