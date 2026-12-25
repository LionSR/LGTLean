/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundVectorCommutator
import LGTLean.Net.SiteAction
import LGTLean.Net.SiteProducts

/-!
# Products of contractions over the sites, from operators on one site

Let `M` be the space of a site with the basis `b`, and let operators `A` of `M` act on the
configurations of a finite set of sites (`ManyBody.siteAction`).

* `ManyBody.HasDefect b A A'`: `A'` is the adjoint of `A`, and `A' A + Σ_i B_i† B_i = 1` for
  finitely many operators `B_i` with adjoints. Then `A` is a contraction, and so is the image of `A`
  under every homomorphism of algebras that preserves adjoints. Entries of unitary matrices of
  operators are of this form (`ManyBody.HasDefect.of_unitary`). On a space of finite dimension
  every contraction is.
* `ManyBody.IsProductSum S A N`: the operator `A` of the finitely supported functions of the
  configurations extends to a bounded operator that is a sum of at most `N` products of contractions
  over the sites in `S` (`ManyBody.HasSiteProducts`). An operator of one site with a defect is one
  product (`ManyBody.HasDefect.isProductSum`), and products over disjoint sets of sites and sums
  behave as expected.

The file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped lp

noncomputable section

namespace ManyBody

/-! ### Contractions with a defect -/

section Defect

variable {κ κ' M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {b : Module.Basis κ ℂ M} {b' : Module.Basis κ' ℂ N} {A A' : Module.End ℂ M}

/-- **A contraction with its defect**: `A'` is the adjoint of `A`, and `A' A + Σ_i B_i† B_i = 1`. -/
def HasDefect (b : Module.Basis κ ℂ M) (A A' : Module.End ℂ M) : Prop :=
  IsAdjoint b A A' ∧ ∃ (m : ℕ) (B B' : Fin m → Module.End ℂ M),
    (∀ i, IsAdjoint b (B i) (B' i)) ∧ A' * A + ∑ i, B' i * B i = 1

namespace HasDefect

theorem isAdjoint (h : HasDefect b A A') : IsAdjoint b A A' := h.1

/-- An operator with a defect is a contraction. -/
theorem isL2Bounded (h : HasDefect b A A') : IsL2Bounded b A 1 := by
  obtain ⟨h1, m, B, B', h2, h3⟩ := h
  exact isL2Bounded_one_of_sum (ι := Option (Fin m)) (A := fun i ↦ i.elim A B)
    (A' := fun i ↦ i.elim A' B') (by rintro (_ | i); exacts [h1, h2 i])
    (by rw [Fintype.sum_option]; exact h3) none

/-- The image under a homomorphism that preserves adjoints. -/
theorem map (h : HasDefect b A A') (φ : Module.End ℂ M →ₐ[ℂ] Module.End ℂ N)
    (hφ : ∀ {X Y}, IsAdjoint b X Y → IsAdjoint b' (φ X) (φ Y)) : HasDefect b' (φ A) (φ A') := by
  obtain ⟨h1, m, B, B', h2, h3⟩ := h
  refine ⟨hφ h1, m, fun i ↦ φ (B i), fun i ↦ φ (B' i), fun i ↦ hφ (h2 i), ?_⟩
  simp only [← map_mul, ← map_sum, ← map_add, h3, map_one]

/-- **The entries of a unitary matrix of operators** have a defect, the other entries of the
column. -/
theorem of_unitary {n : Type*} [Fintype n] [DecidableEq n] {W W' : Matrix n n (Module.End ℂ M)}
    (h : ∀ i j, IsAdjoint b (W i j) (W' j i)) (h1 : W' * W = 1) (i j : n) :
    HasDefect b (W i j) (W' j i) := by
  let e := (Fintype.equivFin {k // k ≠ i}).symm
  refine ⟨h i j, _, fun k ↦ W (e k) j, fun k ↦ W' j (e k), fun k ↦ h _ j, ?_⟩
  have h2 : ∑ k, W' j k * W k j = 1 := by
    rw [← Matrix.mul_apply, h1, Matrix.one_apply_eq]
  rw [← h2, Fintype.sum_eq_add_sum_subtype_ne _ i,
    e.sum_comp fun k : {k // k ≠ i} ↦ W' j k * W k j]

end HasDefect

end Defect

/-! ### Operators on different sites -/

/-- **Operators on different sites commute.** -/
theorem commute_siteAction {𝔼 κ M : Type*} [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis κ ℂ M) {x z : 𝔼} (hxz : x ≠ z) (A B : Module.End ℂ M) :
    Commute (siteAction b x A) (siteAction b z B) := by
  have key : ∀ {x z : 𝔼}, x ≠ z → ∀ (y : 𝔼 → κ) (A : Module.End ℂ M) (v : M),
      siteAction b x A (placeSite b z y v) =
        b.constr ℂ (fun l ↦ placeSite b z (Function.update y x l)) (A (b (y x))) v := by
    intro x z hxz y A v
    have h1 : siteAction b x A ∘ₗ placeSite b z y =
        b.constr ℂ (fun l ↦ placeSite b z (Function.update y x l)) (A (b (y x))) := by
      refine b.ext fun m ↦ ?_
      rw [LinearMap.comp_apply, placeSite_basis, siteAction_basis, Function.update_of_ne hxz]
      have h2 : placeSite b x (Function.update y z m) =
          (b.constr ℂ (fun l ↦ placeSite b z (Function.update y x l))).flip (b m) := by
        refine b.ext fun l ↦ ?_
        rw [LinearMap.flip_apply, Module.Basis.constr_basis, placeSite_basis, placeSite_basis,
          Function.update_comm hxz]
      rw [h2, LinearMap.flip_apply]
    exact LinearMap.congr_fun h1 v
  refine (configBasisL2 𝔼 κ).ext fun y ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, siteAction_basis, siteAction_basis, key hxz,
    key hxz.symm]
  have h1 : (b.constr ℂ (fun l ↦ placeSite b z (Function.update y x l)) :
      M →ₗ[ℂ] M →ₗ[ℂ] ((𝔼 → κ) →₀ ℂ)) =
      (b.constr ℂ fun l ↦ placeSite b x (Function.update y z l)).flip := by
    refine b.ext fun l ↦ b.ext fun m ↦ ?_
    rw [LinearMap.flip_apply, Module.Basis.constr_basis, Module.Basis.constr_basis,
      placeSite_basis, placeSite_basis, Function.update_comm hxz]
  rw [h1, LinearMap.flip_apply]

/-! ### Sums of products over the sites -/

section Sites

variable {𝔼 κ M : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M]
  {b : Module.Basis κ ℂ M}

/-- The operator extends to a bounded operator that is a sum of at most `N` products of contractions
over the sites in `S`, with coefficients of at most one. -/
def IsProductSum (S : Finset 𝔼) (A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) (N : ℕ) : Prop :=
  (∃ C, 0 ≤ C ∧ IsL2Bounded (configBasisL2 𝔼 κ) A C) ∧
    HasSiteProducts S (extendL2 (configBasisL2 𝔼 κ) A) 1 N

/-- **An operator of one site with a defect is one product.** -/
theorem HasDefect.isProductSum {A A' : Module.End ℂ M} (h : HasDefect b A A') (x : 𝔼) :
    IsProductSum {x} (siteAction b x A) 1 := by
  classical
  have h1 := (h.map (b' := configBasisL2 𝔼 κ) (siteAction b x)
    (isFactorAction_siteAction b x).isAdjoint).isL2Bounded
  refine ⟨⟨1, zero_le_one, h1⟩, Unit, inferInstance, fun _ ↦ 1,
    fun _ e ↦ if e = x then extendL2 b A else 1, by simp, by simp, fun _ e ↦ ?_,
    fun _ e he ↦ ite_eq_right fun h ↦ he (Finset.mem_singleton.2 h), fun k y ↦ ?_⟩
  · dsimp only
    split_ifs
    exacts [norm_extendL2_le zero_le_one h.isL2Bounded, ContinuousLinearMap.norm_id_le]
  · have h2 : extendL2 b A (ketL2 (y x)) (k x) = b.repr (A (b (y x))) (k x) := by
      rw [← toL2_basis_eq_ketL2 (b := b), extendL2_toL2 h.isL2Bounded, toL2_apply]
    have h3 : ∀ e, (if e = x then extendL2 b A else 1) (ketL2 (y e)) (k e) =
        if e = x then b.repr (A (b (y x))) (k x) else if k e = y e then 1 else 0 := fun e ↦ by
      by_cases he : e = x
      · subst he
        simp only [ite_true]
        exact h2
      · simp only [he, ite_false]
        rw [one_apply_eq_self, ketL2_apply]
    rw [← toL2_configBasisL2, extendL2_toL2 h1, toL2_apply,
      (isFactorAction_siteAction b x).repr_apply, Fintype.sum_unique, one_mul]
    refine Eq.trans ?_ (Finset.prod_congr rfl fun e _ ↦ h3 e).symm
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), ite_eq_left rfl]
    split_ifs with hk
    · rw [Finset.prod_eq_one, mul_one]
      intro e he
      rw [ite_eq_right (Finset.ne_of_mem_erase he), hk,
        Function.update_of_ne (Finset.ne_of_mem_erase he), ite_eq_left rfl]
    · obtain ⟨e, he⟩ : ∃ e, e ≠ x ∧ k e ≠ y e := by
        by_contra! hcon
        refine hk (funext fun e ↦ ?_)
        by_cases he : e = x
        · subst he; rw [Function.update_self]
        · rw [Function.update_of_ne he, hcon e he]
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨he.1, Finset.mem_univ e⟩)
        (by rw [ite_eq_right he.1, ite_eq_right he.2]), mul_zero]

namespace IsProductSum

variable {S S' : Finset 𝔼} {A B : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {N N' : ℕ}

omit [DecidableEq 𝔼] in
theorem mono (h : IsProductSum S A N) (hS : S ⊆ S') (hN : N ≤ N') : IsProductSum S' A N' :=
  ⟨h.1, h.2.mono hS le_rfl hN⟩

/-- Products over disjoint sets of sites. -/
theorem mul (h : IsProductSum S A N) (h' : IsProductSum S' B N') (hS : Disjoint S S') :
    IsProductSum (S ∪ S') (A * B) (N * N') := by
  obtain ⟨⟨C, hC, h1⟩, h2⟩ := h
  obtain ⟨⟨C', hC', h1'⟩, h2'⟩ := h'
  refine ⟨⟨C * C', by positivity, h1.mul hC h1'⟩, ?_⟩
  rw [extendL2_mul hC h1 h1']
  exact (h2.mul h2' hS h2.mem_region h2'.mem_region).mono subset_rfl (by norm_num) le_rfl

omit [DecidableEq 𝔼] in
theorem sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ ((𝔼 → κ) →₀ ℂ)}
    (h : ∀ i ∈ s, IsProductSum S (A i) N) : IsProductSum S (∑ i ∈ s, A i) (s.card * N) := by
  classical
  choose! C hC h1 using fun i (hi : i ∈ s) ↦ (h i hi).1
  refine ⟨⟨_, Finset.sum_nonneg hC, IsL2Bounded.sum s h1⟩, ?_⟩
  rw [extendL2_sum s h1]
  exact .sum s fun i hi ↦ (h i hi).2

omit [DecidableEq 𝔼] in
theorem add (h : IsProductSum S A N) (h' : IsProductSum S B N') :
    IsProductSum S (A + B) (N + N') := by
  obtain ⟨⟨C, hC, h1⟩, h2⟩ := h
  obtain ⟨⟨C', hC', h1'⟩, h2'⟩ := h'
  exact ⟨⟨_, add_nonneg hC hC', h1.add h1'⟩, extendL2_add h1 h1' ▸ h2.add h2'⟩

omit [DecidableEq 𝔼] in
/-- The bounded operator of a multiple. -/
theorem hasSiteProducts_smul (h : IsProductSum S A N) (z : ℂ) :
    HasSiteProducts S (extendL2 (configBasisL2 𝔼 κ) (z • A)) ‖z‖ N := by
  obtain ⟨⟨C, hC, h1⟩, h2⟩ := h
  rw [extendL2_smul h1]
  simpa using h2.smul z

end IsProductSum

end Sites

end ManyBody

end
