/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexEmbedding
import LGTLean.Models.YangMills.StringTermLocality
import LGTLean.Reduction.SiteProductSymmetry

/-!
# Products of operators on finitely many of infinitely many sites

For operators `A_c` on the states of the sites `c`, finite or infinite in number, and a finite set
`T` of sites let `LGT.siteProduct B T A` be the product of the `A_c`, `c ∈ T`, as an operator on the
finitely supported functions of the configurations, for example the factors of a gauge
transformation at the sites of `T`.

* `LGT.siteProduct_extendFinsupp`: the extension of the configurations of a part of the sites by a
  fixed configuration outside intertwines the products.
* `LGT.siteProduct_mem_region`: for unitary factors the product is an operator on the sites of `T`.
* `LGT.commute_siteProduct_iff`: **an operator on `Z ⊆ T` commutes with the product over `T` if and
  only if it commutes with the product over `Z`.**
* `LGT.siteProduct_univ_eq`: on finitely many sites the product over all sites is the operator with
  the product of the matrix elements (`LGT.LocalCutoff.IsSiteProduct`).

The file mentions no gauge theory; it moves to QICLean with `ManyBody.siteAction`.
-/

open ManyBody LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

variable {𝔼 𝔼' σ M : Type*} [DecidableEq 𝔼] [DecidableEq 𝔼'] [AddCommGroup M] [Module ℂ M]
  (B : Module.Basis σ ℂ M)

/-- **The product of the operators `A_c` on the sites of `T`.** -/
def siteProduct (T : Finset 𝔼) (A : 𝔼 → Module.End ℂ M) : Module.End ℂ ((𝔼 → σ) →₀ ℂ) :=
  T.noncommProd (fun c ↦ siteAction B c (A c)) fun _ _ _ _ h ↦ commute_siteAction B h _ _

variable {B}

@[simp]
theorem siteProduct_empty (A : 𝔼 → Module.End ℂ M) : siteProduct B ∅ A = 1 :=
  Finset.noncommProd_empty _ _

theorem siteProduct_insert {T : Finset 𝔼} {c : 𝔼} (hc : c ∉ T) (A : 𝔼 → Module.End ℂ M) :
    siteProduct B (insert c T) A = siteAction B c (A c) * siteProduct B T A :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hc

theorem siteProduct_union {T T' : Finset 𝔼} (h : Disjoint T T') (A : 𝔼 → Module.End ℂ M) :
    siteProduct B (T ∪ T') A = siteProduct B T A * siteProduct B T' A :=
  Finset.noncommProd_union_of_disjoint h _ _

theorem siteProduct_congr {T : Finset 𝔼} {A A' : 𝔼 → Module.End ℂ M} (h : ∀ c ∈ T, A c = A' c) :
    siteProduct B T A = siteProduct B T A' :=
  Finset.noncommProd_congr rfl (fun c hc ↦ by rw [h c hc]) _

theorem siteProduct_eq_one {T : Finset 𝔼} {A : 𝔼 → Module.End ℂ M} (h : ∀ c ∈ T, A c = 1) :
    siteProduct B T A = 1 := by
  induction T using Finset.induction_on with
  | empty => exact siteProduct_empty A
  | insert c T hc ih =>
    rw [siteProduct_insert hc, h c (Finset.mem_insert_self c T), map_one, one_mul,
      ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc)]

/-- A configuration that is fixed by every factor is fixed by the product. -/
theorem siteProduct_basis_of_fixed {A : 𝔼 → Module.End ℂ M} {y : 𝔼 → σ}
    (h : ∀ c, A c (B (y c)) = B (y c)) (T : Finset 𝔼) :
    siteProduct B T A (configBasisL2 𝔼 σ y) = configBasisL2 𝔼 σ y := by
  induction T using Finset.induction_on with
  | empty => rw [siteProduct_empty]; rfl
  | insert c T hc ih =>
    rw [siteProduct_insert hc, mul_apply_eq_comp, ih, siteAction_basis, h, placeSite_basis,
      Function.update_eq_self]

/-- The product over a part of the sites. -/
theorem siteProduct_extendFinsupp (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → σ) (T : Finset 𝔼')
    {A : 𝔼 → Module.End ℂ M} {A' : 𝔼' → Module.End ℂ M} (hA : ∀ c ∈ T, A (φ c) = A' c)
    (x : (𝔼' → σ) →₀ ℂ) : siteProduct B (T.map φ) A (extendFinsupp φ y x) =
      extendFinsupp φ y (siteProduct B T A' x) := by
  induction T using Finset.induction_on generalizing x with
  | empty => rw [Finset.map_empty, siteProduct_empty, siteProduct_empty]; rfl
  | insert c T hc ih =>
    have h1 : φ c ∉ T.map φ := by simpa using hc
    rw [Finset.map_insert, siteProduct_insert h1, siteProduct_insert hc, mul_apply_eq_comp,
      mul_apply_eq_comp, ih fun c hc ↦ hA c (Finset.mem_insert_of_mem hc),
      hA c (Finset.mem_insert_self c T), siteAction_extendFinsupp]

/-- On finitely many sites the product over all sites has the product of the matrix elements. -/
theorem siteProduct_univ_eq [Fintype 𝔼] {X : Module.End ℂ ((𝔼 → σ) →₀ ℂ)}
    {A : 𝔼 → Module.End ℂ M} (h : IsSiteProduct B X A) : siteProduct B Finset.univ A = X := by
  have h1 : IsSiteProduct B (siteProduct B Finset.univ A) A :=
    IsSiteProduct.noncommProd (B := B) id Function.injective_id A _ (fun _ ↦ rfl) Finset.univ _ A
      (fun _ _ ↦ rfl) fun s hs ↦ (hs s (Finset.mem_univ s) rfl).elim
  exact (configBasisL2 𝔼 σ).ext fun y ↦ (configBasisL2 𝔼 σ).repr.injective
    (Finsupp.ext fun x ↦ by rw [h1, h])

/-- **What the factors preserve, the product preserves.** -/
theorem eq_of_siteProduct_ne_zero {T : Finset 𝔼} {A : 𝔼 → Module.End ℂ M} {R : Type*}
    {f : 𝔼 → σ → R} (hf : ∀ c a a', B.repr (A c (B a)) a' ≠ 0 → f c a' = f c a) {x y : 𝔼 → σ}
    (hxy : (configBasisL2 𝔼 σ).repr (siteProduct B T A (configBasisL2 𝔼 σ y)) x ≠ 0) (c : 𝔼) :
    f c (x c) = f c (y c) := by
  -- the functions of the configurations with the values of `y`
  set N : Submodule ℂ ((𝔼 → σ) →₀ ℂ) := Finsupp.supported ℂ ℂ {z | ∀ c, f c (z c) = f c (y c)}
    with hN
  have hmem : ∀ z : 𝔼 → σ, (∀ c, f c (z c) = f c (y c)) → configBasisL2 𝔼 σ z ∈ N := fun z hz ↦
    Finsupp.single_mem_supported ℂ _ hz
  have hsite : ∀ c, ∀ v ∈ N, siteAction B c (A c) v ∈ N := fun c v hv ↦ by
    rw [hN, Finsupp.supported_eq_span_single] at hv
    refine Submodule.span_induction (p := fun v _ ↦ siteAction B c (A c) v ∈ N) ?_
      (by rw [map_zero]; exact zero_mem N) (fun v w _ _ h h' ↦ by rw [map_add]; exact add_mem h h')
      (fun r v _ h ↦ by rw [map_smul]; exact N.smul_mem r h) hv
    rintro _ ⟨z, hz, rfl⟩
    change siteAction B c (A c) (configBasisL2 𝔼 σ z) ∈ N
    rw [siteAction_basis, ← B.linearCombination_repr (A c (B (z c))),
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine sum_mem fun a ha ↦ ?_
    rw [map_smul, placeSite_basis]
    refine N.smul_mem _ (hmem _ fun c' ↦ ?_)
    by_cases h : c' = c
    · subst h
      rw [Function.update_self, hf _ _ _ (Finsupp.mem_support_iff.1 ha), hz]
    · rw [Function.update_of_ne h, hz]
  have hprod : ∀ T : Finset 𝔼, siteProduct B T A (configBasisL2 𝔼 σ y) ∈ N := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => rw [siteProduct_empty]; exact hmem y fun _ ↦ rfl
    | insert c T hc ih => rw [siteProduct_insert hc, mul_apply_eq_comp]; exact hsite c _ ih
  by_contra h0
  refine hxy ?_
  have h1 := (Finsupp.mem_supported' ℂ _).1 (hprod T)
  exact h1 x fun h ↦ h0 (h c)

/-! ### Unitary factors -/

variable {A A' : 𝔼 → Module.End ℂ M} (hadj : ∀ c, IsAdjoint B (A c) (A' c))
  (hinv : ∀ c, A' c * A c = 1)
include hadj

/-- The adjoint of a product is the product of the adjoints. -/
theorem isAdjoint_siteProduct (T : Finset 𝔼) :
    IsAdjoint (configBasisL2 𝔼 σ) (siteProduct B T A) (siteProduct B T A') := by
  induction T using Finset.induction_on with
  | empty => rw [siteProduct_empty, siteProduct_empty]; exact fun _ _ ↦ rfl
  | insert c T hc ih =>
    have h1 : siteProduct B (insert c T) A' = siteProduct B T A' * siteAction B c (A' c) := by
      rw [siteProduct_insert hc]
      exact (Finset.noncommProd_commute _ _ _ _ fun c' hc' ↦
        commute_siteAction B (ne_of_mem_of_not_mem hc' hc).symm _ _)
    rw [siteProduct_insert hc, h1]
    exact ((isFactorAction_siteAction B c).isAdjoint (hadj c)).mul ih

omit hadj in
include hinv in
theorem siteProduct_mul_eq_one (T : Finset 𝔼) :
    siteProduct B T A' * siteProduct B T A = 1 := by
  induction T using Finset.induction_on with
  | empty => rw [siteProduct_empty, siteProduct_empty, one_mul]
  | insert c T hc ih =>
    have h1 : Commute (siteProduct B T A') (siteAction B c (A c)) :=
      (Finset.noncommProd_commute _ _ _ _ fun c' hc' ↦
        commute_siteAction B (ne_of_mem_of_not_mem hc' hc).symm _ _).symm
    rw [siteProduct_insert hc, siteProduct_insert hc, mul_assoc, ← mul_assoc (siteProduct B T A'),
      h1.eq, mul_assoc, ih, mul_one, ← map_mul, hinv, map_one]

include hinv in
theorem siteProduct_mem_isometrySubmonoid (T : Finset 𝔼) :
    siteProduct B T A ∈ isometrySubmonoid (configBasisL2 𝔼 σ) :=
  (isAdjoint_siteProduct hadj T).mem_isometrySubmonoid (siteProduct_mul_eq_one hinv T)

include hinv in
theorem isL2Bounded_siteProduct (T : Finset 𝔼) :
    IsL2Bounded (configBasisL2 𝔼 σ) (siteProduct B T A) 1 :=
  isL2Bounded_of_mem_isometrySubmonoid (siteProduct_mem_isometrySubmonoid hadj hinv T)

include hinv in
/-- **A product of unitary factors is an operator on its sites.** -/
theorem siteProduct_mem_region (T : Finset 𝔼) :
    extendL2 (configBasisL2 𝔼 σ) (siteProduct B T A) ∈ (configNet 𝔼 σ).region T := by
  suffices h : IsBoundedLocal T (siteProduct B T A) from h.choose_spec.2.2
  refine Finset.noncommProd_induction T _ _ (IsBoundedLocal T) (fun _ _ ↦ .mul) .one fun c hc ↦ ?_
  exact isBoundedLocal_siteAction B c hc (isL2Bounded_of_mem_isometrySubmonoid
    (((isFactorAction_siteAction B c).isAdjoint (hadj c)).mem_isometrySubmonoid
      (by rw [← map_mul, hinv, map_one])))

include hinv in
/-- The adjoint of the bounded operator. -/
theorem star_extendL2_siteProduct (T : Finset 𝔼) :
    star (extendL2 (configBasisL2 𝔼 σ) (siteProduct B T A)) =
      extendL2 (configBasisL2 𝔼 σ) (siteProduct B T A') :=
  adjoint_extendL2 zero_le_one (isL2Bounded_siteProduct hadj hinv T) (isAdjoint_siteProduct hadj T)

include hinv in
/-- **An operator on `Z ⊆ T` commutes with the product over `T` if and only if it commutes with the
product over `Z`.** -/
theorem commute_siteProduct_iff (hinv' : ∀ c, A c * A' c = 1) {Z T : Finset 𝔼} (hZ : Z ⊆ T)
    {O : ConfigL2 𝔼 σ →L[ℂ] ConfigL2 𝔼 σ} (hO : O ∈ (configNet 𝔼 σ).region Z) :
    Commute (extendL2 (configBasisL2 𝔼 σ) (siteProduct B T A)) O ↔
      Commute (extendL2 (configBasisL2 𝔼 σ) (siteProduct B Z A)) O := by
  set U := extendL2 (configBasisL2 𝔼 σ) (siteProduct B Z A) with hU
  set W := extendL2 (configBasisL2 𝔼 σ) (siteProduct B (T \ Z) A) with hW
  set W' := extendL2 (configBasisL2 𝔼 σ) (siteProduct B (T \ Z) A') with hW'
  have hb := isL2Bounded_siteProduct hadj hinv
  have hb' := isL2Bounded_siteProduct (fun c ↦ (hadj c).symm) hinv'
  have h1 : extendL2 (configBasisL2 𝔼 σ) (siteProduct B T A) = U * W := by
    rw [hU, hW, ← extendL2_mul zero_le_one (hb _) (hb _), ← siteProduct_union
      Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hZ]
  have h2 : Commute W O := (configNet 𝔼 σ).commute_of_disjoint Finset.sdiff_disjoint
    (siteProduct_mem_region hadj hinv _) hO
  have h3 : W * W' = 1 := by
    rw [hW, hW', ← extendL2_mul zero_le_one (hb _) (hb' _), siteProduct_mul_eq_one hinv']
    exact extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl
  have h4 : Commute W' O := (configNet 𝔼 σ).commute_of_disjoint Finset.sdiff_disjoint
    (siteProduct_mem_region (fun c ↦ (hadj c).symm) hinv' _) hO
  rw [h1]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_left h2⟩
  have h5 := h.mul_left h4
  rwa [mul_assoc, h3, mul_one] at h5

end LGT

end
