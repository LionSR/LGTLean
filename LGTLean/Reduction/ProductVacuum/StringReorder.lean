/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteRelabelling
import LGTLean.Reduction.ProductVacuum.InfiniteFermionNet

/-!
# The change of the order of fermions on infinitely many sites

Let `N e` and `N' e` be the strings of the site `e` in two orders of the sites, finite sets. The
sign of the change of the order of a configuration is the product over the pairs of odd sites that
the two orders have in a different order. On infinitely many sites this product can be infinite, but
the quotient of the signs of two configurations that differ on finitely many sites is a finite
product, since every site has finitely many such partners.

* `LGT.ProductVacuum.exists_isReorderExponent`: **there is a sign with these quotients.** It is
  unique up to one sign for each class of configurations that differ on finitely many sites, and the
  local operators do not see this choice.
* `LGT.ProductVacuum.IsReorderExponent.conj_mem_stringRegion`: **it maps the even operators of a
  region in the first order to those of the same region in the second order.**
* `LGT.ProductVacuum.relabelL2_conj_mem_stringRegion`: a permutation of the sites carries the
  operators of `S` to those of the image of `S`, with the strings carried along.
-/

open ManyBody LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace ProductVacuum

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {N N' : 𝔼 → Finset 𝔼}

variable (p N N') in
/-- The number modulo two of the pairs of odd sites of `T` that two orders have in a different
order. -/
def reorderSum (T : Finset 𝔼) (x : 𝔼 → κ) : ZMod 2 :=
  ∑ e ∈ T, ∑ e' ∈ T, if e' ∈ N e ∧ e ∈ N' e' then p e (x e) * p e' (x e') else 0

variable (N N') in
/-- The sites of `S` and their strings in the two orders. -/
def stringHull (S : Finset 𝔼) : Finset 𝔼 := S ∪ S.biUnion fun e ↦ N e ∪ N' e

theorem subset_stringHull (S : Finset 𝔼) : S ⊆ stringHull N N' S := Finset.subset_union_left

theorem mem_stringHull_left {S : Finset 𝔼} {e e' : 𝔼} (he : e ∈ S) (h : e' ∈ N e) :
    e' ∈ stringHull N N' S :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_union_left _ h⟩)

theorem mem_stringHull_right {S : Finset 𝔼} {e e' : 𝔼} (he : e ∈ S) (h : e' ∈ N' e) :
    e' ∈ stringHull N N' S :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_union_right _ h⟩)

theorem stringHull_mono {S S' : Finset 𝔼} (h : S ⊆ S') : stringHull N N' S ⊆ stringHull N N' S' :=
  Finset.union_subset_union h (Finset.biUnion_subset_biUnion_of_subset_left _ h)

/-- **The quotient of the signs of two configurations is a finite product**: it is that of every
set of sites that contains the sites where they differ and their strings. -/
theorem reorderSum_add_eq {S T : Finset 𝔼} (hT : stringHull N N' S ⊆ T) {x y : 𝔼 → κ}
    (hxy : ∀ e ∉ S, x e = y e) : reorderSum p N N' T x + reorderSum p N N' T y =
      reorderSum p N N' (stringHull N N' S) x + reorderSum p N N' (stringHull N N' S) y := by
  set H := stringHull N N' S with hH
  have h1 : ∀ T, reorderSum p N N' T x + reorderSum p N N' T y = ∑ z ∈ T ×ˢ T,
      ((if z.2 ∈ N z.1 ∧ z.1 ∈ N' z.2 then p z.1 (x z.1) * p z.2 (x z.2) else 0) +
        if z.2 ∈ N z.1 ∧ z.1 ∈ N' z.2 then p z.1 (y z.1) * p z.2 (y z.2) else 0) := fun T ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    rfl
  rw [h1, h1]
  refine (Finset.sum_subset (Finset.product_subset_product hT hT) ?_).symm
  rintro ⟨e, e'⟩ - h2
  dsimp only
  by_cases h3 : e' ∈ N e ∧ e ∈ N' e'
  · rw [ite_eq_left h3, ite_eq_left h3]
    have h4 : e ∉ S := fun h ↦ h2 (Finset.mem_product.2
      ⟨subset_stringHull S h, mem_stringHull_left h h3.1⟩)
    have h5 : e' ∉ S := fun h ↦ h2 (Finset.mem_product.2
      ⟨mem_stringHull_right h h3.2, subset_stringHull S h⟩)
    rw [hxy e h4, hxy e' h5]
    exact CharTwo.add_self_eq_zero _
  · rw [ite_eq_right h3, ite_eq_right h3, add_zero]

variable (p N N') in
/-- **The exponent of a sign of the change of the order**: for configurations that differ on
finitely many sites the difference is the number of pairs in a different order. -/
def IsReorderExponent (a : (𝔼 → κ) → ZMod 2) : Prop :=
  ∀ (S : Finset 𝔼) (x y : 𝔼 → κ), (∀ e ∉ S, x e = y e) → a x + a y =
    reorderSum p N N' (stringHull N N' S) x + reorderSum p N N' (stringHull N N' S) y

theorem IsReorderExponent.add_eq {a : (𝔼 → κ) → ZMod 2} (ha : IsReorderExponent p N N' a)
    {S T : Finset 𝔼} (hT : stringHull N N' S ⊆ T) {x y : 𝔼 → κ} (hxy : ∀ e ∉ S, x e = y e) :
    a x + a y = reorderSum p N N' T x + reorderSum p N N' T y :=
  (ha S x y hxy).trans (reorderSum_add_eq hT hxy).symm

/-- On finitely many sites the sum over all pairs is such an exponent. -/
theorem isReorderExponent_univ [Fintype 𝔼] :
    IsReorderExponent p N N' (reorderSum p N N' Finset.univ) := fun _ _ _ hxy ↦
  reorderSum_add_eq (Finset.subset_univ _) hxy

variable (p N N') in
/-- **There is a sign of the change of the order** on infinitely many sites. -/
theorem exists_isReorderExponent : ∃ a : (𝔼 → κ) → ZMod 2, IsReorderExponent p N N' a := by
  classical
  let s : Setoid (𝔼 → κ) :=
    { r := fun x y ↦ {e | x e ≠ y e}.Finite
      iseqv :=
        { refl := fun x ↦ by simp
          symm := fun h ↦ h.subset fun e he ↦ Ne.symm he
          trans := fun h h' ↦ (h.union h').subset fun e he ↦ by
            by_contra h1
            simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h1
            exact he (h1.1.trans h1.2) } }
  let R : (𝔼 → κ) → 𝔼 → κ := fun x ↦ (Quotient.mk s x).out
  have hR : ∀ x, {e | R x e ≠ x e}.Finite := fun x ↦
    Quotient.exact (s := s) (Quotient.out_eq (Quotient.mk s x))
  let D : (𝔼 → κ) → Finset 𝔼 := fun x ↦ (hR x).toFinset
  have hD : ∀ x, ∀ e ∉ D x, x e = R x e := fun x e he ↦ by
    by_contra h
    exact he ((hR x).mem_toFinset.2 (Ne.symm h))
  refine ⟨fun x ↦ reorderSum p N N' (stringHull N N' (D x)) x +
    reorderSum p N N' (stringHull N N' (D x)) (R x), fun S x y hxy ↦ ?_⟩
  have hxyR : R x = R y := by
    refine congrArg Quotient.out (Quotient.sound (S.finite_toSet.subset fun e he ↦ ?_))
    by_contra h
    exact he (hxy e h)
  set U := S ∪ (D x ∪ D y) with hU
  have h1 := reorderSum_add_eq (p := p) (stringHull_mono (N := N) (N' := N')
    (Finset.subset_union_left.trans Finset.subset_union_right : D x ⊆ U)) (hD x)
  have h2 := reorderSum_add_eq (p := p) (stringHull_mono (N := N) (N' := N')
    (Finset.subset_union_right.trans Finset.subset_union_right : D y ⊆ U)) (hD y)
  have h3 := reorderSum_add_eq (p := p) (stringHull_mono (N := N) (N' := N')
    (Finset.subset_union_left : S ⊆ U)) hxy
  dsimp only
  rw [← h1, ← h2, ← h3, hxyR]
  linear_combination CharTwo.add_self_eq_zero (reorderSum p N N' (stringHull N N' U) (R y))

/-- **The sign of the change of the order and the strings**, for configurations that differ on the
sites of `S`. -/
theorem IsReorderExponent.add_eq_stringExponent {a : (𝔼 → κ) → ZMod 2}
    (ha : IsReorderExponent p N N' a) (hN : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p (inString N))
    (hN' : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p (inString N')) {S : Finset 𝔼} {x y : 𝔼 → κ}
    (hxy : ∀ e ∉ S, x e = y e) : a x + a y =
      (reorderSum p N N' S x + reorderSum p N N' S y) +
        (stringExponent p N S x + stringExponent p N S y) +
          (stringExponent p N' S x + stringExponent p N' S y) := by
  set T := stringHull N N' S with hT
  have hST : S ⊆ T := subset_stringHull S
  have hNT : S.biUnion N ⊆ T := fun e he ↦ by
    obtain ⟨e', h1, h2⟩ := Finset.mem_biUnion.1 he
    exact mem_stringHull_left h1 h2
  have hNT' : S.biUnion N' ⊆ T := fun e he ↦ by
    obtain ⟨e', h1, h2⟩ := Finset.mem_biUnion.1 he
    exact mem_stringHull_right h1 h2
  -- the pairs inside, across and outside
  have key : ∀ x : 𝔼 → κ, reorderSum p N N' T x = reorderSum p N N' S x +
      (stringExponent p N S x + stringExponent p N' S x) + reorderSum p N N' (T \ S) x := fun x ↦ by
    let t (e e' : 𝔼) : ZMod 2 := if e' ∈ N e ∧ e ∈ N' e' then p e (x e) * p e' (x e') else 0
    have h1 : reorderSum p N N' T x = (∑ e ∈ S, ∑ e' ∈ S, t e e') +
        ((∑ e ∈ T \ S, ∑ e' ∈ S, t e e') + ∑ e ∈ T \ S, ∑ e' ∈ S, t e' e) +
          ∑ e ∈ T \ S, ∑ e' ∈ T \ S, t e e' := by
      change ∑ e ∈ T, ∑ e' ∈ T, t e e' = _
      rw [← Finset.sum_sdiff hST]
      simp only [← Finset.sum_sdiff hST (f := fun e' ↦ t _ e'), Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := S) (t := T \ S)]
      ring
    have h2 : stringExponent p N S x + stringExponent p N' S x =
        (∑ e ∈ T \ S, ∑ e' ∈ S, t e e') + ∑ e ∈ T \ S, ∑ e' ∈ S, t e' e := by
      rw [stringExponent_eq hNT, stringExponent_eq hNT', pairExponent, pairExponent,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have hne : e ≠ e' := fun h ↦ (Finset.mem_sdiff.1 he).2 (h ▸ he')
      have h5 := hN.ite_add_ite hne (x e) (x e')
      have h6 := hN'.ite_add_ite hne (x e) (x e')
      simp only [t, inString] at h5 h6 ⊢
      have hz : ∀ u : ZMod 2, u + u = 0 := by decide
      by_cases h7 : e ∈ N e' <;> by_cases h8 : e' ∈ N e <;> by_cases h9 : e ∈ N' e' <;>
        by_cases h10 : e' ∈ N' e <;>
        simp [h7, h8, h9, h10, mul_comm (p e' (x e')), hz] at h5 h6 ⊢ <;> simp_all
    rw [h1, h2]
    rfl
  have hout : reorderSum p N N' (T \ S) x = reorderSum p N N' (T \ S) y :=
    Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun e' he' ↦ by
      rw [hxy e (Finset.mem_sdiff.1 he).2, hxy e' (Finset.mem_sdiff.1 he').2]
  rw [ha S x y hxy, ← hT, key x, key y, hout]
  linear_combination CharTwo.add_self_eq_zero (reorderSum p N N' (T \ S) y)

/-- **The sign of the change of the order** maps the even operators of a region in one order to
those of the same region in the other order. -/
theorem IsReorderExponent.conj_mem_stringRegion {a : (𝔼 → κ) → ZMod 2}
    (ha : IsReorderExponent p N N' a) (hN : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p (inString N))
    (hN' : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p (inString N')) {S : Finset 𝔼}
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ stringRegion p N S) :
    signOp a * O * signOp a ∈ stringRegion p N' S := by
  have h0 := fun x y ↦ apply_eq_zero_of_mem_stringRegion hO (x := x) (y := y)
  obtain ⟨h1, h2⟩ := mem_stringRegion.1 hO
  have h3 := (mem_configNet_region_iff.1 h1).2
  refine mem_stringRegion.2 ⟨mem_configNet_region_iff.2 ⟨fun x y hxy ↦ ?_,
    fun x y x' y' hx hy hxy hxy' ↦ ?_⟩, commute_signOp_iff.2 fun x y hxy ↦ ?_⟩
  · rw [signOp_mul_mul_apply, signOp_mul_mul_apply, h0 x y hxy, mul_zero, mul_zero]
  · have h4 := h3 x y x' y' hx hy hxy hxy'
    rw [signOp_mul_mul_apply, signOp_mul_mul_apply] at h4
    have hin : ∀ {x x' : 𝔼 → κ}, (∀ e ∈ S, x e = x' e) →
        reorderSum p N N' S x = reorderSum p N N' S x' := fun h ↦
      Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun e' he' ↦ by rw [h e he, h e' he']
    have h5 : ∀ {x y : 𝔼 → κ}, (∀ e ∉ S, x e = y e) →
        stringExponent p N' S x + stringExponent p N' S y + (a x + a y) =
          (reorderSum p N N' S x + reorderSum p N N' S y) +
            (stringExponent p N S x + stringExponent p N S y) := fun {x y} h ↦ by
      rw [ha.add_eq_stringExponent hN hN' h]
      linear_combination CharTwo.add_self_eq_zero (stringExponent p N' S x) +
        CharTwo.add_self_eq_zero (stringExponent p N' S y)
    rw [signOp_mul_mul_apply, signOp_mul_mul_apply, signOp_mul_mul_apply, signOp_mul_mul_apply,
      ← mul_assoc, ← mul_assoc, ← paritySign_add, ← paritySign_add, h5 hxy, h5 hxy',
      paritySign_add, paritySign_add (_ + _) (stringExponent p N S x' + _), mul_assoc, mul_assoc,
      h4, hin hx, hin hy]
  · rw [signOp_mul_mul_apply] at hxy
    exact commute_signOp_iff.1 h2 x y (right_ne_zero_of_mul hxy)

/-! ### Permutations of the sites -/

section Relabel

variable {π : Equiv.Perm 𝔼} (hp : ∀ e a, p (π e) a = p e a)
  (hπ : ∀ e, N' (π e) = (N e).map π.toEmbedding)

omit [DecidableEq 𝔼] in
theorem relabelL2_conj_apply (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (x y : 𝔼 → κ) :
    (relabelL2 π * O * relabelL2 π.symm : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ketL2 y) x =
      O (ketL2 (y ∘ π)) (x ∘ π) := by
  change relabelL2 π (O (relabelL2 π.symm (ketL2 y))) x = _
  rw [relabelL2_apply, relabelL2_ketL2, Equiv.symm_symm]

include hp hπ

/-- The strings are carried along. -/
theorem stringExponent_map (S : Finset 𝔼) (x : 𝔼 → κ) :
    stringExponent p N' (S.map π.toEmbedding) x = stringExponent p N S (x ∘ π) := by
  have h1 : (S.map π.toEmbedding).biUnion N' \ S.map π.toEmbedding =
      (S.biUnion N \ S).map π.toEmbedding := by
    ext e
    obtain ⟨e, rfl⟩ := π.surjective e
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    refine and_congr_left fun _ ↦ ⟨fun ⟨e', h, h'⟩ ↦ ?_, fun ⟨e', h, h'⟩ ↦
      ⟨π e', by rwa [Equiv.symm_apply_apply], by
        rw [hπ]; exact Finset.mem_map_of_mem _ h'⟩⟩
    obtain ⟨e', rfl⟩ := π.surjective e'
    rw [Equiv.symm_apply_apply] at h
    rw [hπ] at h'
    exact ⟨e', h, (Finset.mem_map' _).1 h'⟩
  rw [stringExponent, stringExponent, pairExponent, pairExponent, h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  simp only [Equiv.coe_toEmbedding, inString, hπ, hp, Function.comp_apply]
  congr 1
  exact propext (Finset.mem_map' π.toEmbedding)

/-- **A permutation of the sites carries the even operators of `S` to those of `π S`**, with the
strings carried along. -/
theorem relabelL2_conj_mem_stringRegion {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ stringRegion p N S) :
    relabelL2 π * O * relabelL2 π.symm ∈ stringRegion p N' (S.map π.toEmbedding) := by
  have h0 := fun x y ↦ apply_eq_zero_of_mem_stringRegion hO (x := x) (y := y)
  obtain ⟨h1, h2⟩ := mem_stringRegion.1 hO
  have h3 := (mem_configNet_region_iff.1 h1).2
  have hmem : ∀ e, π e ∈ S.map π.toEmbedding ↔ e ∈ S := fun e ↦ by
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have hpar : ∀ x : 𝔼 → κ, parityOn p (S.map π.toEmbedding) x = parityOn p S (x ∘ π) := fun x ↦ by
    rw [parityOn, parityOn, Finset.sum_map]
    exact Finset.sum_congr rfl fun e _ ↦ hp e _
  refine mem_stringRegion.2 ⟨mem_configNet_region_iff.2 ⟨fun x y ⟨e, he, hne⟩ ↦ ?_,
    fun x y x' y' hx hy hxy hxy' ↦ ?_⟩, commute_signOp_iff.2 fun x y hxy ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := π.surjective e
    rw [signOp_mul_mul_apply, relabelL2_conj_apply,
      h0 _ _ ⟨e, fun h ↦ he ((hmem e).2 h), hne⟩, mul_zero]
  · have h4 := h3 (x ∘ π) (y ∘ π) (x' ∘ π) (y' ∘ π) (fun e he ↦ hx _ ((hmem e).2 he))
      (fun e he ↦ hy _ ((hmem e).2 he)) (fun e he ↦ hxy _ fun h ↦ he ((hmem e).1 h))
        fun e he ↦ hxy' _ fun h ↦ he ((hmem e).1 h)
    rw [signOp_mul_mul_apply, signOp_mul_mul_apply] at h4
    rw [signOp_mul_mul_apply, signOp_mul_mul_apply, relabelL2_conj_apply,
      relabelL2_conj_apply, stringExponent_map hp hπ, stringExponent_map hp hπ,
      stringExponent_map hp hπ, stringExponent_map hp hπ]
    exact h4
  · rw [relabelL2_conj_apply] at hxy
    rw [hpar, hpar]
    exact commute_signOp_iff.1 h2 _ _ hxy

omit [DecidableEq 𝔼] hp hπ in
/-- **The formal sums over infinitely many sites under a permutation of the sites**, for
configurations that differ on finitely many sites. -/
theorem tailEnergy_comp_sub {u u' : 𝔼 → κ → ℝ} (hu : ∀ e a, u (π e) a = u' e a) {S : Finset 𝔼}
    {x y : 𝔼 → κ} (hxy : ∀ e ∉ S, x (π e) = y (π e)) :
    tailEnergy u x - tailEnergy u y = tailEnergy u' (x ∘ π) - tailEnergy u' (y ∘ π) := by
  classical
  rw [tailEnergy_sub u' (x := x ∘ π) (y := y ∘ π) (Y := S) hxy,
    tailEnergy_sub u (Y := S.map π.toEmbedding) fun e he ↦ by
    obtain ⟨e, rfl⟩ := π.surjective e
    exact hxy e fun h ↦ he (Finset.mem_map_of_mem _ h), Finset.sum_map]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [← hu, ← hu]
    rfl

end Relabel

end ProductVacuum

end LGT

end
