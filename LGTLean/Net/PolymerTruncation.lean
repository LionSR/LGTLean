/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolymerSums
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# The truncation of a polymer expansion by the size of the clusters

Let `τ γ`, `γ` in a finite family `s`, be elements of a commutative ring with `τ γ ^ 2 = 0`. Then
`Π_{γ ∈ s} (1 + τ γ) = Σ_{F ⊆ s} Π_{γ ∈ F} τ γ`. Every `γ` has a finite set `J γ` of sites and a
size `m γ`. Keep only the sets `F` all of whose connected parts have total size at most `M`. This
truncated sum is `G Π_{γ ∈ s} (1 + τ γ)`, and for a seminorm `ν` of the ring, `ν 1 ≤ 1`,

`ν (G - 1) ≤ exp (Σ_C Π_{γ ∈ C} 2 ν (τ γ)) - 1`,

with the sum over the connected `C ⊆ s` of size more than `M`
(`ManyBody.exists_mul_eq_truncated_sum`). So the relative error of the truncation is small if this
sum over connected sets is, which is bounded by `ManyBody.sum_connected_prod_le`. A bound of the
omitted terms one by one would be exponentially large in the number of sites compared with the
product.

*Proof.* `G` is the truncated sum times `Π (1 - τ γ)`. Its coefficient at `F` is
`Σ_{F' ⊆ F} (-1)^{|F \ F'|} g F'`, with `g F' = 1` for the sets that are kept and `0` otherwise. It
vanishes if a connected component of `F` has size at most `M`, since `g` does not change when an
element of this component is added to `F'`. For Gibbs operators such a truncation, with a Möbius
transform, is in arXiv:1406.2973, `Intro_v4.tex`, lines 464–568.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `ManyBody.components J F` — the connected components of a set of polymers.
* `ManyBody.HasSmallClusters J m M F` — the connected subsets of `F` have size at most `M`.
-/

open Finset

namespace ManyBody

variable {Γ E : Type*} [DecidableEq Γ] [DecidableEq E] {J : Γ → Finset E}
  {s F F' C C' : Finset Γ} {γ δ : Γ}

/-! ### Connected components -/

/-- One polymer is connected. -/
theorem isConnectedFamily_singleton (J : Γ → Finset E) (γ : Γ) : IsConnectedFamily J {γ} :=
  ⟨singleton_nonempty γ, fun _ hU hne hU' ↦
    absurd ((subset_singleton_iff.1 hU).resolve_left hne.ne_empty) hU'⟩

/-- A polymer that meets a connected set can be added to it. -/
theorem IsConnectedFamily.insert (h : IsConnectedFamily J C)
    (hγ : ¬ Disjoint (J γ) (C.biUnion J)) : IsConnectedFamily J (insert γ C) := by
  refine ⟨insert_nonempty γ C, fun U hU hne hUC ↦ ?_⟩
  by_cases hγC : γ ∈ C
  · rw [insert_eq_of_mem hγC] at hU hUC ⊢
    exact h.2 U hU hne hUC
  obtain ⟨e, he, h1⟩ := not_disjoint_iff.1 hγ
  obtain ⟨δ, hδ, h2⟩ := mem_biUnion.1 h1
  -- The part of `U` in `C`.
  by_cases h3 : U.erase γ = ∅
  · -- `U = {γ}`.
    have h4 : U = {γ} := by
      obtain h5 | h5 := (erase_eq_empty_iff _ _).1 h3
      · exact absurd h5 hne.ne_empty
      · exact h5
    subst h4
    refine ⟨γ, mem_singleton_self γ, not_disjoint_iff.2 ⟨e, he, mem_biUnion.2 ⟨δ, ?_, h2⟩⟩⟩
    refine mem_sdiff.2 ⟨mem_insert_of_mem hδ, fun h5 ↦ hγC ?_⟩
    rwa [← mem_singleton.1 h5]
  have hUC' : U.erase γ ⊆ C := fun x hx ↦
    (mem_insert.1 (hU (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
  by_cases h4 : U.erase γ = C
  · -- `U = C`, and `γ` is outside.
    have h5 : γ ∉ U := fun h5 ↦ hUC (by rw [← h4, insert_erase h5])
    rw [erase_eq_of_notMem h5] at h4
    subst h4
    exact ⟨δ, hδ, not_disjoint_iff.2 ⟨e, h2, mem_biUnion.2
      ⟨γ, mem_sdiff.2 ⟨mem_insert_self _ _, h5⟩, he⟩⟩⟩
  obtain ⟨x, hx, h5⟩ := h.2 _ hUC' (ne_empty_iff_nonempty.1 h3) h4
  refine ⟨x, mem_of_mem_erase hx, fun h6 ↦ h5 (h6.mono_right (biUnion_subset_biUnion_of_subset_left
    J fun y hy ↦ ?_))⟩
  obtain ⟨hyC, hyU⟩ := mem_sdiff.1 hy
  exact mem_sdiff.2 ⟨mem_insert_of_mem hyC, fun h7 ↦
    hyU (mem_erase.2 ⟨fun h8 ↦ hγC (h8 ▸ hyC), h7⟩)⟩

open Classical in
/-- **The connected components** of a set `F` of polymers: the connected subsets that no other
polymer of `F` meets. -/
noncomputable def components (J : Γ → Finset E) (F : Finset Γ) : Finset (Finset Γ) :=
  F.powerset.filter fun C ↦ IsConnectedFamily J C ∧ ∀ γ ∈ F \ C, Disjoint (J γ) (C.biUnion J)

theorem mem_components : C ∈ components J F ↔
    C ⊆ F ∧ IsConnectedFamily J C ∧ ∀ γ ∈ F \ C, Disjoint (J γ) (C.biUnion J) := by
  simp [components]

/-- A connected subset that has an element in common with a component is contained in it. -/
theorem IsConnectedFamily.subset_component (h : IsConnectedFamily J C') (hF : C' ⊆ F)
    (hC : C ∈ components J F) (hne : (C' ∩ C).Nonempty) : C' ⊆ C := by
  obtain ⟨-, -, h1⟩ := mem_components.1 hC
  by_contra h2
  have h3 : (C' \ C).Nonempty := sdiff_nonempty.2 h2
  obtain ⟨γ, hγ, h4⟩ := h.2 (C' \ C) sdiff_subset h3 fun h5 ↦ by
    obtain ⟨x, hx⟩ := hne
    rw [mem_inter, ← h5] at hx
    exact (mem_sdiff.1 hx.1).2 hx.2
  obtain ⟨hγ1, hγ2⟩ := mem_sdiff.1 hγ
  refine h4 ((h1 γ (mem_sdiff.2 ⟨hF hγ1, hγ2⟩)).mono_right
    (biUnion_subset_biUnion_of_subset_left J fun x hx ↦ ?_))
  obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
  by_contra h5
  exact hx2 (mem_sdiff.2 ⟨hx1, h5⟩)

/-- Different components have no polymer in common. -/
theorem pairwiseDisjoint_components (J : Γ → Finset E) (F : Finset Γ) :
    (components J F : Set (Finset Γ)).PairwiseDisjoint id := fun C hC C' hC' hne ↦ by
  rw [mem_coe] at hC hC'
  by_contra h
  have h1 : (C ∩ C').Nonempty := not_disjoint_iff_nonempty_inter.1 h
  obtain ⟨h2, h3, -⟩ := mem_components.1 hC
  obtain ⟨h4, h5, -⟩ := mem_components.1 hC'
  exact hne ((h3.subset_component h2 hC' h1).antisymm
    (h5.subset_component h4 hC (by rwa [inter_comm])))

open Classical in
/-- Every polymer of `F` is in a component. -/
theorem exists_mem_components (hγ : γ ∈ F) : ∃ C ∈ components J F, γ ∈ C := by
  obtain ⟨C, hC, hmax⟩ := exists_max_image
    (F.powerset.filter fun C ↦ IsConnectedFamily J C ∧ γ ∈ C) card
    ⟨{γ}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hγ),
      isConnectedFamily_singleton J γ, mem_singleton_self γ⟩⟩
  obtain ⟨hCF, hC1, hC2⟩ := mem_filter.1 hC
  rw [mem_powerset] at hCF
  refine ⟨C, mem_components.2 ⟨hCF, hC1, fun δ hδ ↦ ?_⟩, hC2⟩
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hδ
  by_contra h3
  have h4 := hmax (insert δ C) (mem_filter.2 ⟨mem_powerset.2 (insert_subset h1 hCF),
    hC1.insert h3, mem_insert_of_mem hC2⟩)
  rw [card_insert_of_notMem h2] at h4
  omega

/-- The components of `F` cover `F`. -/
theorem biUnion_components (J : Γ → Finset E) (F : Finset Γ) :
    (components J F).biUnion id = F := by
  ext γ
  simp only [mem_biUnion, id]
  exact ⟨fun ⟨C, hC, h⟩ ↦ (mem_components.1 hC).1 h, exists_mem_components⟩

/-! ### The truncation -/

/-- The connected subsets of `F` have total size at most `M`. -/
def HasSmallClusters (J : Γ → Finset E) (m : Γ → ℕ) (M : ℕ) (F : Finset Γ) : Prop :=
  ∀ C ⊆ F, IsConnectedFamily J C → ∑ γ ∈ C, m γ ≤ M

variable {m : Γ → ℕ} {M : ℕ}

theorem HasSmallClusters.mono (h : HasSmallClusters J m M F) (hF : F' ⊆ F) :
    HasSmallClusters J m M F' := fun C hC ↦ h C (hC.trans hF)

/-- An element of a component of size at most `M` can be added without a large cluster. -/
theorem HasSmallClusters.insert (h : HasSmallClusters J m M F') (hF : F' ⊆ F)
    (hC : C ∈ components J F) (hCM : ∑ γ ∈ C, m γ ≤ M) (hγ : γ ∈ C) :
    HasSmallClusters J m M (insert γ F') := fun C' hC' h1 ↦ by
  by_cases h2 : γ ∈ C'
  · have h3 : C' ⊆ C := h1.subset_component
      (hC'.trans (insert_subset ((mem_components.1 hC).1 hγ) hF)) hC ⟨γ, mem_inter.2 ⟨h2, hγ⟩⟩
    exact (sum_le_sum_of_subset h3).trans hCM
  · exact h C' (fun x hx ↦ (mem_insert.1 (hC' hx)).resolve_left fun h3 ↦ h2 (h3 ▸ hx)) h1

open Classical in
/-- The coefficient at `F` of the quotient of the truncated sum by the full product. -/
noncomputable def truncationCoeff (J : Γ → Finset E) (m : Γ → ℕ) (M : ℕ) (F : Finset Γ) : ℤ :=
  ∑ F' ∈ F.powerset, if HasSmallClusters J m M F' then (-1) ^ (F \ F').card else 0

/-- The coefficient vanishes if a component is small. -/
theorem truncationCoeff_eq_zero (hC : C ∈ components J F) (hCM : ∑ γ ∈ C, m γ ≤ M) :
    truncationCoeff J m M F = 0 := by
  classical
  obtain ⟨γ, hγ⟩ := (mem_components.1 hC).2.1.1
  have hγF := (mem_components.1 hC).1 hγ
  -- Pair `F'` with `insert γ F'`.
  rw [truncationCoeff, ← insert_erase hγF, sum_powerset_insert (notMem_erase γ F),
    ← sum_add_distrib]
  refine sum_eq_zero fun F' hF' ↦ ?_
  rw [mem_powerset] at hF'
  have h1 : γ ∉ F' := fun h ↦ notMem_erase γ F (hF' h)
  have h2 : HasSmallClusters J m M (insert γ F') ↔ HasSmallClusters J m M F' :=
    ⟨fun h ↦ h.mono (subset_insert _ _),
      fun h ↦ h.insert (hF'.trans (erase_subset _ _)) hC hCM hγ⟩
  have h3 : (insert γ (F.erase γ) \ F').card = (F.erase γ \ F').card + 1 := by
    rw [insert_sdiff_of_notMem _ h1, card_insert_of_notMem fun h ↦
      notMem_erase γ F (mem_sdiff.1 h).1]
  have h4 : insert γ (F.erase γ) \ insert γ F' = F.erase γ \ F' := by
    rw [insert_sdiff_insert, sdiff_insert_of_notMem (notMem_erase γ F)]
  simp only [h2, h3, h4]
  split_ifs
  · ring
  · rfl

theorem abs_truncationCoeff_le (J : Γ → Finset E) (m : Γ → ℕ) (M : ℕ) (F : Finset Γ) :
    |truncationCoeff J m M F| ≤ 2 ^ F.card := by
  classical
  calc _ ≤ ∑ F' ∈ F.powerset, |if HasSmallClusters J m M F' then (-1 : ℤ) ^ (F \ F').card else 0| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F' ∈ F.powerset, 1 := sum_le_sum fun F' _ ↦ by split_ifs <;> simp
    _ = 2 ^ F.card := by simp [card_powerset]

theorem truncationCoeff_empty (J : Γ → Finset E) (m : Γ → ℕ) (M : ℕ) :
    truncationCoeff J m M ∅ = 1 := by
  have h : HasSmallClusters J m M ∅ := fun C hC h ↦
    absurd (subset_empty.1 hC) h.1.ne_empty
  rw [truncationCoeff, powerset_empty, sum_singleton, ite_eq_left h]
  simp

open Classical in
/-- **The sum over the nonempty sets with large components only** is at most the exponential of the
sum over the large connected sets, minus one. -/
theorem sum_large_components_le {v : Γ → ℝ} (hv : ∀ γ ∈ s, 0 ≤ v γ) :
    ∑ F ∈ s.powerset.erase ∅ with ∀ C ∈ components J F, M < ∑ γ ∈ C, m γ, ∏ γ ∈ F, v γ ≤
      Real.exp (∑ C ∈ s.powerset with IsConnectedFamily J C ∧ M < ∑ γ ∈ C, m γ, ∏ γ ∈ C, v γ) -
        1 := by
  set 𝒞 := s.powerset.filter fun C ↦ IsConnectedFamily J C ∧ M < ∑ γ ∈ C, m γ
  have h0 : ∀ C ∈ 𝒞, 0 ≤ ∏ γ ∈ C, v γ := fun C hC ↦ prod_nonneg fun γ hγ ↦
    hv γ (mem_powerset.1 (mem_filter.1 hC).1 hγ)
  have h1 : ∑ 𝒮 ∈ 𝒞.powerset, ∏ C ∈ 𝒮, ∏ γ ∈ C, v γ ≤ Real.exp (∑ C ∈ 𝒞, ∏ γ ∈ C, v γ) := by
    rw [← prod_one_add, Real.exp_sum]
    refine prod_le_prod₀ (fun C hC ↦ by linarith [h0 C hC]) fun C _ ↦ ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  rw [← add_sum_erase _ _ (empty_mem_powerset 𝒞), prod_empty] at h1
  refine le_sub_iff_add_le'.2 (le_trans ?_ h1)
  gcongr
  have hinj : Set.InjOn (components J) (s.powerset.erase ∅ |>.filter fun F ↦
      ∀ C ∈ components J F, M < ∑ γ ∈ C, m γ) := fun F _ F' _ h ↦ by
    rw [← biUnion_components J F, h, biUnion_components]
  have hprod : ∀ F : Finset Γ, ∏ γ ∈ F, v γ = ∏ C ∈ components J F, ∏ γ ∈ C, v γ := fun F ↦ by
    conv_lhs => rw [← biUnion_components J F]
    exact prod_biUnion (pairwiseDisjoint_components J F)
  rw [sum_congr rfl fun F _ ↦ hprod F, ← sum_image (f := fun 𝒮 : Finset (Finset Γ) ↦
    ∏ C ∈ 𝒮, ∏ γ ∈ C, v γ) hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun 𝒮 h𝒮 ↦ ?_) fun 𝒮 h𝒮 _ ↦ prod_nonneg fun C hC ↦
    h0 C (mem_powerset.1 (mem_erase.1 h𝒮).2 hC)
  obtain ⟨F, hF, rfl⟩ := mem_image.1 h𝒮
  obtain ⟨hF1, hF2⟩ := mem_filter.1 hF
  obtain ⟨hF0, hFs⟩ := mem_erase.1 hF1
  rw [mem_powerset] at hFs
  refine mem_erase.2 ⟨fun h ↦ hF0 ?_, mem_powerset.2 fun C hC ↦ ?_⟩
  · rw [← biUnion_components J F, h, biUnion_empty]
  · obtain ⟨h2, h3, -⟩ := mem_components.1 hC
    exact mem_filter.2 ⟨mem_powerset.2 (h2.trans hFs), h3, hF2 C hC⟩

section Ring

variable {𝒜 : Type*} [CommRing 𝒜] {τ : Γ → 𝒜}

/-- A product of two monomials with an element in common vanishes. -/
theorem prod_mul_prod_eq_zero (hτ : ∀ γ ∈ s, τ γ ^ 2 = 0) (hF : F ⊆ s) (h : ¬ Disjoint F F') :
    (∏ γ ∈ F, τ γ) * ∏ γ ∈ F', τ γ = 0 := by
  obtain ⟨γ, h1, h2⟩ := not_disjoint_iff.1 h
  rw [← mul_prod_erase _ _ h1, ← mul_prod_erase _ _ h2, mul_mul_mul_comm, ← sq, hτ γ (hF h1),
    zero_mul]

open Classical in
/-- The truncated sum times `Π (1 - τ γ)`. -/
theorem truncated_sum_mul_prod (hτ : ∀ γ ∈ s, τ γ ^ 2 = 0) :
    (∑ F ∈ s.powerset with HasSmallClusters J m M F, ∏ γ ∈ F, τ γ) * ∏ γ ∈ s, (1 - τ γ) =
      ∑ F ∈ s.powerset, (truncationCoeff J m M F : 𝒜) * ∏ γ ∈ F, τ γ := by
  have h1 : ∏ γ ∈ s, (1 - τ γ) = ∑ H ∈ s.powerset, (-1) ^ H.card * ∏ γ ∈ H, τ γ := by
    simp_rw [sub_eq_add_neg, prod_one_add]
    refine sum_congr rfl fun H _ ↦ ?_
    rw [prod_neg]
  rw [h1, sum_filter, sum_mul_sum]
  simp_rw [truncationCoeff, Int.cast_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  -- Only the disjoint pairs contribute.
  have h2 : ∀ p ∈ (s.powerset.sigma fun _ ↦ s.powerset).filter
      (fun p : Σ _ : Finset Γ, Finset Γ ↦ ¬ Disjoint p.1 p.2),
      (if HasSmallClusters J m M p.1 then ∏ γ ∈ p.1, τ γ else 0) *
        ((-1) ^ p.2.card * ∏ γ ∈ p.2, τ γ) = 0 := fun p hp ↦ by
    obtain ⟨h3, h4⟩ := mem_filter.1 hp
    split_ifs
    · rw [mul_left_comm, prod_mul_prod_eq_zero hτ (mem_powerset.1 (mem_sigma.1 h3).1) h4, mul_zero]
    · rw [zero_mul]
  rw [← sum_filter_add_sum_filter_not _ fun p : Σ _ : Finset Γ, Finset Γ ↦ Disjoint p.1 p.2,
    sum_eq_zero h2, add_zero]
  refine sum_bij' (fun p _ ↦ (⟨p.1 ∪ p.2, p.1⟩ : Σ _ : Finset Γ, Finset Γ))
    (fun p _ ↦ (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset Γ, Finset Γ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h3, -⟩ := mem_filter.1 hp
    obtain ⟨h4, h5⟩ := mem_sigma.1 h3
    exact mem_sigma.2 ⟨mem_powerset.2 (union_subset (mem_powerset.1 h4) (mem_powerset.1 h5)),
      mem_powerset.2 subset_union_left⟩
  · intro p hp
    obtain ⟨h4, h5⟩ := mem_sigma.1 hp
    rw [mem_powerset] at h4 h5
    exact mem_filter.2 ⟨mem_sigma.2 ⟨mem_powerset.2 (h5.trans h4),
      mem_powerset.2 (sdiff_subset.trans h4)⟩, disjoint_sdiff⟩
  · intro p hp
    have h3 := (mem_filter.1 hp).2
    simp only [union_sdiff_cancel_left h3]
  · intro p hp
    have h3 := mem_powerset.1 (mem_sigma.1 hp).2
    simp only [union_sdiff_of_subset h3]
  · intro p hp
    have h3 := (mem_filter.1 hp).2
    simp only [union_sdiff_cancel_left h3, prod_union h3]
    split_ifs
    · push_cast
      ring
    · simp

open Classical in
/-- **The truncation of a polymer expansion.** Let `τ γ ^ 2 = 0`. The sum of the products over the
sets all of whose connected subsets have size at most `M` is `G Π (1 + τ γ)`, with `G` near one: its
distance from one is at most `exp (Σ_C Π_{γ ∈ C} 2 ν (τ γ)) - 1`, the sum over the connected `C ⊆ s`
of size more than `M`. -/
theorem exists_mul_eq_truncated_sum (ν : RingSeminorm 𝒜) (hν : ν 1 ≤ 1)
    (hτ : ∀ γ ∈ s, τ γ ^ 2 = 0) (J : Γ → Finset E) (m : Γ → ℕ) (M : ℕ) :
    ∃ G : 𝒜, ∑ F ∈ s.powerset with HasSmallClusters J m M F, ∏ γ ∈ F, τ γ =
        G * ∏ γ ∈ s, (1 + τ γ) ∧
      ν (G - 1) ≤ Real.exp (∑ C ∈ s.powerset with IsConnectedFamily J C ∧ M < ∑ γ ∈ C, m γ,
        ∏ γ ∈ C, 2 * ν (τ γ)) - 1 := by
  refine ⟨(∑ F ∈ s.powerset with HasSmallClusters J m M F, ∏ γ ∈ F, τ γ) * ∏ γ ∈ s, (1 - τ γ),
    ?_, ?_⟩
  · rw [mul_assoc, ← prod_mul_distrib, prod_eq_one, mul_one]
    intro γ hγ
    linear_combination -hτ γ hγ
  have hprod : ∀ F : Finset Γ, ν (∏ γ ∈ F, τ γ) ≤ ∏ γ ∈ F, ν (τ γ) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simpa using hν
    | insert γ F hγ ih =>
      rw [prod_insert hγ, prod_insert hγ]
      exact (map_mul_le_mul ν _ _).trans (mul_le_mul_of_nonneg_left ih (apply_nonneg ν _))
  have hint : ∀ (k : ℕ) (z : ℤ) (x : 𝒜), |z| ≤ k → ν ((z : 𝒜) * x) ≤ k * ν x := fun k z x hz ↦ by
    have h1 : ∀ j : ℕ, ν ((j : 𝒜) * x) ≤ j * ν x := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.cast_succ, add_mul, one_mul, Nat.cast_succ, add_mul, one_mul]
        exact (map_add_le_add ν _ _).trans (by gcongr)
    have h2 : ν ((z : 𝒜) * x) = ν ((z.natAbs : 𝒜) * x) := by
      obtain h | h := Int.natAbs_eq z
      · conv_lhs => rw [h, Int.cast_natCast]
      · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, neg_mul, map_neg_eq_map]
    rw [h2]
    refine (h1 _).trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg ν _))
    rw [Int.abs_eq_natAbs] at hz
    exact_mod_cast hz
  rw [truncated_sum_mul_prod hτ, ← add_sum_erase _ _ (empty_mem_powerset s),
    truncationCoeff_empty, prod_empty, Int.cast_one, mul_one, add_sub_cancel_left]
  have h1 : ∀ F ∈ s.powerset.erase ∅, ν ((truncationCoeff J m M F : 𝒜) * ∏ γ ∈ F, τ γ) ≤
      if ∀ C ∈ components J F, M < ∑ γ ∈ C, m γ then ∏ γ ∈ F, 2 * ν (τ γ) else 0 := fun F _ ↦ by
    split_ifs with h
    · rw [prod_mul_distrib, prod_const]
      refine (hint (2 ^ F.card) _ _ (by exact_mod_cast abs_truncationCoeff_le J m M F)).trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left (hprod F) (by positivity)
    · push Not at h
      obtain ⟨C, hC, h2⟩ := h
      rw [truncationCoeff_eq_zero hC h2, Int.cast_zero, zero_mul, map_zero]
  calc _ ≤ ∑ F ∈ s.powerset.erase ∅, ν ((truncationCoeff J m M F : 𝒜) * ∏ γ ∈ F, τ γ) :=
        le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _
    _ ≤ ∑ F ∈ s.powerset.erase ∅, if ∀ C ∈ components J F, M < ∑ γ ∈ C, m γ then
          ∏ γ ∈ F, 2 * ν (τ γ) else 0 := sum_le_sum h1
    _ = ∑ F ∈ s.powerset.erase ∅ with ∀ C ∈ components J F, M < ∑ γ ∈ C, m γ,
          ∏ γ ∈ F, 2 * ν (τ γ) := (sum_filter _ _).symm
    _ ≤ _ := sum_large_components_le fun γ _ ↦ mul_nonneg zero_le_two (apply_nonneg ν _)

end Ring

end ManyBody
