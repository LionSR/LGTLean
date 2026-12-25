/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolymerTruncation

/-!
# Families of polymers as sets of disjoint clusters

Let every polymer `γ` of a finite family `s` have a nonempty finite set `J γ` of sites. A set
`F ⊆ s` is the same as the set of its connected components, which are connected sets with pairwise
disjoint sites. So a sum over the sets `F` whose connected subsets have size at most `M`, of a
product over the components of `F`, is a sum over the sets of pairwise disjoint sets of sites, of
products of the sums over the clusters with given sites
(`ManyBody.sum_hasSmallClusters_prod_components`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

namespace ManyBody

variable {Γ E : Type*} [DecidableEq Γ] [DecidableEq E] {J : Γ → Finset E}
  {s F C C' : Finset Γ} {m : Γ → ℕ} {M : ℕ}

open Classical in
/-- **The clusters** of size at most `M`: the connected subsets of `s` of size at most `M`. -/
noncomputable def smallClusters (J : Γ → Finset E) (m : Γ → ℕ) (M : ℕ) (s : Finset Γ) :
    Finset (Finset Γ) :=
  s.powerset.filter fun C ↦ IsConnectedFamily J C ∧ ∑ γ ∈ C, m γ ≤ M

theorem mem_smallClusters : C ∈ smallClusters J m M s ↔
    C ⊆ s ∧ IsConnectedFamily J C ∧ ∑ γ ∈ C, m γ ≤ M := by
  simp [smallClusters]

/-- The sites of a set of polymers. -/
abbrev sitesOf (J : Γ → Finset E) (C : Finset Γ) : Finset E := C.biUnion J

/-- The sites of different components are disjoint. -/
theorem disjoint_sitesOf_components (hC : C ∈ components J F) (hC' : C' ∈ components J F)
    (hne : C ≠ C') : Disjoint (sitesOf J C) (sitesOf J C') := by
  obtain ⟨h1, -, h2⟩ := mem_components.1 hC'
  refine (disjoint_biUnion_left _ _ _).2 fun γ hγ ↦ h2 γ (mem_sdiff.2
    ⟨(mem_components.1 hC).1 hγ, fun h3 ↦ ?_⟩)
  exact disjoint_left.1 (pairwiseDisjoint_components J F (mem_coe.2 hC) (mem_coe.2 hC') hne) hγ h3

/-- The components of a union of connected sets with disjoint sites are these sets. -/
theorem components_biUnion {𝒮 : Finset (Finset Γ)} (h : ∀ C ∈ 𝒮, IsConnectedFamily J C)
    (hd : (𝒮 : Set (Finset Γ)).PairwiseDisjoint (sitesOf J)) :
    components J (𝒮.biUnion id) = 𝒮 := by
  have key : ∀ C ∈ 𝒮, C ∈ components J (𝒮.biUnion id) := fun C hC ↦ by
    refine mem_components.2 ⟨subset_biUnion_of_mem id hC, h C hC, fun γ hγ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hγ
    obtain ⟨C', hC', h3⟩ := mem_biUnion.1 h1
    have h4 : C' ≠ C := fun h5 ↦ h2 (h5 ▸ h3)
    exact (hd (mem_coe.2 hC') (mem_coe.2 hC) h4).mono_left (subset_biUnion_of_mem J h3)
  refine Subset.antisymm (fun C hC ↦ ?_) key
  obtain ⟨h1, h2, -⟩ := mem_components.1 hC
  obtain ⟨γ, hγ⟩ := h2.1
  obtain ⟨C', hC', h3⟩ := mem_biUnion.1 (h1 hγ)
  have h4 : C = C' := by
    by_contra h5
    exact disjoint_left.1 (pairwiseDisjoint_components J _ (mem_coe.2 hC)
      (mem_coe.2 (key C' hC')) h5) hγ h3
  exact h4 ▸ hC'

/-- The connected subsets are small if and only if the components are. -/
theorem hasSmallClusters_iff : HasSmallClusters J m M F ↔
    ∀ C ∈ components J F, ∑ γ ∈ C, m γ ≤ M := by
  refine ⟨fun h C hC ↦ h C (mem_components.1 hC).1 (mem_components.1 hC).2.1, fun h C hC h1 ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := h1.1
  obtain ⟨C', hC', h2⟩ := exists_mem_components (J := J) (hC hγ)
  exact (sum_le_sum_of_subset (h1.subset_component hC hC' ⟨γ, mem_inter.2 ⟨hγ, h2⟩⟩)).trans
    (h C' hC')

theorem sitesOf_components : (components J F).biUnion (sitesOf J) = sitesOf J F := by
  conv_rhs => rw [sitesOf, ← biUnion_components J F, biUnion_biUnion]
  rfl

variable {𝕜 : Type*} [CommSemiring 𝕜]

open Classical in
/-- **A sum over sets of polymers as a sum over sets of disjoint clusters.** The factor `a` depends
on the sites only. -/
theorem sum_hasSmallClusters_eq_sum_clusters (a : Finset E → 𝕜) (w : Finset Γ → 𝕜) :
    ∑ F ∈ s.powerset with HasSmallClusters J m M F, a (sitesOf J F) * ∏ C ∈ components J F, w C =
      ∑ 𝒮 ∈ (smallClusters J m M s).powerset.filter
        fun 𝒮 : Finset (Finset Γ) ↦ (𝒮 : Set (Finset Γ)).PairwiseDisjoint (sitesOf J),
          a (𝒮.biUnion (sitesOf J)) * ∏ C ∈ 𝒮, w C := by
  have hc : ∀ 𝒮 ∈ (smallClusters J m M s).powerset.filter
      (fun 𝒮 : Finset (Finset Γ) ↦ (𝒮 : Set (Finset Γ)).PairwiseDisjoint (sitesOf J)),
      components J (𝒮.biUnion id) = 𝒮 := fun 𝒮 h𝒮 ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 h𝒮
    have h3 : ∀ C ∈ 𝒮, C ∈ smallClusters J m M s := fun C hC ↦ mem_powerset.1 h1 hC
    exact components_biUnion (fun C hC ↦ (mem_smallClusters.1 (h3 C hC)).2.1) h2
  refine sum_bij' (fun F _ ↦ components J F) (fun 𝒮 _ ↦ 𝒮.biUnion id) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨h1, h2⟩ := mem_filter.1 hF
    refine mem_filter.2 ⟨mem_powerset.2 fun C hC ↦ mem_smallClusters.2 ?_,
      fun C hC C' hC' hne ↦ disjoint_sitesOf_components (mem_coe.1 hC) (mem_coe.1 hC') hne⟩
    obtain ⟨h3, h4, -⟩ := mem_components.1 hC
    exact ⟨h3.trans (mem_powerset.1 h1), h4, h2 C h3 h4⟩
  · intro 𝒮 h𝒮
    have h1 := hc 𝒮 h𝒮
    have h2 := mem_powerset.1 (mem_filter.1 h𝒮).1
    refine mem_filter.2 ⟨mem_powerset.2 (biUnion_subset.2 fun C hC ↦
      (mem_smallClusters.1 (h2 hC)).1), hasSmallClusters_iff.2 fun C hC ↦ ?_⟩
    rw [h1] at hC
    exact (mem_smallClusters.1 (h2 hC)).2.2
  · exact fun F _ ↦ biUnion_components J F
  · exact fun 𝒮 h𝒮 ↦ hc 𝒮 h𝒮
  · exact fun F _ ↦ by rw [sitesOf_components]

open Classical in
/-- **A sum over sets of disjoint clusters, grouped by the sites of the clusters.** -/
theorem sum_clusters_eq_sum_sites {𝒞 : Finset (Finset Γ)} (h𝒞 : ∀ C ∈ 𝒞, (sitesOf J C).Nonempty)
    (a : Finset E → 𝕜) (w : Finset Γ → 𝕜) :
    ∑ 𝒮 ∈ 𝒞.powerset.filter
        fun 𝒮 : Finset (Finset Γ) ↦ (𝒮 : Set (Finset Γ)).PairwiseDisjoint (sitesOf J),
          a (𝒮.biUnion (sitesOf J)) * ∏ C ∈ 𝒮, w C =
      ∑ 𝒥 ∈ (𝒞.image (sitesOf J)).powerset.filter
        fun 𝒥 : Finset (Finset E) ↦ (𝒥 : Set (Finset E)).PairwiseDisjoint id,
          a (𝒥.biUnion id) * ∏ A ∈ 𝒥, ∑ C ∈ 𝒞 with sitesOf J C = A, w C := by
  have hinj : ∀ 𝒮 ∈ 𝒞.powerset.filter
      (fun 𝒮 : Finset (Finset Γ) ↦ (𝒮 : Set (Finset Γ)).PairwiseDisjoint (sitesOf J)),
      Set.InjOn (sitesOf J) (𝒮 : Set (Finset Γ)) := fun 𝒮 h𝒮 C hC C' hC' h ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 h𝒮
    by_contra hne
    have h3 : Disjoint (sitesOf J C) (sitesOf J C') := h2 hC hC' hne
    rw [h, disjoint_self_iff_empty] at h3
    exact (h𝒞 C' (mem_powerset.1 h1 hC')).ne_empty h3
  have hmaps : ∀ 𝒮 ∈ 𝒞.powerset.filter
      (fun 𝒮 : Finset (Finset Γ) ↦ (𝒮 : Set (Finset Γ)).PairwiseDisjoint (sitesOf J)),
      𝒮.image (sitesOf J) ∈ (𝒞.image (sitesOf J)).powerset.filter
        fun 𝒥 : Finset (Finset E) ↦ (𝒥 : Set (Finset E)).PairwiseDisjoint id := fun 𝒮 h𝒮 ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 h𝒮
    refine mem_filter.2 ⟨mem_powerset.2 (image_subset_image (mem_powerset.1 h1)), ?_⟩
    intro A hA A' hA' hne
    obtain ⟨C, hC, rfl⟩ := mem_image.1 (mem_coe.1 hA)
    obtain ⟨C', hC', rfl⟩ := mem_image.1 (mem_coe.1 hA')
    exact h2 (mem_coe.2 hC) (mem_coe.2 hC') fun h3 ↦ hne (h3 ▸ rfl)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun 𝒥 h𝒥 ↦ ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 h𝒥
  rw [prod_sum, mul_sum]
  -- The set `𝒮` is the choice of a cluster for every element of `𝒥`.
  have hpi : ∀ p ∈ 𝒥.pi (fun A ↦ 𝒞.filter fun C ↦ sitesOf J C = A), ∀ (A : Finset E) (hA : A ∈ 𝒥),
      p A hA ∈ 𝒞 ∧ sitesOf J (p A hA) = A := fun p hp A hA ↦ mem_filter.1 (mem_pi.1 hp A hA)
  have himg : ∀ p ∈ 𝒥.pi (fun A ↦ 𝒞.filter fun C ↦ sitesOf J C = A),
      (𝒥.attach.image fun A ↦ p A.val A.property).image (sitesOf J) = 𝒥 := fun p hp ↦ by
    rw [image_image]
    ext A
    simp only [mem_image, mem_attach, true_and, Function.comp_apply, Subtype.exists]
    constructor
    · rintro ⟨B, hB, rfl⟩
      rwa [(hpi p hp B hB).2]
    · exact fun hA ↦ ⟨A, hA, (hpi p hp A hA).2⟩
  refine (sum_bij (fun (p : (A : Finset E) → A ∈ 𝒥 → Finset Γ) _ ↦
    𝒥.attach.image fun A ↦ p A.val A.property) ?_ ?_ ?_ ?_).symm
  · intro p hp
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 fun C hC ↦ ?_, ?_⟩, himg p hp⟩
    · obtain ⟨A, -, rfl⟩ := mem_image.1 hC
      exact (hpi p hp A.val A.property).1
    · intro C hC C' hC' hne
      obtain ⟨A, -, rfl⟩ := mem_image.1 (mem_coe.1 hC)
      obtain ⟨B, -, rfl⟩ := mem_image.1 (mem_coe.1 hC')
      change Disjoint (sitesOf J _) (sitesOf J _)
      rw [(hpi p hp A.val A.property).2, (hpi p hp B.val B.property).2]
      exact h2 (mem_coe.2 A.property) (mem_coe.2 B.property) fun h3 ↦ hne (by rw [Subtype.ext h3])
  · intro p hp q hq h
    funext A hA
    have h3 : p A hA ∈ 𝒥.attach.image fun A ↦ q A.val A.property :=
      h ▸ mem_image_of_mem _ (mem_attach 𝒥 ⟨A, hA⟩)
    obtain ⟨B, -, h4⟩ := mem_image.1 h3
    have h5 : B.val = A := by
      rw [← (hpi q hq B.val B.property).2, h4, (hpi p hp A hA).2]
    obtain ⟨B, hB⟩ := B
    subst h5
    exact h4.symm
  · intro 𝒮 h𝒮
    obtain ⟨h3, h4⟩ := mem_filter.1 h𝒮
    obtain ⟨h5, -⟩ := mem_filter.1 h3
    have h6 : ∀ A ∈ 𝒥, ∃ C ∈ 𝒮, sitesOf J C = A := fun A hA ↦ mem_image.1 (h4 ▸ hA)
    choose p hp1 hp2 using h6
    refine ⟨p, mem_pi.2 fun A hA ↦ mem_filter.2 ⟨mem_powerset.1 h5 (hp1 A hA), hp2 A hA⟩, ?_⟩
    ext C
    simp only [mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact hp1 A hA
    · intro hC
      have h7 : sitesOf J C ∈ 𝒥 := h4 ▸ mem_image_of_mem _ hC
      exact ⟨_, h7, hinj 𝒮 h3 (mem_coe.2 (hp1 _ h7)) (mem_coe.2 hC) (hp2 _ h7)⟩
  · intro p hp
    have h3 : Set.InjOn (fun A : {A // A ∈ 𝒥} ↦ p A.val A.property) (𝒥.attach : Set _) :=
      fun A _ B _ h ↦ Subtype.ext (by
        rw [← (hpi p hp A.val A.property).2, ← (hpi p hp B.val B.property).2]
        exact congrArg (sitesOf J) h)
    have h4 : (𝒥.attach.image fun A ↦ p A.val A.property).biUnion (sitesOf J) =
        𝒥.biUnion id := by
      conv_rhs => rw [← himg p hp]
      rw [image_biUnion, image_biUnion, image_biUnion]
      rfl
    rw [h4, prod_image h3]

open Classical in
/-- **A sum over sets of polymers with small clusters as a sum over sets of pairwise disjoint sets
of sites.** The summand is a product over the connected components, times a function `a` of the
sites. -/
theorem sum_hasSmallClusters_prod_components (hJ : ∀ γ ∈ s, (J γ).Nonempty) (a : Finset E → 𝕜)
    (w : Finset Γ → 𝕜) :
    ∑ F ∈ s.powerset with HasSmallClusters J m M F, a (sitesOf J F) * ∏ C ∈ components J F, w C =
      ∑ 𝒥 ∈ ((smallClusters J m M s).image (sitesOf J)).powerset.filter
        fun 𝒥 : Finset (Finset E) ↦ (𝒥 : Set (Finset E)).PairwiseDisjoint id,
          a (𝒥.biUnion id) * ∏ A ∈ 𝒥, ∑ C ∈ smallClusters J m M s with sitesOf J C = A, w C := by
  rw [sum_hasSmallClusters_eq_sum_clusters, sum_clusters_eq_sum_sites fun C hC ↦ ?_]
  obtain ⟨h1, h2, -⟩ := mem_smallClusters.1 hC
  obtain ⟨γ, hγ⟩ := h2.1
  exact (hJ γ (h1 hγ)).mono (subset_biUnion_of_mem J hγ)

end ManyBody
