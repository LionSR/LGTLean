/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolymerSums
import LGTLean.Net.PolymerTruncation
import LGTLean.Reduction.ProductVacuum.HardCoreGas

/-!
# A sum over sets of polymers as a gas of disjoint sets

Every `γ` in a finite family `s` of polymers has a nonempty finite set `J γ` of sites. Let `A C` be
numbers for the sets `C ⊆ s` of polymers with `A (K ∪ C) = A K * A C` whenever no polymer of `K`
has a site in common with one of `C`. Then the sum of `A C` over the sets `C ⊆ s` with sites
in `S` is the partition function of the gas of disjoint sets with the activities

`w I = Σ_C A C`, over the connected `C ⊆ s` whose set of sites is `I`

(`LGT.ProductVacuum.polymerSum_eq_gasPartition`). If `|A C| ≤ Π_{γ ∈ C} v γ` and

`Σ_{γ ∈ s, e ∈ J γ} v γ e^{2 a |J γ|} ≤ a` for every site `e`,

these activities are small in the sense of `LGT.ProductVacuum.IsSmallActivity`
(`LGT.ProductVacuum.isSmallActivity_polymerWeight`).

*Proof.* Both sides satisfy the same recursion: for a site `e`, either no polymer of `C` is at `e`,
or there is exactly one connected component of `C` at `e`. The bound is
`ManyBody.sum_connected_prod_le`.

This file mentions no gauge theory and no quantum mechanics; it belongs in QICLean.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace ProductVacuum

variable {Γ E : Type*} [DecidableEq Γ] [DecidableEq E] {J : Γ → Finset E} {s C K K' : Finset Γ}

/-- A connected part of `C` that no other polymer meets is a component. -/
theorem mem_components_union (hK : IsConnectedFamily J K)
    (h : Disjoint (K.biUnion J) (C.biUnion J)) : K ∈ components J (K ∪ C) := by
  refine mem_components.2 ⟨subset_union_left, hK, fun γ hγ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hγ
  exact (h.mono_right (subset_biUnion_of_mem J ((mem_union.1 h1).resolve_left h2))).symm

/-- There is at most one component at a site. -/
theorem eq_of_mem_components {e : E} (hK : K ∈ components J C) (hK' : K' ∈ components J C)
    (he : e ∈ K.biUnion J) (he' : e ∈ K'.biUnion J) : K = K' := by
  obtain ⟨γ, hγ, h1⟩ := mem_biUnion.1 he'
  by_contra hne
  refine disjoint_left.1 (pairwiseDisjoint_components J C hK hK' hne) (?_ : γ ∈ K) hγ
  by_contra h2
  exact disjoint_left.1 ((mem_components.1 hK).2.2 γ
    (mem_sdiff.2 ⟨(mem_components.1 hK').1 hγ, h2⟩)) h1 he

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The sum over the sets of polymers of `s` with sites in `S`. -/
def polymerSum (J : Γ → Finset E) (s : Finset Γ) (A : Finset Γ → 𝕜) (S : Finset E) : 𝕜 :=
  ∑ C ∈ s.powerset.filter (fun C ↦ C.biUnion J ⊆ S), A C

open Classical in
/-- **The activity of a set of sites**: the sum over the connected sets of polymers of `s` with
exactly these sites. -/
def polymerWeight (J : Γ → Finset E) (s : Finset Γ) (A : Finset Γ → 𝕜) (I : Finset E) : 𝕜 :=
  ∑ C ∈ s.powerset.filter (fun C ↦ IsConnectedFamily J C ∧ C.biUnion J = I), A C

variable {A : Finset Γ → 𝕜}

/-- The recursion of the sum: no polymer is at the site `e`, or exactly one component is. -/
private theorem polymerSum_eq_erase_add (hJ : ∀ γ ∈ s, (J γ).Nonempty)
    (hA : ∀ K ⊆ s, ∀ C ⊆ s, Disjoint (K.biUnion J) (C.biUnion J) → A (K ∪ C) = A K * A C)
    (S : Finset E) (e : E) : polymerSum J s A S = polymerSum J s A (S.erase e) +
      ∑ I ∈ S.powerset.filter (e ∈ ·), polymerWeight J s A I * polymerSum J s A (S \ I) := by
  classical
  rw [polymerSum, ← sum_filter_add_sum_filter_not _ fun C ↦ e ∉ C.biUnion J]
  congr 1
  · rw [polymerSum, filter_filter]
    exact sum_congr (filter_congr fun C _ ↦ subset_erase.symm) fun _ _ ↦ rfl
  set t := s.powerset.filter fun K ↦ IsConnectedFamily J K ∧ K.biUnion J ⊆ S ∧ e ∈ K.biUnion J
  have h1 : ∑ I ∈ S.powerset.filter (e ∈ ·), polymerWeight J s A I * polymerSum J s A (S \ I) =
      ∑ K ∈ t, A K * polymerSum J s A (S \ K.biUnion J) := by
    rw [← sum_fiberwise_of_maps_to (s := t) (t := S.powerset.filter (e ∈ ·))
      (g := fun K ↦ K.biUnion J) fun K hK ↦ ?_]
    · refine sum_congr rfl fun I hI ↦ ?_
      obtain ⟨h2, h3⟩ := mem_filter.1 hI
      rw [polymerWeight, sum_mul]
      refine sum_congr ?_ fun K hK ↦ by rw [(mem_filter.1 hK).2]
      ext K
      simp only [t, mem_filter]
      constructor
      · rintro ⟨h4, h5, rfl⟩
        exact ⟨⟨h4, h5, mem_powerset.1 h2, h3⟩, rfl⟩
      · rintro ⟨⟨h4, h5, -⟩, h6⟩
        exact ⟨h4, h5, h6⟩
    · obtain ⟨-, -, h2, h3⟩ := mem_filter.1 hK
      exact mem_filter.2 ⟨mem_powerset.2 h2, h3⟩
  rw [h1]
  simp_rw [polymerSum, mul_sum]
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ ↦ p.1 ∪ p.2) (fun p hp ↦ ?_) (fun p hp p' hp' h ↦ ?_) (fun C hC ↦ ?_)
    fun p hp ↦ ?_
  · obtain ⟨h2, h3⟩ := mem_sigma.1 hp
    obtain ⟨h4, h5, h6, h7⟩ := mem_filter.1 h2
    obtain ⟨h8, h9⟩ := mem_filter.1 h3
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2
      (union_subset (mem_powerset.1 h4) (mem_powerset.1 h8)), ?_⟩, not_not.2 ?_⟩
    · rw [union_biUnion]
      exact union_subset h6 (h9.trans sdiff_subset)
    · rw [union_biUnion]
      exact mem_union_left _ h7
  · obtain ⟨K, C⟩ := p
    obtain ⟨K', C'⟩ := p'
    obtain ⟨h2, h3⟩ := mem_sigma.1 hp
    obtain ⟨-, h5, -, h7⟩ := mem_filter.1 h2
    obtain ⟨h2', h3'⟩ := mem_sigma.1 hp'
    obtain ⟨-, h5', -, h7'⟩ := mem_filter.1 h2'
    have h8 := (subset_sdiff.1 (mem_filter.1 h3).2).2.symm
    have h8' := (subset_sdiff.1 (mem_filter.1 h3').2).2.symm
    dsimp only at h h5 h7 h5' h7' h8 h8'
    have h9 := mem_components_union h5 h8
    have h9' := mem_components_union h5' h8'
    rw [← h] at h9'
    obtain rfl := eq_of_mem_components h9 h9' h7 h7'
    have h10 : ∀ {C₁ C₂ : Finset Γ}, C₁ ⊆ s → Disjoint (K.biUnion J) (C₁.biUnion J) →
        K ∪ C₁ = K ∪ C₂ → C₁ ⊆ C₂ := fun {C₁ C₂} hs hd hu γ hγ ↦ by
      refine (mem_union.1 (hu ▸ mem_union_right K hγ : γ ∈ K ∪ C₂)).resolve_left fun hγK ↦ ?_
      obtain ⟨x, hx⟩ := hJ γ (hs hγ)
      exact disjoint_left.1 hd (mem_biUnion.2 ⟨γ, hγK, hx⟩) (mem_biUnion.2 ⟨γ, hγ, hx⟩)
    obtain rfl : C = C' := (h10 (mem_powerset.1 (mem_filter.1 h3).1) h8 h).antisymm
      (h10 (mem_powerset.1 (mem_filter.1 h3').1) h8' h.symm)
    rfl
  · obtain ⟨h2, h3⟩ := mem_filter.1 hC
    obtain ⟨h4, h5⟩ := mem_filter.1 h2
    obtain ⟨γ, hγ, h6⟩ := mem_biUnion.1 (not_not.1 h3)
    obtain ⟨K, hK, h7⟩ := exists_mem_components (J := J) hγ
    obtain ⟨h8, h9, h10⟩ := mem_components.1 hK
    refine ⟨⟨K, C \ K⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_powerset.2 (h8.trans (mem_powerset.1 h4)),
      h9, (biUnion_subset_biUnion_of_subset_left J h8).trans h5, mem_biUnion.2 ⟨γ, h7, h6⟩⟩,
      mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans (mem_powerset.1 h4)),
        subset_sdiff.2 ⟨(biUnion_subset_biUnion_of_subset_left J sdiff_subset).trans h5,
          (disjoint_biUnion_left _ _ _).2 h10⟩⟩⟩, union_sdiff_of_subset h8⟩
  · obtain ⟨h2, h3⟩ := mem_sigma.1 hp
    exact (hA _ (mem_powerset.1 (mem_filter.1 h2).1) _ (mem_powerset.1 (mem_filter.1 h3).1)
      (subset_sdiff.1 (mem_filter.1 h3).2).2.symm).symm

/-- **A sum over sets of polymers is the partition function of a gas of disjoint sets**, if the
numbers `A C` are multiplicative for sets of polymers without a common site. -/
theorem polymerSum_eq_gasPartition (hJ : ∀ γ ∈ s, (J γ).Nonempty) (h1 : A ∅ = 1)
    (hA : ∀ K ⊆ s, ∀ C ⊆ s, Disjoint (K.biUnion J) (C.biUnion J) → A (K ∪ C) = A K * A C)
    (S : Finset E) :
    polymerSum J s A S = gasPartition (polymerWeight J s A) S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · have h2 : s.powerset.filter (fun C ↦ C.biUnion J ⊆ ∅) = {∅} := by
        ext C
        rw [mem_filter, mem_singleton, mem_powerset]
        refine ⟨fun ⟨h3, h4⟩ ↦ eq_empty_of_forall_notMem fun γ hγ ↦ ?_, by rintro rfl; simp⟩
        obtain ⟨x, hx⟩ := hJ γ (h3 hγ)
        exact notMem_empty x (h4 (mem_biUnion.2 ⟨γ, hγ, hx⟩))
      rw [gasPartition_empty, polymerSum, h2, sum_singleton, h1]
    · rw [polymerSum_eq_erase_add hJ hA S e, gasPartition_eq_erase_add _ S e,
        ih _ (erase_ssubset he)]
      refine congrArg (_ + ·) (sum_congr rfl fun I hI ↦ ?_)
      obtain ⟨h2, h3⟩ := mem_filter.1 hI
      rw [ih _ (sdiff_ssubset (mem_powerset.1 h2) ⟨e, h3⟩)]

/-! ### Bounds -/

variable {v : Γ → ℝ} {a : ℝ}

/-- The other polymers of a connected set are rooted at the sites of one of them. -/
theorem isRootedFamily_erase (h : IsConnectedFamily J C) {γ : Γ} (hγ : γ ∈ C) :
    IsRootedFamily J (J γ) (C.erase γ) := fun U hU hne ↦ by
  have h1 : γ ∉ U := fun h1 ↦ notMem_erase γ C (hU h1)
  obtain ⟨δ, hδ, h2⟩ := h.2 U (hU.trans (erase_subset _ _)) hne fun h3 ↦ h1 (h3 ▸ hγ)
  refine ⟨δ, hδ, fun h3 ↦ h2 (h3.mono_right (biUnion_subset.2 fun x hx ↦ ?_))⟩
  obtain ⟨hxC, hxU⟩ := mem_sdiff.1 hx
  rcases eq_or_ne x γ with rfl | hne
  · exact subset_union_left
  · exact (subset_biUnion_of_mem J (mem_sdiff.2 ⟨mem_erase.2 ⟨hne, hxC⟩, hxU⟩)).trans
      subset_union_right

open Classical in
/-- **The connected sets that contain a given polymer `γ`** have total weight at most
`v γ e^{a |J γ|}`. -/
theorem sum_connected_mem_prod_le (hv : ∀ γ ∈ s, 0 ≤ v γ)
    (h : ∀ e, ∑ γ ∈ s with e ∈ J γ, v γ * Real.exp (a * (J γ).card) ≤ a) {γ : Γ} (hγ : γ ∈ s) :
    ∑ C ∈ s.powerset with IsConnectedFamily J C ∧ γ ∈ C, ∏ δ ∈ C, v δ ≤
      v γ * Real.exp (a * (J γ).card) := by
  have h1 := sum_rooted_prod_le hv h (J γ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (hv γ hγ))
  set t := s.powerset.filter fun C ↦ IsConnectedFamily J C ∧ γ ∈ C
  have hinj : Set.InjOn (fun C : Finset Γ ↦ C.erase γ) t := fun C hC C' hC' h2 ↦ by
    rw [← insert_erase (mem_filter.1 hC).2.2, ← insert_erase (mem_filter.1 hC').2.2]
    exact congrArg (insert γ) h2
  calc _ = ∑ F ∈ t.image fun C ↦ C.erase γ, v γ * ∏ δ ∈ F, v δ := by
        rw [sum_image hinj]
        exact sum_congr rfl fun C hC ↦ (mul_prod_erase C v (mem_filter.1 hC).2.2).symm
    _ ≤ ∑ F ∈ s.powerset with IsRootedFamily J (J γ) F, v γ * ∏ δ ∈ F, v δ := by
        refine sum_le_sum_of_subset_of_nonneg (fun F hF ↦ ?_) fun F hF _ ↦
          mul_nonneg (hv γ hγ) (prod_nonneg fun δ hδ ↦
            hv δ (mem_powerset.1 (mem_filter.1 hF).1 hδ))
        obtain ⟨C, hC, rfl⟩ := mem_image.1 hF
        obtain ⟨h2, h3, h4⟩ := mem_filter.1 hC
        exact mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans (mem_powerset.1 h2)),
          isRootedFamily_erase h3 h4⟩
    _ = _ := (mul_sum _ _ _).symm

omit [DecidableEq Γ] in
/-- The polymers with their weights multiplied by `e^{a |J γ|}`. -/
private theorem prod_mul_exp_le (hv : ∀ γ ∈ s, 0 ≤ v γ) (ha : 0 ≤ a) (hC : C ⊆ s) :
    (∏ γ ∈ C, v γ) * Real.exp (a * (C.biUnion J).card) ≤
      ∏ γ ∈ C, v γ * Real.exp (a * (J γ).card) := by
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha))
    (prod_nonneg fun γ hγ ↦ hv γ (hC hγ))
  exact_mod_cast card_biUnion_le

omit [DecidableEq Γ] in
private theorem weights_le (h : ∀ e, ∑ γ ∈ s with e ∈ J γ,
      v γ * Real.exp (2 * a * (J γ).card) ≤ a) (e : E) :
    ∑ γ ∈ s with e ∈ J γ, v γ * Real.exp (a * (J γ).card) * Real.exp (a * (J γ).card) ≤ a := by
  refine (sum_congr rfl fun γ _ ↦ ?_).trans_le (h e)
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- **The activities are small**: if `Σ_{γ ∈ s, e ∈ J γ} v γ e^{2 a |J γ|} ≤ a` for every site `e`,
the numbers `Σ_C Π_{γ ∈ C} v γ`, over the connected sets `C` with a given set of sites, satisfy the
condition of the gas of disjoint sets. -/
theorem isSmallActivity_polymerWeight (hv : ∀ γ ∈ s, 0 ≤ v γ) (ha : 0 ≤ a)
    (h : ∀ e, ∑ γ ∈ s with e ∈ J γ, v γ * Real.exp (2 * a * (J γ).card) ≤ a) (S : Finset E) :
    IsSmallActivity (polymerWeight J s fun C ↦ ∏ γ ∈ C, v γ) a S where
  nonneg I := by
    classical
    rw [polymerWeight]
    exact sum_nonneg fun C hC ↦ prod_nonneg fun γ hγ ↦
      hv γ (mem_powerset.1 (mem_filter.1 hC).1 hγ)
  sum_le e _ := by
    classical
    have h1 := sum_connected_prod_le (fun γ hγ ↦ mul_nonneg (hv γ hγ) (Real.exp_pos _).le)
      (weights_le h) e
    have h2 : 1 - Real.exp (-a) = Real.exp (-a) * (Real.exp a - 1) := by
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    set t := s.powerset.filter fun C ↦ IsConnectedFamily J C ∧ e ∈ C.biUnion J
    have h0 : ∀ C ∈ t, 0 ≤ (∏ γ ∈ C, v γ) * Real.exp (a * (C.biUnion J).card) := fun C hC ↦
      mul_nonneg (prod_nonneg fun γ hγ ↦ hv γ (mem_powerset.1 (mem_filter.1 hC).1 hγ))
        (Real.exp_pos _).le
    calc _ = Real.exp (-a) * ∑ I ∈ S.powerset.filter (e ∈ ·),
          ∑ C ∈ t.filter (fun C ↦ C.biUnion J = I),
            (∏ γ ∈ C, v γ) * Real.exp (a * (C.biUnion J).card) := by
          rw [mul_sum]
          refine sum_congr rfl fun I hI ↦ ?_
          rw [polymerWeight, sum_mul, mul_sum]
          refine sum_congr ?_ fun C hC ↦ ?_
          · ext C
            simp only [t, mem_filter]
            constructor
            · rintro ⟨h3, h4, rfl⟩
              exact ⟨⟨h3, h4, (mem_filter.1 hI).2⟩, rfl⟩
            · rintro ⟨⟨h3, h4, -⟩, h5⟩
              exact ⟨h3, h4, h5⟩
          · rw [(mem_filter.1 hC).2, mul_left_comm, ← Real.exp_add]
            ring_nf
      _ ≤ Real.exp (-a) * ∑ C ∈ t, (∏ γ ∈ C, v γ) * Real.exp (a * (C.biUnion J).card) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact sum_fiberwise_le_sum_of_sum_fiber_nonneg fun I _ ↦
            sum_nonneg fun C hC ↦ h0 C (mem_filter.1 hC).1
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun C hC ↦
          prod_mul_exp_le hv ha (mem_powerset.1 (mem_filter.1 hC).1)) (Real.exp_pos _).le

theorem norm_polymerWeight_le (hAv : ∀ C ⊆ s, ‖A C‖ ≤ ∏ γ ∈ C, v γ) (I : Finset E) :
    ‖polymerWeight J s A I‖ ≤ polymerWeight J s (fun C ↦ ∏ γ ∈ C, v γ) I := by
  classical
  rw [polymerWeight, polymerWeight]
  exact norm_sum_le_of_le _ fun C hC ↦ hAv C (mem_powerset.1 (mem_filter.1 hC).1)

/-- **Two sums over sets of polymers** with the same bound `|A C|, |A' C| ≤ Π_{γ ∈ C} v γ`, which
agree on the sets without a polymer of `B`: if `Σ_{γ ∈ s, e ∈ J γ} v γ e^{2 a |J γ|} ≤ a` for every
site `e`, then

`|Σ_C A' C| exp(-2 Σ_{γ ∈ B} v γ e^{2 a |J γ|}) ≤ |Σ_C A C|`.

The number of sites does not enter. -/
theorem exp_neg_mul_norm_polymerSum_le {A' : Finset Γ → 𝕜} {B : Finset Γ}
    (hJ : ∀ γ ∈ s, (J γ).Nonempty) (hv : ∀ γ ∈ s, 0 ≤ v γ) (ha : 0 ≤ a)
    (h : ∀ e, ∑ γ ∈ s with e ∈ J γ, v γ * Real.exp (2 * a * (J γ).card) ≤ a)
    (h1 : A ∅ = 1) (h1' : A' ∅ = 1)
    (hA : ∀ K ⊆ s, ∀ C ⊆ s, Disjoint (K.biUnion J) (C.biUnion J) → A (K ∪ C) = A K * A C)
    (hA' : ∀ K ⊆ s, ∀ C ⊆ s, Disjoint (K.biUnion J) (C.biUnion J) → A' (K ∪ C) = A' K * A' C)
    (hAv : ∀ C ⊆ s, ‖A C‖ ≤ ∏ γ ∈ C, v γ) (hAv' : ∀ C ⊆ s, ‖A' C‖ ≤ ∏ γ ∈ C, v γ)
    (hB : B ⊆ s) (hAB : ∀ C ⊆ s, Disjoint C B → A C = A' C) (S : Finset E) :
    Real.exp (-(2 * ∑ γ ∈ B, v γ * Real.exp (2 * a * (J γ).card))) * ‖polymerSum J s A' S‖ ≤
      ‖polymerSum J s A S‖ := by
  classical
  rw [polymerSum_eq_gasPartition hJ h1 hA, polymerSum_eq_gasPartition hJ h1' hA']
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _))
    ((isSmallActivity_polymerWeight hv ha h S).exp_neg_mul_norm_gasPartition_le
      (norm_polymerWeight_le hAv) (norm_polymerWeight_le hAv'))
  set v' : Γ → ℝ := fun γ ↦ v γ * Real.exp (a * (J γ).card)
  have hv' : ∀ γ ∈ s, 0 ≤ v' γ := fun γ hγ ↦ mul_nonneg (hv γ hγ) (Real.exp_pos _).le
  have hprod : ∀ C ⊆ s, 0 ≤ ∏ γ ∈ C, v' γ := fun C hC ↦ prod_nonneg fun γ hγ ↦ hv' γ (hC hγ)
  set t := s.powerset.filter fun C ↦ IsConnectedFamily J C
  have h2 : ∀ C ∈ t, ‖A C - A' C‖ * Real.exp (a * (C.biUnion J).card) ≤
      ∑ γ ∈ B, if γ ∈ C then 2 * ∏ δ ∈ C, v' δ else 0 := fun C hC ↦ by
    have hCs := mem_powerset.1 (mem_filter.1 hC).1
    have h3 : ∀ γ ∈ B, 0 ≤ if γ ∈ C then 2 * ∏ δ ∈ C, v' δ else 0 := fun γ _ ↦ by
      split_ifs
      · exact mul_nonneg zero_le_two (hprod C hCs)
      · exact le_rfl
    by_cases hCB : Disjoint C B
    · rw [hAB C hCs hCB, sub_self, norm_zero, zero_mul]
      exact sum_nonneg h3
    · obtain ⟨γ, hγC, hγB⟩ := not_disjoint_iff.1 hCB
      refine le_trans ?_ (single_le_sum h3 hγB)
      rw [ite_eq_left hγC]
      calc _ ≤ (2 * ∏ γ ∈ C, v γ) * Real.exp (a * (C.biUnion J).card) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            linarith [norm_sub_le (A C) (A' C), hAv C hCs, hAv' C hCs]
        _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (prod_mul_exp_le hv ha hCs) zero_le_two
  calc _ ≤ ∑ I ∈ S.powerset.erase ∅, ∑ C ∈ t.filter (fun C ↦ C.biUnion J = I),
        ‖A C - A' C‖ * Real.exp (a * (C.biUnion J).card) := by
        refine sum_le_sum fun I _ ↦ ?_
        rw [polymerWeight, polymerWeight, ← sum_sub_distrib, filter_filter]
        refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans_eq ?_
        rw [sum_mul]
        exact sum_congr rfl fun C hC ↦ by rw [(mem_filter.1 hC).2.2]
    _ ≤ ∑ C ∈ t, ‖A C - A' C‖ * Real.exp (a * (C.biUnion J).card) :=
        sum_fiberwise_le_sum_of_sum_fiber_nonneg fun I _ ↦
          sum_nonneg fun C _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ ∑ C ∈ t, ∑ γ ∈ B, if γ ∈ C then 2 * ∏ δ ∈ C, v' δ else 0 := sum_le_sum h2
    _ = 2 * ∑ γ ∈ B, ∑ C ∈ s.powerset with IsConnectedFamily J C ∧ γ ∈ C, ∏ δ ∈ C, v' δ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun γ _ ↦ ?_
        rw [← sum_filter, filter_filter, mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun γ hγ ↦ ?_) zero_le_two
        refine (sum_connected_mem_prod_le hv' (weights_le h) (hB hγ)).trans_eq ?_
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

end ProductVacuum

end LGT

end
