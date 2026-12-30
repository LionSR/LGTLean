/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Packing occupied parts of interactions

Mark sites `M i` within each support `S i`. On a set of excited sites
`J`, count a largest family of occupied marks so far apart that no
interaction meets two members. Changing the occupation on one interaction
can destroy at most one member. Filling its marks far from other occupied
ones increases the count. This integer is useful as an
exponent in a weighted norm when the cost of creating and removing an excitation
is asymmetric.
-/

open Finset

noncomputable section

namespace LGT.ProductVacuum

variable {E ι : Type*} [DecidableEq E] [Fintype ι] (S : ι → Finset E)

/-- The interaction terms that meet a set of sites. -/
def meeting (J : Finset E) : Finset ι := univ.filter fun i ↦ ∃ e ∈ S i, e ∈ J

theorem mem_meeting {J : Finset E} {i : ι} :
    i ∈ meeting S J ↔ ∃ e ∈ S i, e ∈ J := by simp [meeting]

/-- Terms that meet some interaction touching `B`. -/
def nearbyTerms [DecidableEq ι] (B : Finset E) : Finset ι :=
  (meeting S B).biUnion fun j ↦ meeting S (S j)

section Nearby

variable [DecidableEq ι]

theorem mem_nearbyTerms {B : Finset E} {i : ι} :
    i ∈ nearbyTerms S B ↔ ∃ j ∈ meeting S B, j ∈ meeting S (S i) := by
  simp only [nearbyTerms, mem_biUnion, mem_meeting]
  exact exists_congr fun j ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦ and_comm

theorem meeting_subset_nearbyTerms (B : Finset E) : meeting S B ⊆ nearbyTerms S B := by
  intro i hi
  obtain ⟨e, he, _⟩ := (mem_meeting S).mp hi
  exact (mem_nearbyTerms S).mpr ⟨i, hi, (mem_meeting S).mpr ⟨e, he, he⟩⟩

theorem card_nearbyTerms_le {k d : ℕ} (hk : ∀ i, (S i).card ≤ k)
    (hd : ∀ J, (meeting S J).card ≤ d * J.card) (B : Finset E) :
    (nearbyTerms S B).card ≤ d * B.card * (d * k) := by
  refine (card_biUnion_le_card_mul _ _ (d * k) (fun i _ ↦ ?_)).trans
    (Nat.mul_le_mul_right _ (hd B))
  exact (hd _).trans (Nat.mul_le_mul_left _ (hk i))

end Nearby

variable (M : ι → Finset E)

private def Packed (J : Finset E) (p : Finset ι) : Prop :=
  (∀ j ∈ p, M j ⊆ J) ∧ ∀ j ∈ p, ∀ k ∈ p, j ≠ k →
    Disjoint (meeting S (M j)) (meeting S (M k))

private theorem exists_largest (J : Finset E) :
    ∃ p, Packed S M J p ∧ ∀ t, Packed S M J t → t.card ≤ p.card := by
  classical
  let F := univ.filter (Packed S M J)
  have h : ∅ ∈ F := by simp [F, Packed]
  obtain ⟨p, hp, hmax⟩ := exists_max_image F card ⟨_, h⟩
  exact ⟨p, (mem_filter.mp hp).2, fun t ht ↦ hmax t (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

/-- Maximum number of occupied marks with disjoint neighborhoods. -/
def packingNumber (J : Finset E) : ℕ := (exists_largest S M J).choose.card

private theorem packingNumber_spec (J : Finset E) :
    ∃ p, Packed S M J p ∧ p.card = packingNumber S M J ∧
      ∀ t, Packed S M J t → t.card ≤ packingNumber S M J := by
  obtain ⟨h, hmax⟩ := (exists_largest S M J).choose_spec
  exact ⟨_, h, rfl, hmax⟩

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- An interaction can destroy at most one member of a packing. -/
theorem packingNumber_le_add_one {J K : Finset E} {i : ι} (h : J \ S i ⊆ K) :
    packingNumber S M J ≤ packingNumber S M K + 1 := by
  classical
  obtain ⟨p, hp, he, _⟩ := packingNumber_spec S M J
  obtain ⟨_, _, _, hmax⟩ := packingNumber_spec S M K
  have keep (j : ι) (hj : j ∈ p) (hn : i ∉ meeting S (M j)) : M j ⊆ K :=
    fun e he ↦ h (mem_sdiff.mpr ⟨hp.1 j hj he, fun hi ↦ hn ((mem_meeting S).mpr ⟨e, hi, he⟩)⟩)
  by_cases hit : ∃ j ∈ p, i ∈ meeting S (M j)
  · obtain ⟨j, hj, hi⟩ := hit
    rw [← he, ← card_erase_add_one hj]
    refine Nat.succ_le_succ (hmax _ ⟨fun k hk ↦ ?_, fun l hl k hk ↦
      hp.2 _ (mem_of_mem_erase hl) _ (mem_of_mem_erase hk)⟩)
    obtain ⟨hne, hk'⟩ := mem_erase.mp hk
    exact keep k hk' (disjoint_left.mp (hp.2 _ hk' _ hj hne) · hi)
  rw [← he]
  exact (hmax p ⟨fun j hj ↦ keep j hj fun hi ↦ hit ⟨j, hj, hi⟩, hp.2⟩).trans (Nat.le_succ _)

/-- A term away from the occupied marks preserves the packing. If the
output contains its entire marked part, the packing increases by at least one. -/
theorem packingNumber_growth {J B : Finset E} {i : ι}
    (hb : ∀ j, M j ⊆ J → M j ⊆ B) (hi : i ∉ nearbyTerms S B)
    (hsub : M i ⊆ S i) (hne : (M i).Nonempty) :
    ∀ K : Finset E, J \ S i ⊆ K → packingNumber S M J ≤ packingNumber S M K ∧
      (M i ⊆ K → packingNumber S M J + 1 ≤ packingNumber S M K) := by
  obtain ⟨p, hp, he, _⟩ := packingNumber_spec S M J
  have hmeet : meeting S (M i) ⊆ meeting S (S i) := by
    intro t ht
    obtain ⟨e, he, he'⟩ := (mem_meeting S).mp ht
    exact (mem_meeting S).mpr ⟨e, he, hsub he'⟩
  have hd (j : ι) (hj : j ∈ p) : Disjoint (meeting S (M i)) (meeting S (M j)) := by
    refine disjoint_left.mpr fun t hit hjt ↦ ?_
    obtain ⟨e, het, hej⟩ := (mem_meeting S).mp hjt
    exact hi ((mem_nearbyTerms S).mpr
      ⟨t, (mem_meeting S).mpr ⟨e, het, hb j (hp.1 j hj) hej⟩, hmeet hit⟩)
  obtain ⟨e, he'⟩ := hne
  have hii := (mem_meeting S (J := M i) (i := i)).mpr ⟨e, hsub he', he'⟩
  have hn : i ∉ p := fun h ↦ disjoint_left.mp (hd _ h) hii hii
  intro K h
  obtain ⟨_, _, _, hmax⟩ := packingNumber_spec S M K
  have keep (j : ι) (hj : j ∈ p) : M j ⊆ K := fun x hx ↦ h (mem_sdiff.mpr
    ⟨hp.1 j hj hx, fun hxi ↦ disjoint_left.mp (hd _ hj) hii ((mem_meeting S).mpr ⟨x, hxi, hx⟩)⟩)
  rw [← he]
  refine ⟨hmax p ⟨keep, hp.2⟩, fun hsub ↦ ?_⟩
  rw [← card_insert_of_notMem hn]
  refine hmax _ ⟨?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | h'
    · exact hsub
    exact keep _ h'
  intro j hj k hk hne
  rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk'
  · exact (hne rfl).elim
  · exact hd _ hk'
  · exact (hd _ hj').symm
  exact hp.2 _ hj' _ hk' hne

end LGT.ProductVacuum
