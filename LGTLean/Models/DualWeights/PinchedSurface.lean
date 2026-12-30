/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.SelectedResolution
import LGTLean.Models.DualWeights.UnitaryBalance
import LGTLean.Models.DualWeights.WeightReality

/-!
# A surface with one four-face link

Take the boundary of five cubes at `000, 001, 010, 101, 110`. Only the
link from `111` to `211` has four incident boundary faces. One endpoint
pairs the faces around the occupied sectors and the other around the empty
ones. Cutting that link and gluing along ordinary links produces a single
trace of a square. The two possible blocks have opposite signs in every rank.
-/

open Finset MeasureTheory

noncomputable section

namespace LGT.DualWeights.Pinch

variable {N d L : ℕ}

abbrev Edge := Label3 × Fin 3

/-- The two colors at the contact can be paired in two ways. -/
def contact : Edge := (13, 0)

def firstFace : Face3 := ((4, ⟨(0, 2), by decide⟩), true)

/-- Each face after the first comes with its gluing edge and direction. -/
def steps : List (Face3 × Edge × Bool) :=
  [(((1, ⟨(1, 2), by decide⟩), true), ((4, 2), false)),
    (((10, ⟨(0, 1), by decide⟩), false), ((10, 1), false)),
    (((5, ⟨(1, 2), by decide⟩), true), ((5, 2), true)),
    (((10, ⟨(0, 2), by decide⟩), true), ((10, 0), false)),
    (((11, ⟨(1, 2), by decide⟩), true), ((11, 2), true)),
    (((13, ⟨(0, 2), by decide⟩), false), ((14, 2), true)),
    (((7, ⟨(0, 2), by decide⟩), false), ((8, 2), true)),
    (((13, ⟨(0, 1), by decide⟩), true), ((14, 1), false)),
    (((0, ⟨(0, 1), by decide⟩), false), ((1, 1), true)),
    (((6, ⟨(0, 2), by decide⟩), false), ((7, 2), true)),
    (((19, ⟨(0, 1), by decide⟩), true), ((22, 0), true)),
    (((4, ⟨(0, 1), by decide⟩), false), ((7, 0), false)),
    (((0, ⟨(1, 2), by decide⟩), false), ((0, 1), true)),
    (((0, ⟨(0, 2), by decide⟩), true), ((1, 2), false)),
    (((3, ⟨(0, 1), by decide⟩), false), ((4, 1), true)),
    (((3, ⟨(1, 2), by decide⟩), false), ((6, 2), true)),
    (((9, ⟨(0, 2), by decide⟩), true), ((9, 0), false)),
    (((9, ⟨(1, 2), by decide⟩), false), ((9, 1), true)),
    (((18, ⟨(0, 1), by decide⟩), true), ((18, 0), false)),
    (((12, ⟨(0, 2), by decide⟩), false), ((13, 2), true)),
    (((12, ⟨(0, 1), by decide⟩), true), ((13, 1), false))]

def faces : List Face3 := firstFace :: steps.map Prod.fst

private def six (v : Label3) : List Face3 :=
  [((shift3 v 2, ⟨(0, 1), by decide⟩), true), ((v, ⟨(0, 1), by decide⟩), false),
    ((shift3 v 0, ⟨(1, 2), by decide⟩), true), ((v, ⟨(1, 2), by decide⟩), false),
    ((shift3 v 1, ⟨(0, 2), by decide⟩), false), ((v, ⟨(0, 2), by decide⟩), true)]

/-- The list is the boundary of the five cubes after removing the pairs
of internal faces. A site `(x,y,z)` has label `x + 3y + 9z`. -/
theorem five_cubes :
    let allFaces := ([0, 9, 3, 10, 4] : List Label3).flatMap six
    faces.Perm (allFaces.filter fun p ↦ (p.1, !p.2) ∉ allFaces) := by
  decide +kernel

private theorem faces_nodup : (faces.map Prod.fst).Nodup := by decide +kernel

theorem in_box :
    ∀ f ∈ faces, digit3 f.1.1 f.1.2.val.1 < 2 ∧ digit3 f.1.1 f.1.2.val.2 < 2 := by
  decide +kernel

/-- Strand lists in the two directions, including the contact twice each. -/
def strands (b : Bool) : List Edge :=
  faces.flatMap fun f ↦
    ((List.finRange 4).filter fun k ↦ isForward f.2 k == b).map (side3 f.1)

theorem balance : (strands true).Perm (strands false) := by decide +kernel

private theorem strand_counts : ∀ e, (strands true).count e ≤ if e = contact then 2 else 1 := by
  decide +kernel

/-- Give each oriented face of the surface multiplicity one. -/
def embed (hd : 3 ≤ d) (L : ℕ) (f : Face3) : Oriented d L :=
  (plaquette3 hd L f.1, f.2)

def occupation (hd : 3 ≤ d) (L : ℕ) : Occupations d L :=
  fun q ↦ (faces.map (embed hd L)).count q

private theorem embed_injective (hd : 3 ≤ d) (hL : 3 ≤ L) :
    Function.Injective (fun f ↦ plaquette3 hd L f) := by
  intro p q he
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp he
  obtain ⟨h₃, h₄⟩ := Prod.ext_iff.mp (congrArg Subtype.val h₂)
  exact Prod.ext (site3_injective hd hL h₁) (Subtype.ext (Prod.ext
    (Fin.castLE_injective hd h₃) (Fin.castLE_injective hd h₄)))

/-- Each unoriented plaquette occurs at most once. -/
theorem total_le (hd : 3 ≤ d) (hL : 3 ≤ L) (p : Plaquette d L) :
    occupation hd L (p, true) + occupation hd L (p, false) ≤ 1 := by
  have hn : ((faces.map (embed hd L)).map Prod.fst).Nodup := by
    simpa only [List.map_map, Function.comp_def, embed] using
      faces_nodup.map (embed_injective hd hL)
  exact total_count_le hn p

variable [NeZero L]

theorem prod_occupation {M : Type*} [CommMonoid M] (hd : 3 ≤ d) (F : Oriented d L → M) :
    ∏ q, F q ^ occupation hd L q = (faces.map fun f ↦ F (embed hd L f)).prod := by
  let s := faces.map (embed hd L)
  change (∏ q, F q ^ s.count q) = _
  have h := Finset.prod_list_map_count s F
  rw [show (instBEqOfDecidableEq : BEq (Oriented d L)) = instBEqProd from
    lawful_beq_subsingleton _ _] at h
  refine Eq.trans ?_ (h.symm.trans (by unfold s; rw [List.map_map]; rfl))
  refine (Finset.prod_subset (subset_univ s.toFinset) ?_).symm
  intro q _ hq
  rw [List.count_eq_zero_of_not_mem (by simpa using hq), pow_zero]

theorem prod_faces {M : Type*} [CommMonoid M] (hd : 3 ≤ d) (F : Oriented d L → M) :
    ∏ s, F (facesOf (occupation hd L) s) = (faces.map fun f ↦ F (embed hd L f)).prod := by
  rw [prod_facesOf, prod_occupation]

theorem count_forward (hd : 3 ≤ d) (e : Link d L) :
    Fintype.card (Forward (facesOf (occupation hd L)) e) =
      ((strands true).map (link3 hd L)).count e := by
  let F (q : Oriented d L) :=
    ∑ k, if isForward q.2 k = true ∧ side q.1 k = e then 1 else 0
  have h := congrArg Multiplicative.toAdd
    (prod_faces hd fun q ↦ Multiplicative.ofAdd (F q))
  rw [toAdd_prod, toAdd_list_sum, List.map_map] at h
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  refine h.trans ?_
  rw [strands, List.map_flatMap, List.count_flatMap]
  congr 1
  refine List.map_congr_left fun f hf ↦ ?_
  obtain ⟨hf1, hf2⟩ := in_box f hf
  simp only [Function.comp_apply, F, embed, side_plaquette3 hd _ hf1 hf2]
  obtain ⟨q, b⟩ := f
  cases b <;> simp only [Fin.sum_univ_four] <;>
    simp [List.finRange_succ, List.count_cons, isForward] <;> omega

theorem count_contact (hd : 3 ≤ d) (hL : 3 ≤ L) :
    Fintype.card (Forward (facesOf (occupation hd L)) (link3 hd L contact)) = 2 := by
  rw [count_forward, List.count_map_of_injective _ _ (link3_injective hd hL)]
  decide +kernel

theorem count_ordinary (hd : 3 ≤ d) (hL : 3 ≤ L) (e : Link d L)
    (he : e ≠ link3 hd L contact) :
    Fintype.card (Forward (facesOf (occupation hd L)) e) ≤ 1 := by
  rw [count_forward]
  by_cases hm : e ∈ (strands true).map (link3 hd L)
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
    rw [List.count_map_of_injective _ _ (link3_injective hd hL)]
    exact (strand_counts x).trans_eq (ite_eq_right (fun h ↦ he (congrArg _ h)))
  · rw [List.count_eq_zero_of_not_mem hm]
    exact Nat.zero_le _

private theorem ordinary_subsingleton (hd : 3 ≤ d) (hL : 3 ≤ L) (e : Link d L)
    (he : e ≠ link3 hd L contact) :
    Subsingleton (Block (Equiv.Perm (Forward (facesOf (occupation hd L)) e))) := by
  apply Fintype.card_le_one_iff_subsingleton.mp
  refine (card_blocks_perm_le _).trans ?_
  rw [Nat.sub_eq_zero_of_le (count_ordinary hd hL e he), pow_zero]

/-- All other links have only one label. -/
theorem card_labels_le (hd : 3 ≤ d) (hL : 3 ≤ L) :
    Fintype.card (labelsOf (occupation hd L)) ≤ 2 := by
  refine (Fintype.card_le_of_injective
    (fun r : labelsOf (occupation hd L) ↦ r (link3 hd L contact)) ?_).trans ?_
  · intro r s he
    funext e
    by_cases h : e = link3 hd L contact
    · subst e; exact he
    · exact (ordinary_subsingleton hd hL e h).elim _ _
  · refine (card_blocks_perm_le (Forward (facesOf (occupation hd L)) _)).trans ?_
    rw [count_contact hd hL]
    decide

abbrev selected (hd : 3 ≤ d) (L : ℕ) : Finset (Link d L) := {link3 hd L contact}

theorem admissible (N : ℕ) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    Admissible N (selected hd L) (occupation hd L) := by
  intro e he
  rw [mem_singleton.mp he]
  exact Or.inl (count_contact hd hL)

/-- At this occupation the single selected condition fixes the whole block. -/
theorem resolved_eq_split (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    resolved N (occupation hd L) (signLabels _ _) =
      splitWeight N (selected hd L) (occupation hd L) := by
  classical
  rw [← sum_resolved_signOn hN _ _ (admissible _ hd hL),
    sum_eq_single_of_mem (signLabels _ _) (mem_univ _)]
  · exact (ite_eq_left (fun _ _ ↦ rfl)).symm
  intro r _ hr
  refine ite_eq_right fun h ↦ hr ?_
  funext e
  by_cases he : e = link3 hd L contact
  · subst e
    exact h _ (mem_singleton_self _)
  · exact (ordinary_subsingleton hd hL e he).elim _ _

private def links : Finset Edge :=
  (faces.flatMap fun f ↦ (List.finRange 4).map (side3 f.1)).toFinset

theorem card_occupied (hd : 3 ≤ d) (L : ℕ) [NeZero L] :
    #(occupiedLinks (occupation hd L)) ≤ 43 := by
  refine le_trans (card_le_card (t := links.image (link3 hd L)) ?_)
    (card_image_le.trans (show #links ≤ 43 by decide +kernel))
  intro e he
  obtain ⟨q, hq, k, rfl⟩ := mem_occupiedLinks.mp he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp (Nat.pos_of_ne_zero hq))
  obtain ⟨h₁, h₂⟩ := in_box f hf
  rw [embed, side_plaquette3 hd f.1 h₁ h₂]
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨f, hf, List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩⟩))

theorem taylor_occupation (hd : 3 ≤ d) (hL : 3 ≤ L) (t : ℝ) :
    taylor t (occupation hd L) = t ^ 22 := by
  have hf (q : Oriented d L) : (occupation hd L q).factorial = 1 := by
    obtain ⟨p, _ | _⟩ := q <;> have h := total_le hd hL p
    all_goals
      apply Nat.factorial_eq_one.mpr
      omega
  simp only [taylor, hf, Nat.cast_one, div_one]
  rw [prod_occupation hd (fun _ ↦ t)]
  rw [List.map_const', List.prod_replicate]
  rfl

end LGT.DualWeights.Pinch
