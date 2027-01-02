/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.SelectedResolution
import LGTLean.Models.DualWeights.UnitaryBalance
import LGTLean.Models.DualWeights.WeightReality

/-!
# A surface with one link at which four faces meet

Setting: take the five unit cubes at the sites `(0,0,0)`, `(0,0,1)`, `(0,1,0)`, `(1,0,1)`,
`(1,1,0)` of the box `{0, 1, 2}³`. Their boundary consists of `22` plaquettes, oriented outward.
Four of them meet at the link from `(1,1,1)` to `(2,1,1)`, called `contact`; at every other link
of the surface there are two. Place the box in the torus `(ℤ/L)^d`, `d ≥ 3`, `L ≥ 3`, and let `n`
be the occupation of each of the `22` plaquettes once (`occupation`).

In the strong coupling expansion of `SU(N)` lattice gauge theory `n` has the weight `W(n)`, the
integral of the product of the traces of its plaquettes. It decomposes into terms labelled by an
irreducible representation at every link, of the permutations of the factors `U_e` that occur
unconjugated at the link `e` (*forward strands*). Here there are two forward strands at `contact`
and at most one at every other link, so there are at most two terms: the trivial and the sign
representation at `contact`.

The file gives the combinatorial description of the surface, as a first plaquette and `21`
plaquettes that can be glued to it one after the other, each along a link (`steps`), and counts
the strands at the links. The values of the two terms are computed in
`LGTLean/Models/DualWeights/PinchGluing.lean`.

## Main definitions

* `LGT.DualWeights.Pinch.faces`, `LGT.DualWeights.Pinch.contact`,
  `LGT.DualWeights.Pinch.occupation`

## Main results

* `LGT.DualWeights.Pinch.five_cubes`: the list of plaquettes is the boundary of the five cubes.
* `LGT.DualWeights.Pinch.card_labels_le`: at most two terms.
* `LGT.DualWeights.Pinch.resolved_eq_split`, `LGT.DualWeights.Pinch.taylor_occupation`
-/

open Finset MeasureTheory

noncomputable section

namespace LGT.DualWeights.Pinch

variable {N d L : ℕ}

/-- A link of the box `{0, 1, 2}³`: the label `x + 3 y + 9 z` of its first site and its direction.
-/
abbrev Edge := Label3 × Fin 3

/-- The link from `(1,1,1)` to `(2,1,1)`, the only one at which four plaquettes of the surface
meet. -/
def contact : Edge := (13, 0)

/-- The first plaquette of the gluing. -/
def firstFace : Face3 := ((4, ⟨(0, 2), by decide⟩), true)

/-- The other 21 plaquettes in the order of the gluing, each with the link along which it is glued
and the direction of this link in the word obtained before. -/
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

/-- The 22 plaquettes of the surface, with their outward orientations. -/
def faces : List Face3 := firstFace :: steps.map Prod.fst

private def six (v : Label3) : List Face3 :=
  [((shift3 v 2, ⟨(0, 1), by decide⟩), true), ((v, ⟨(0, 1), by decide⟩), false),
    ((shift3 v 0, ⟨(1, 2), by decide⟩), true), ((v, ⟨(1, 2), by decide⟩), false),
    ((shift3 v 1, ⟨(0, 2), by decide⟩), false), ((v, ⟨(0, 2), by decide⟩), true)]

/-- The list `faces` is the boundary of the five cubes: the faces of all cubes, without the pairs
of opposite faces between two cubes. The cubes at `(0,0,0)`, `(0,0,1)`, `(0,1,0)`, `(1,0,1)`,
`(1,1,0)` have the labels `0, 9, 3, 10, 4`, with `x + 3 y + 9 z` the label of `(x, y, z)`. -/
theorem five_cubes :
    let allFaces := ([0, 9, 3, 10, 4] : List Label3).flatMap six
    faces.Perm (allFaces.filter fun p ↦ (p.1, !p.2) ∉ allFaces) := by
  decide +kernel

private theorem faces_nodup : (faces.map Prod.fst).Nodup := by decide +kernel

/-- All corners of the plaquettes lie in the box `{0, 1, 2}³`. -/
theorem in_box :
    ∀ f ∈ faces, digit3 f.1.1 f.1.2.val.1 < 2 ∧ digit3 f.1.1 f.1.2.val.2 < 2 := by
  decide +kernel

/-- The links with the factor `U_e` (`b = true`) or its conjugate (`b = false`) in the traces of
the surface, with repetitions; `contact` occurs twice in each list. -/
def strands (b : Bool) : List Edge :=
  faces.flatMap fun f ↦
    ((List.finRange 4).filter fun k ↦ isForward f.2 k == b).map (side3 f.1)

/-- Every link occurs as often with `U_e` as with its conjugate. -/
theorem balance : (strands true).Perm (strands false) := by decide +kernel

private theorem strand_counts : ∀ e, (strands true).count e ≤ if e = contact then 2 else 1 := by
  decide +kernel

/-- The oriented plaquette of the torus `(ℤ/L)^d`, `d ≥ 3`, that corresponds to a plaquette of the
box. -/
def embed (hd : 3 ≤ d) (L : ℕ) (f : Face3) : Oriented d L :=
  (plaquette3 hd L f.1, f.2)

/-- The occupation of the torus by the 22 plaquettes: the number of times that an oriented
plaquette occurs in the list. -/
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

/-- A product over the oriented plaquettes of the torus, with the occupation numbers as exponents,
is the product over the list `faces`. -/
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

/-- A product over the plaquettes of the occupation is the product over the list `faces`. -/
theorem prod_faces {M : Type*} [CommMonoid M] (hd : 3 ≤ d) (F : Oriented d L → M) :
    ∏ s, F (facesOf (occupation hd L) s) = (faces.map fun f ↦ F (embed hd L f)).prod := by
  rw [prod_facesOf, prod_occupation]

/-- The number of forward strands at a link `e`, as the number of occurrences of `e` in the list
`strands true`. -/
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

/-- There are two forward strands at the link `contact`. -/
theorem count_contact (hd : 3 ≤ d) (hL : 3 ≤ L) :
    Fintype.card (Forward (facesOf (occupation hd L)) (link3 hd L contact)) = 2 := by
  rw [count_forward, List.count_map_of_injective _ _ (link3_injective hd hL)]
  decide +kernel

/-- There is at most one forward strand at every other link. -/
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

/-- The occupation has at most two families of labels: at `contact` two representations are
possible, at every other link one. -/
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

/-- The set that contains only the link `contact`. -/
abbrev selected (hd : 3 ≤ d) (L : ℕ) : Finset (Link d L) := {link3 hd L contact}

/-- The link `contact` has two forward strands, so the sign representation there can be selected
by the integral `splitWeight`. -/
theorem admissible (N : ℕ) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    Admissible N (selected hd L) (occupation hd L) := by
  intro e he
  rw [mem_singleton.mp he]
  exact Or.inl (count_contact hd hL)

/-- The term with the sign representation at all links is the integral `splitWeight` with the sign
representation selected at `contact` only. -/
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

/-- The surface has at most 43 links. -/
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

/-- The coefficient of the occupation in the expansion of the Wilson weight is `t^22`. -/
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
