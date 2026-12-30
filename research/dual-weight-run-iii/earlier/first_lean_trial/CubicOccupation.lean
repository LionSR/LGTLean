/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.NegativeTerm
import LGTLean.DualWeights.WilsonFields

/-!
# Three touching cubes with only three repeated faces

Use the same geometry and the same gluing order as `glues_cubes`. The
six faces reversed in that certificate are exactly the second cube.
Reverse the three faces away from the contacts directly. On the three
faces meeting the contacts use `N-1` copies in the original orientation.
Two shared links now have `N` forward strands. The remaining shared
link, at label `(10,1)`, still has two.
-/

open Finset

namespace LGT.DualWeights.ThreeCubes

variable {N d L : ℕ}

abbrev Edge := Label3 × Fin 3
abbrev Piece := Face3 × Bool

/-- The three links on which to require the sign representation. -/
def contacts : Finset Edge := {(4,2), (13,0), (10,1)}

/-- Keep the word in the gluing certificate, reversing a face directly
when this does not change which link field occurs. -/
def compactGluing : List (Face3 × Bool × ((Edge ⊕ Edge) × Bool)) :=
  gluing3.map fun p ↦
    if p.2.1 && !(List.finRange 4).any (fun k ↦ side3 p.1.1 k ∈ contacts) then
      ((p.1.1, !p.1.2), false, p.2.2)
    else p

/-- The bit records the faces to be repeated. -/
def pieces : List Piece :=
  (firstFace3, false) :: compactGluing.map fun p ↦ (p.1, p.2.1)

theorem pieces_fst : pieces.map (fun p ↦ p.1.1) = cubes.map Prod.fst := by decide +kernel

theorem nodup_pieces : pieces.Nodup :=
  List.Nodup.of_map (fun p : Piece ↦ p.1.1) (pieces_fst.symm ▸ nodup_cubes)

theorem in_cubes {p : Piece} (hp : p ∈ pieces) : ∃ b, (p.1.1, b) ∈ cubes := by
  have h : p.1.1 ∈ cubes.map Prod.fst := pieces_fst ▸
    List.mem_map_of_mem (f := fun p : Piece ↦ p.1.1) hp
  obtain ⟨⟨q, b⟩, hq, rfl⟩ := List.mem_map.mp h
  exact ⟨b, hq⟩

def face (hd : 3 ≤ d) (L : ℕ) (p : Piece) : Oriented d L :=
  (plaquette3 hd L p.1.1, p.1.2)

def multiplicity (N : ℕ) (b : Bool) : ℕ := if b then N - 1 else 1

/-- Eighteen distinct faces, of which three have multiplicity `N - 1`. -/
def occupation (N : ℕ) (hd : 3 ≤ d) (L : ℕ) : Occupations d L :=
  fun q ↦ ∑ p ∈ pieces.toFinset, if face hd L p = q then multiplicity N p.2 else 0

theorem mem_pieces_of_ne_zero {hd : 3 ≤ d} {q : Oriented d L}
    (hq : occupation N hd L q ≠ 0) : ∃ p ∈ pieces, face hd L p = q := by
  by_contra! h
  exact hq (sum_eq_zero fun p hp ↦ ite_eq_right (h p (List.mem_toFinset.mp hp)))

theorem plaquette_injOn (hd : 3 ≤ d) (hL : 3 ≤ L) :
    Set.InjOn (fun p ↦ (face hd L p).1) ↑pieces.toFinset := by
  have h : (pieces.map (fun p ↦ p.1.1)).Nodup := by rw [pieces_fst]; exact nodup_cubes
  intro p hp q hq he
  apply (List.nodup_map_iff_inj_on nodup_pieces).mp h _ (List.mem_toFinset.mp hp) _
    (List.mem_toFinset.mp hq)
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp he
  obtain ⟨h₃, h₄⟩ := Prod.ext_iff.mp (congrArg Subtype.val h₂)
  exact Prod.ext (site3_injective hd hL h₁) (Subtype.ext (Prod.ext
    (Fin.castLE_injective hd h₃) (Fin.castLE_injective hd h₄)))

private theorem face_injOn (hd : 3 ≤ d) (hL : 3 ≤ L) :
    Set.InjOn (face hd L) ↑pieces.toFinset :=
  fun _ hp _ hq he ↦ plaquette_injOn hd hL hp hq (congrArg Prod.fst he)

theorem occupation_face (hd : 3 ≤ d) (hL : 3 ≤ L) {p : Piece} (hp : p ∈ pieces) :
    occupation N hd L (face hd L p) = multiplicity N p.2 := by
  have hh := List.mem_toFinset.mpr hp
  rw [occupation, sum_eq_single_of_mem p hh, ite_eq_left rfl]
  exact fun _ hq hne ↦ ite_eq_right fun he ↦ hne (face_injOn hd hL hq hh he)

variable [NeZero L]

theorem prod_occupation {M : Type*} [CommMonoid M] (N : ℕ) (hd : 3 ≤ d) (hL : 3 ≤ L)
    (F : Oriented d L → ℕ → M) (hF : ∀ q, F q 0 = 1) :
    ∏ q, F q (occupation N hd L q) =
      (pieces.map fun p ↦ F (face hd L p) (multiplicity N p.2)).prod := by
  rw [← prod_subset (subset_univ (pieces.toFinset.image (face hd L))) (f := fun q ↦
    F q (occupation N hd L q)) (by
      intro q _ hq
      have hz : occupation N hd L q = 0 := by
        by_contra h
        obtain ⟨p, hp, rfl⟩ := mem_pieces_of_ne_zero h
        exact hq (mem_image_of_mem _ (List.mem_toFinset.mpr hp))
      rw [hz, hF]), prod_image (face_injOn hd hL), ← List.prod_toFinset _ nodup_pieces]
  exact prod_congr rfl fun _ hp ↦ congrArg _ (occupation_face hd hL (List.mem_toFinset.mp hp))

def selected (hd : 3 ≤ d) (L : ℕ) : Finset (Link d L) :=
  contacts.image (link3 hd L)

omit [NeZero L] in
theorem mem_contacts (e : Edge) : e ∈ contacts ↔ forwardLinks.count e = 2 := by
  revert e
  decide +kernel

omit [NeZero L] in
theorem mem_selected (hd : 3 ≤ d) (hL : 3 ≤ L) (e : Edge) :
    link3 hd L e ∈ selected hd L ↔ e ∈ contacts := by
  simp [selected, (link3_injective hd hL).eq_iff]

private def timesAlong (e : Edge) (p : Piece) : ℕ :=
  ∑ k, if isForward p.1.2 k = true ∧ side3 p.1.1 k = e then 1 else 0

private theorem timesAlong_count :
    ∀ e ∈ contacts, (pieces.map (timesAlong e)).sum = 2 ∧
      (pieces.map fun p ↦ p.2.toNat * timesAlong e p).sum = if e = (10,1) then 0 else 1 := by
  decide +kernel

theorem forward_selected (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) {e : Edge} (he : e ∈ contacts) :
    Fintype.card (Forward (facesOf (occupation N hd L)) (link3 hd L e)) =
      if e = (10,1) then 2 else N := by
  let F (q : Oriented d L) (n : ℕ) :=
    n * ∑ k, if isForward q.2 k = true ∧ side q.1 k = link3 hd L e then 1 else 0
  have h := congrArg Multiplicative.toAdd (prod_occupation N hd hL
    (fun q n ↦ Multiplicative.ofAdd (F q n)) (by intro q; simp [F]))
  rw [toAdd_prod, toAdd_list_sum, List.map_map] at h
  have hf (p : Piece) (hp : p ∈ pieces) :
      F (face hd L p) (multiplicity N p.2) =
        timesAlong e p + (N - 2) * (p.2.toNat * timesAlong e p) := by
    obtain ⟨_, hq⟩ := in_cubes hp
    obtain ⟨h₁, h₂⟩ := cubes_mem_box _ hq
    have hm : multiplicity N p.2 = 1 + (N - 2) * p.2.toNat := by
      cases p.2 <;> simp [multiplicity]
      omega
    simp only [F, face, side_plaquette3 hd _ h₁ h₂, (link3_injective hd hL).eq_iff, hm,
      timesAlong, add_mul, one_mul, mul_assoc]
  rw [card_forward_eq_sum]
  change (∑ q, F q (occupation N hd L q)) = _
  refine h.trans ?_
  change (pieces.map fun p ↦ F (face hd L p) (multiplicity N p.2)).sum = _
  rw [List.map_congr_left hf, List.sum_map_add, List.sum_map_mul_left,
    (timesAlong_count e he).1, (timesAlong_count e he).2]
  split <;> omega

end LGT.DualWeights.ThreeCubes
