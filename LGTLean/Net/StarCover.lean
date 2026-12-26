/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConnectedColouring

/-!
# Connected unions of stars

Let `T_z`, `z ∈ Z`, be finite sets of sites, the stars, that cover the sites. The unions of the
stars of a set `Q` of indices that is connected through common sites
(`ManyBody.connectedUnions`) are closed under unions of sets that meet
(`ManyBody.union_mem_connectedUnions`). If a set `X` of sites is connected in the graph of the pairs
that lie in a common star, the union of the stars that meet `X` (`ManyBody.starHull`) is in the
class (`ManyBody.starHull_mem_connectedUnions`). It contains `X`, has at most `s m |X|` sites if a
star has at most `s` sites and a site is in at most `m` stars, and it is carried along by the
permutations of the sites that permute the stars.

The file mentions no gauge theory and belongs in QICLean.
-/

namespace ManyBody

variable {V Z : Type*} [DecidableEq V] {T : Z → Finset V}

variable (T) in
/-- The stars that have a common site are neighbours. -/
def starGraph : SimpleGraph Z where
  Adj z z' := z ≠ z' ∧ ∃ x, x ∈ T z ∧ x ∈ T z'
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ h ↦ h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (T) in
/-- **The connected unions of stars.** The empty set is included. -/
def connectedUnions : Set (Finset V) :=
  {Y | ∃ Q : Finset Z, IsConnectedIn (starGraph T) Q ∧ Y = Q.biUnion T}

/-- **The class is closed under unions of sets that meet.** -/
theorem union_mem_connectedUnions {Y Y' : Finset V} (hY : Y ∈ connectedUnions T)
    (hY' : Y' ∈ connectedUnions T) (h : (Y ∩ Y').Nonempty) : Y ∪ Y' ∈ connectedUnions T := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := hY
  obtain ⟨Q', hQ', rfl⟩ := hY'
  obtain ⟨x, hx⟩ := h
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
  obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 h1
  obtain ⟨z', hz', hxz'⟩ := Finset.mem_biUnion.1 h2
  refine ⟨Q ∪ Q', ?_, (Finset.union_biUnion).symm⟩
  by_cases hzz : z = z'
  · subst hzz
    exact hQ.union hQ' (Finset.not_disjoint_iff.2 ⟨z, hz, hz'⟩)
  · have h3 : IsConnectedIn (starGraph T) {z, z'} := isConnectedIn_pair ⟨hzz, x, hxz, hxz'⟩
    have h4 := (hQ.union h3 (Finset.not_disjoint_iff.2 ⟨z, hz, by simp⟩)).union hQ'
      (Finset.not_disjoint_iff.2 ⟨z', by simp, hz'⟩)
    have h5 : Q ∪ {z, z'} ∪ Q' = Q ∪ Q' := by
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((h | rfl | rfl) | h)
        exacts [.inl h, .inl hz, .inr hz', .inr h]
      · rintro (h | h)
        exacts [.inl (.inl h), .inr h]
    rwa [h5] at h4

/-- A single star is in the class. -/
theorem star_mem_connectedUnions (z : Z) : T z ∈ connectedUnions T :=
  ⟨{z}, isConnectedIn_singleton _ z, by simp⟩

/-- **Two stars of a set in the class are joined by a path of stars in the set** along which a
property is carried: if `P` holds for one star in `Y` and passes to every star in `Y` that has a
common site with it, it holds for a set of stars whose union is `Y`. -/
theorem exists_cover_of_mem_connectedUnions {Y : Finset V} (hY : Y ∈ connectedUnions T) :
    ∃ Q : Finset Z, Y = Q.biUnion T ∧ ∀ P : Z → Prop,
      (∀ z z', T z ⊆ Y → T z' ⊆ Y → (T z ∩ T z').Nonempty → z ≠ z' → P z → P z') →
      ∀ z ∈ Q, P z → ∀ z' ∈ Q, P z' := by
  obtain ⟨Q, hQ, rfl⟩ := hY
  refine ⟨Q, rfl, fun P hP z hz hPz z' hz' ↦ ?_⟩
  have hsub : ∀ a : (Q : Set Z), T a.val ⊆ Q.biUnion T := fun a ↦
    Finset.subset_biUnion_of_mem T a.property
  obtain ⟨w⟩ := hQ ⟨z, hz⟩ ⟨z', hz'⟩
  have key : ∀ a b : (Q : Set Z), ((starGraph T).induce (Q : Set Z)).Walk a b →
      P a.val → P b.val := fun a b w ↦ by
    induction w with
    | nil => exact id
    | @cons a c b hac _ ih =>
      obtain ⟨hne, x, h1, h2⟩ := hac
      exact fun h ↦ ih (hP _ _ (hsub a) (hsub c) ⟨x, Finset.mem_inter.2 ⟨h1, h2⟩⟩ hne h)
  exact key _ _ w hPz

/-- The subsets of a star are connected. -/
theorem isConnectedIn_of_subset_star {X : Finset V} {z : Z} (h : X ⊆ T z) :
    IsConnectedIn (supportGraph T) X := fun a b ↦ by
  by_cases hab : a = b
  · subst hab; exact .refl _
  · exact SimpleGraph.Adj.reachable (show (supportGraph T).Adj a.val b.val from
      ⟨fun h1 ↦ hab (Subtype.ext h1), z, h a.property, h b.property⟩)

section Hull

variable [Fintype Z]

variable (T) in
/-- The union of the stars that meet `X`. -/
def starHull (X : Finset V) : Finset V :=
  (Finset.univ.filter fun z ↦ (T z ∩ X).Nonempty).biUnion T

theorem mem_starHull {X : Finset V} {x : V} :
    x ∈ starHull T X ↔ ∃ z, (T z ∩ X).Nonempty ∧ x ∈ T z := by
  simp [starHull]

theorem subset_starHull (hT : ∀ x, ∃ z, x ∈ T z) (X : Finset V) : X ⊆ starHull T X := fun x hx ↦ by
  obtain ⟨z, hz⟩ := hT x
  exact mem_starHull.2 ⟨z, ⟨x, Finset.mem_inter.2 ⟨hz, hx⟩⟩, hz⟩

/-- **The stars that meet a connected set form a set in the class.** Here a set of sites is
connected through pairs of sites in a common star. -/
theorem starHull_mem_connectedUnions {X : Finset V}
    (hX : IsConnectedIn (supportGraph T) X) : starHull T X ∈ connectedUnions T := by
  classical
  refine ⟨Finset.univ.filter fun z ↦ (T z ∩ X).Nonempty, ?_, rfl⟩
  set Q : Finset Z := {z | (T z ∩ X).Nonempty} with hQ
  have hmem : ∀ {z x}, x ∈ T z → x ∈ X → z ∈ (Q : Set Z) := fun hz hx ↦ by
    simpa [hQ] using ⟨_, Finset.mem_inter.2 ⟨hz, hx⟩⟩
  -- two stars at the same site
  have hone : ∀ {z z' x} (hz : x ∈ T z) (hz' : x ∈ T z') (hx : x ∈ X),
      ((starGraph T).induce (Q : Set Z)).Reachable ⟨z, hmem hz hx⟩ ⟨z', hmem hz' hx⟩ :=
    fun {z z' x} hz hz' hx ↦ by
      by_cases h : z = z'
      · subst h; exact .refl _
      · exact SimpleGraph.Adj.reachable (show (starGraph T).Adj z z' from ⟨h, x, hz, hz'⟩)
  have key : ∀ a b : (X : Set V), ((supportGraph T).induce (X : Set V)).Walk a b →
      ∀ z z' (hz : a.val ∈ T z) (hz' : b.val ∈ T z'),
        ((starGraph T).induce (Q : Set Z)).Reachable ⟨z, hmem hz a.property⟩
          ⟨z', hmem hz' b.property⟩ := fun a b w ↦ by
    induction w with
    | @nil a => exact fun z z' hz hz' ↦ hone hz hz' a.property
    | @cons a c b hac _ ih =>
      obtain ⟨-, y, h1, h2⟩ := hac
      exact fun z z' hz hz' ↦ (hone hz h1 a.property).trans (ih y z' h2 hz')
  rintro ⟨z, hz⟩ ⟨z', hz'⟩
  obtain ⟨x, hx⟩ : (T z ∩ X).Nonempty := by simpa [hQ] using hz
  obtain ⟨x', hx'⟩ : (T z' ∩ X).Nonempty := by simpa [hQ] using hz'
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
  obtain ⟨h1', h2'⟩ := Finset.mem_inter.1 hx'
  obtain ⟨w⟩ := hX ⟨x, h2⟩ ⟨x', h2'⟩
  exact key _ _ w z z' h1 h1'

/-- The number of sites of the hull. -/
theorem card_starHull_le {s m : ℕ} (hs : ∀ z, (T z).card ≤ s)
    (hm : ∀ x, Finset.card {z | x ∈ T z} ≤ m) (X : Finset V) :
    (starHull T X).card ≤ s * m * X.card := by
  classical
  have h1 : Finset.card {z | (T z ∩ X).Nonempty} ≤ m * X.card := by
    refine (Finset.card_le_card
      (t := X.biUnion fun x ↦ Finset.univ.filter fun z ↦ x ∈ T z) fun z hz ↦ ?_).trans
      (Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ m fun x _ ↦ hm x).trans
        (le_of_eq (by rw [smul_eq_mul, mul_comm]))))
    obtain ⟨x, hx⟩ : (T z ∩ X).Nonempty := by simpa using hz
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
    exact Finset.mem_biUnion.2 ⟨x, h2, by simpa using h1⟩
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ s fun z _ ↦ hs z).trans ?_)
  rw [smul_eq_mul, mul_comm, mul_assoc]
  exact Nat.mul_le_mul_left s h1

/-- A site of the hull is near a site of the set: the sites in the stars at `x` are at most `s m`
many, and one of them is in `X`. -/
theorem exists_near_of_mem_starHull {s m : ℕ} (hs : ∀ z, (T z).card ≤ s)
    (hm : ∀ x, Finset.card {z | x ∈ T z} ≤ m) (x : V) :
    ∃ S : Finset V, S.card ≤ m * s ∧ ∀ X, x ∈ starHull T X → ∃ y ∈ S, y ∈ X := by
  classical
  refine ⟨(Finset.univ.filter fun z ↦ x ∈ T z).biUnion T, ?_, fun X hx ↦ ?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ s fun z _ ↦ hs z).trans
      (Nat.mul_le_mul_right s (hm x)))
  · obtain ⟨z, ⟨y, hy⟩, hxz⟩ := mem_starHull.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hy
    exact ⟨y, Finset.mem_biUnion.2 ⟨z, by simpa using hxz, h1⟩, h2⟩

/-- A permutation of the sites that permutes the stars carries the hulls along. -/
theorem starHull_map {π : Equiv.Perm V} {ζ : Equiv.Perm Z}
    (h : ∀ z, T (ζ z) = (T z).map π.toEmbedding) (X : Finset V) :
    starHull T (X.map π.toEmbedding) = (starHull T X).map π.toEmbedding := by
  ext x
  rw [mem_starHull, Finset.mem_map]
  constructor
  · rintro ⟨z, h1, h2⟩
    obtain ⟨z, rfl⟩ := ζ.surjective z
    rw [h] at h1 h2
    rw [← Finset.map_inter, Finset.map_nonempty] at h1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h2
    exact ⟨y, mem_starHull.2 ⟨z, h1, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := mem_starHull.1 hy
    refine ⟨ζ z, ?_, ?_⟩
    · rw [h, ← Finset.map_inter, Finset.map_nonempty]; exact h1
    · rw [h]; exact Finset.mem_map_of_mem _ h2

end Hull

end ManyBody
