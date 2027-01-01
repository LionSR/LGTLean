/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTrivialPhase
import LGTLean.Net.LocalNetPropagation
import Mathlib.Algebra.Order.Floor.Div

/-!
# Distances for propagation on the square torus

Assign to each link the position of its tail, and to each star or
plaquette the vertex indexing the term. The tails of the links in a
term lie within one step of its vertex. The resulting bounds on
neighbourhood sizes hold also for sets meeting a periodic seam.

The last lemmas construct the integer distance used in the propagation
estimate of `ManyBody.exists_truncation_on_buffer`.
-/

open Finset ManyBody

noncomputable section

namespace LGT.AbelianDuality

variable {M N : ℕ}

theorem torusDist_self (p : ZMod M × ZMod N) : torusDist p p = 0 := by
  simp [torusDist, cycleDist_self]

theorem torusDist_comm (p q : ZMod M × ZMod N) : torusDist p q = torusDist q p := by
  rw [torusDist, torusDist, cycleDist_comm p.1, cycleDist_comm p.2]

theorem torusDist_triangle (p q u : ZMod M × ZMod N) :
    torusDist p u ≤ torusDist p q + torusDist q u := by
  unfold torusDist
  have := cycleDist_triangle p.1 q.1 u.1
  have := cycleDist_triangle p.2 q.2 u.2
  omega

variable [NeZero M] [NeZero N]

omit [NeZero N] in
theorem card_filter_cycleDist_le (p : ZMod M) (r : ℕ) :
    (univ.filter fun q ↦ cycleDist p q ≤ r).card ≤ 2 * r + 1 := by
  refine (card_le_card (t := (Icc (-(r : ℤ)) r).image fun t : ℤ ↦ p - (t : ZMod M)) ?_).trans
    (card_image_le.trans ?_)
  · intro q hq
    have h := (mem_filter.mp hq).2
    unfold cycleDist at h
    refine mem_image.mpr ⟨(p - q).valMinAbs, mem_Icc.mpr (by omega), ?_⟩
    rw [ZMod.coe_valMinAbs, sub_sub_cancel]
  · rw [Int.card_Icc]
    omega

theorem card_filter_torusDist_le (p : ZMod M × ZMod N) (r : ℕ) :
    (univ.filter fun q ↦ torusDist p q ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  refine (card_le_card (t := (univ.filter fun x ↦ cycleDist p.1 x ≤ r) ×ˢ
    (univ.filter fun y ↦ cycleDist p.2 y ≤ r)) ?_).trans ?_
  · intro q hq
    have h := (mem_filter.mp hq).2
    unfold torusDist at h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  · rw [card_product, sq]
    exact Nat.mul_le_mul (card_filter_cycleDist_le _ _) (card_filter_cycleDist_le _ _)

/-- Both outgoing links at a vertex are counted. -/
theorem card_filter_tail_le (p : ZMod M × ZMod N) (r : ℕ) :
    (univ.filter fun e : TorusLink M N ↦ torusDist p e.1 ≤ r).card ≤
      2 * (2 * r + 1) ^ 2 := by
  refine (card_le_card (t := (univ.filter fun q ↦ torusDist p q ≤ r) ×ˢ
    (univ : Finset Bool)) ?_).trans ?_
  · intro e he
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, mem_univ _⟩
  · rw [card_product, card_univ, Fintype.card_bool, mul_comm]
    exact Nat.mul_le_mul_left _ (card_filter_torusDist_le _ _)

end LGT.AbelianDuality

namespace LGT.AbelianFields

open AbelianDuality (TorusLink cycleDist cycleDist_self cycleDist_comm cycleDist_add_one_le
  torusDist_triangle torusDist_comm)

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℐ" => (𝒱) ⊕ (𝒱)

theorem card_filter_termCentre_le (p : 𝒱) (r : ℕ) :
    (univ.filter fun i : ℐ ↦ AbelianDuality.torusDist p (i.elim id id) ≤ r).card ≤
      2 * (2 * r + 1) ^ 2 := by
  let B := univ.filter fun q ↦ AbelianDuality.torusDist p q ≤ r
  refine (card_le_card (t := B.disjSum B) ?_).trans ?_
  · intro i hi
    rcases i with q | q
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
    · exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
  · rw [card_disjSum, ← two_mul]
    exact Nat.mul_le_mul_left _ (AbelianDuality.card_filter_torusDist_le _ _)

private theorem cycleDist_sub_one_le (p : ZMod L) : cycleDist (p - 1) p ≤ 1 := by
  have h := cycleDist_add_one_le (p - 1)
  rwa [sub_add_cancel, cycleDist_comm] at h

theorem torusDist_termSupport_le_one (i : ℐ) (e : TorusLink L L)
    (he : e ∈ termSupport L i) : AbelianDuality.torusDist e.1 (i.elim id id) ≤ 1 := by
  rcases i with p | p <;>
    simp only [termSupport, Sum.elim_inl, Sum.elim_inr, plaquetteSupport, starSupport,
      mem_insert, mem_singleton] at he <;>
    rcases he with rfl | rfl | rfl | rfl <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, AbelianDuality.torusDist,
      cycleDist_self, zero_add, add_zero] <;>
    first | exact Nat.zero_le _ | exact cycleDist_add_one_le _ | exact cycleDist_sub_one_le _

theorem torusDist_termSupport_le_two (i : ℐ) (e : TorusLink L L) (he : e ∈ termSupport L i)
    (f : TorusLink L L) (hf : f ∈ termSupport L i) :
    AbelianDuality.torusDist e.1 f.1 ≤ 2 := by
  apply (torusDist_triangle _ (i.elim id id) _).trans
  rw [torusDist_comm _ f.1]
  exact Nat.add_le_add (torusDist_termSupport_le_one i e he)
    (torusDist_termSupport_le_one i f hf)

theorem card_near_termSupport_le (i : ℐ) : (near (termSupport L) i).card ≤ 16 :=
  card_near_support_le card_termSupport_filter_le card_termSupport_le i

/-- The number of terms reachable from a region in fewer than `r` steps
grows at most quadratically in `r`, uniformly in the size of the torus. -/
theorem card_ball_termSupport_le (X : Finset (TorusLink L L)) (r : ℕ) :
    (ball (termSupport L) X r).card ≤ X.card * (2 * (4 * r + 1) ^ 2) := by
  let B (e : TorusLink L L) :=
    univ.filter fun i : ℐ ↦ AbelianDuality.torusDist e.1 (i.elim id id) ≤ 2 * r
  refine (card_le_card (t := X.biUnion B) ?_).trans (card_biUnion_le_card_mul X B _
    fun e _ ↦ by
      have hb := card_filter_termCentre_le e.1 (2 * r)
      rw [← mul_assoc, show (2 : ℕ) * 2 = 4 from rfl] at hb
      exact hb)
  intro i hi
  have he : (i.elim id id, false) ∈ termSupport L i := by
    cases i <;> simp [termSupport, plaquetteSupport, starSupport]
  obtain ⟨e, heX, hd⟩ := exists_le_of_mem_ball
    (δ := fun f g ↦ AbelianDuality.torusDist f.1 g.1)
    (fun f g h ↦ torusDist_triangle _ _ _) torusDist_termSupport_le_two hi he
  exact mem_biUnion.mpr ⟨e, heX, mem_filter.mpr ⟨mem_univ _, by
    rw [torusDist_comm]
    exact hd⟩⟩

/-- Terms indexed by links can be enlarged to balls of arbitrary
radii. The number of terms meeting a single enlarged support grows at
most quadratically with the radius. -/
theorem card_near_of_centres_le {S : TorusLink L L → Finset (TorusLink L L)} {r : ℕ}
    (hS : ∀ i, ∀ e ∈ S i, AbelianDuality.torusDist i.1 e.1 ≤ r)
    (j : TorusLink L L) : (near S j).card ≤ 2 * (4 * r + 1) ^ 2 := by
  have hb := AbelianDuality.card_filter_tail_le j.1 (2 * r)
  rw [← mul_assoc, show (2 : ℕ) * 2 = 4 from rfl] at hb
  refine (card_le_card ?_).trans hb
  intro i hi
  obtain ⟨e, hej, hei⟩ := not_disjoint_iff.mp (mem_near.mp hi)
  refine mem_filter.mpr ⟨mem_univ _, (torusDist_triangle _ e.1 _).trans ?_⟩
  rw [torusDist_comm e.1, two_mul]
  exact Nat.add_le_add (hS j e hej) (hS i e hei)

omit [NeZero L] in
/-- Convert a geometric separation into the distance required by a
propagation estimate, for supports of any bounded diameter. -/
theorem exists_distance_of_diameter {ι : Type*} {S : ι → Finset (TorusLink L L)}
    {X Y : Finset (TorusLink L L)} {c r : ℕ} (hc : 0 < c)
    (hS : ∀ i, ∀ e ∈ S i, ∀ f ∈ S i, AbelianDuality.torusDist e.1 f.1 ≤ c)
    (h : ∀ e ∈ X, ∀ f ∉ Y, c * r < AbelianDuality.torusDist e.1 f.1) :
    ∃ d : TorusLink L L → ℕ,
      (∀ i, ∀ e ∈ S i, ∀ f ∈ S i, d e ≤ d f + 1) ∧
      (∀ e ∈ X, d e = 0) ∧ (∀ f, d f ≤ r → f ∈ Y) := by
  rcases X.eq_empty_or_nonempty with hX | hX
  · refine ⟨fun _ ↦ r + 1, ?_⟩
    simp [hX]
  let g (f e : TorusLink L L) := AbelianDuality.torusDist e.1 f.1 ⌈/⌉ c
  refine ⟨fun f ↦ X.inf' hX (g f), ?_, ?_, ?_⟩
  · intro i e he f hf
    obtain ⟨a, ha, heq⟩ := exists_mem_eq_inf' hX (g f)
    change X.inf' hX (g e) ≤ X.inf' hX (g f) + 1
    rw [heq]
    apply (inf'_le (g e) ha).trans
    apply (ceilDiv_le_iff_le_mul hc).mpr
    rw [mul_add, mul_one]
    exact (torusDist_triangle _ f.1 _).trans
      (Nat.add_le_add ((ceilDiv_le_iff_le_mul hc).mp (le_refl (g f a))) (hS i f hf e he))
  · intro e he
    apply Nat.eq_zero_of_le_zero
    apply (inf'_le (g e) he).trans
    simp [g, AbelianDuality.torusDist_self]
  · intro f hf
    obtain ⟨e, he, heq⟩ := exists_mem_eq_inf' hX (g f)
    change X.inf' hX (g f) ≤ r at hf
    rw [heq] at hf
    by_contra hn
    exact (h e he f hn).not_ge ((ceilDiv_le_iff_le_mul hc).mp hf)

omit [NeZero L] in
/-- Neighbourhoods for an interaction or generator indexed by links.
The radius `q` can depend on the side of the torus. -/
theorem exists_distance_of_centres {S : TorusLink L L → Finset (TorusLink L L)}
    {X Y : Finset (TorusLink L L)} {q r : ℕ} (hq : 0 < q)
    (hS : ∀ i, ∀ e ∈ S i, AbelianDuality.torusDist i.1 e.1 ≤ q)
    (h : ∀ e ∈ X, ∀ f ∉ Y, 2 * q * r < AbelianDuality.torusDist e.1 f.1) :
    ∃ d : TorusLink L L → ℕ,
      (∀ i, ∀ e ∈ S i, ∀ f ∈ S i, d e ≤ d f + 1) ∧
      (∀ e ∈ X, d e = 0) ∧ (∀ f, d f ≤ r → f ∈ Y) := by
  refine exists_distance_of_diameter (c := 2 * q) (by positivity) ?_ h
  intro i e he f hf
  apply (torusDist_triangle _ i.1 _).trans
  rw [torusDist_comm _ i.1, two_mul]
  exact Nat.add_le_add (hS i e he) (hS i f hf)

/-- If the closed `2 * r`-neighbourhood of `X` lies in `Y`, then there is
an integer distance vanishing on `X`, varying by at most one on every
term, whose closed `r`-neighbourhood of `X` lies in `Y`. The construction
takes half the distance to the tails in `X`, rounded up. -/
theorem exists_distance_termSupport {X Y : Finset (TorusLink L L)} {r : ℕ}
    (h : ∀ e ∈ X, ∀ f ∉ Y, 2 * r < AbelianDuality.torusDist e.1 f.1) :
    ∃ d : TorusLink L L → ℕ,
      (∀ i, ∀ e ∈ termSupport L i, ∀ f ∈ termSupport L i, d e ≤ d f + 1) ∧
      (∀ e ∈ X, d e = 0) ∧ (∀ f, d f ≤ r → f ∈ Y) :=
  exists_distance_of_diameter (by decide : 0 < 2) torusDist_termSupport_le_two h

end LGT.AbelianFields
