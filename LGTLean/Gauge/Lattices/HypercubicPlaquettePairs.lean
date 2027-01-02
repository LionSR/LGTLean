/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless

/-!
# Pairs of plaquettes of the hypercubic torus

Two different plaquettes of the hypercubic torus of period `L ≥ 3` have at most one common link
(`LGT.card_inter_links_hypercubicSquares_le`). So the links that lie in exactly one of two
plaquettes determine the pair: if `p ≠ q` and the symmetric differences of `p` with `r` and of `q`
with `s` agree, then `r = p` and `s = q`, or `r = q` and `s = p`
(`LGT.eq_or_eq_of_symmDiff_links_eq`).
-/

open Finset
open scoped symmDiff

namespace LGT

variable {L D : ℕ}

/-- The links of a plaquette with the directions `μ ≠ ν` at `x`. -/
theorem mem_links_hypercubicPlaquette_iff [Fact (1 < L)] {x z : Fin D → ZMod L} {μ ν κ : Fin D} :
    (z, κ) ∈ (hypercubicPlaquette x μ ν).links ↔
      (κ = μ ∧ (z = x ∨ z = x + Pi.single ν 1)) ∨ (κ = ν ∧ (z = x ∨ z = x + Pi.single μ 1)) := by
  rw [links_hypercubicPlaquette]
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  tauto

/-- Two plaquettes with the same two directions `μ ≠ ν` and two common links are equal. -/
private theorem eq_of_two_links_plane (hL : 3 ≤ L) {x y : Fin D → ZMod L} {μ ν : Fin D}
    (hμν : μ ≠ ν) {e e' : (Fin D → ZMod L) × Fin D} (hee : e ≠ e')
    (h₁ : e ∈ (hypercubicPlaquette x μ ν).links) (h₂ : e ∈ (hypercubicPlaquette y μ ν).links)
    (h₃ : e' ∈ (hypercubicPlaquette x μ ν).links) (h₄ : e' ∈ (hypercubicPlaquette y μ ν).links) :
    x = y := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hone : (1 : ZMod L) ≠ 0 := one_ne_zero
  have htwo : (1 : ZMod L) + 1 ≠ 0 := fun h ↦ by
    have h4 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; linear_combination h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).1 h4)
    omega
  obtain ⟨z, κ⟩ := e
  obtain ⟨z', κ'⟩ := e'
  -- the difference of the base points from one common link
  have key : ∀ {z : Fin D → ZMod L} {κ : Fin D}, (z, κ) ∈ (hypercubicPlaquette x μ ν).links →
      (z, κ) ∈ (hypercubicPlaquette y μ ν).links → x = y ∨
        (κ = μ ∧ ((z = x ∧ x = y + Pi.single ν 1) ∨ (z = y ∧ y = x + Pi.single ν 1))) ∨
        (κ = ν ∧ ((z = x ∧ x = y + Pi.single μ 1) ∨ (z = y ∧ y = x + Pi.single μ 1))) := by
    intro z κ h h'
    rw [mem_links_hypercubicPlaquette_iff] at h h'
    rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> rcases h' with ⟨h0, h' | h'⟩ | ⟨h0, h' | h'⟩ <;>
      first
      | exact absurd h0 hμν
      | exact absurd h0.symm hμν
      | exact .inl (h.symm.trans h')
      | exact .inl (add_right_cancel (h.symm.trans h'))
      | exact .inr (.inl ⟨rfl, .inl ⟨h, h.symm.trans h'⟩⟩)
      | exact .inr (.inl ⟨rfl, .inr ⟨h', h'.symm.trans h⟩⟩)
      | exact .inr (.inr ⟨rfl, .inl ⟨h, h.symm.trans h'⟩⟩)
      | exact .inr (.inr ⟨rfl, .inr ⟨h', h'.symm.trans h⟩⟩)
  -- a unit vector and its negative are different, also for two directions
  have hdir : ∀ {ρ σ : Fin D} {u v : Fin D → ZMod L}, ρ ≠ σ → u = v + Pi.single ρ 1 →
      (u = v + Pi.single σ 1 ∨ v = u + Pi.single σ 1) → False := by
    intro ρ σ u v hρσ h h'
    have h1 := congrFun h ρ
    rw [Pi.add_apply, Pi.single_eq_same] at h1
    rcases h' with h' | h' <;>
    · have h2 := congrFun h' ρ
      rw [Pi.add_apply, Pi.single_eq_of_ne hρσ, add_zero] at h2
      rw [h2] at h1
      exact hone (by linear_combination -h1)
  have hneg : ∀ {ρ : Fin D} {u v : Fin D → ZMod L}, u = v + Pi.single ρ 1 →
      v = u + Pi.single ρ 1 → False := by
    intro ρ u v h h'
    have h1 := congrFun h ρ
    have h2 := congrFun h' ρ
    rw [Pi.add_apply, Pi.single_eq_same] at h1 h2
    exact htwo (by linear_combination -h1 - h2)
  rcases key h₁ h₂ with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact h
  · rcases key h₃ h₄ with h' | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact h'
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      exacts [absurd rfl hee, (hneg h h').elim, (hneg h h').elim, absurd rfl hee]
    · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [(hdir hμν.symm h (.inl h')).elim, (hdir hμν.symm h (.inr h')).elim,
        (hdir hμν.symm h (.inr h')).elim, (hdir hμν.symm h (.inl h')).elim]
  · rcases key h₃ h₄ with h' | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact h'
    · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [(hdir hμν h (.inl h')).elim, (hdir hμν h (.inr h')).elim,
        (hdir hμν h (.inr h')).elim, (hdir hμν h (.inl h')).elim]
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      exacts [absurd rfl hee, (hneg h h').elim, (hneg h h').elim, absurd rfl hee]

/-- Two different links of a plaquette: they have different directions, or the same direction and
their base points differ by a unit vector in the other direction. -/
private theorem two_links [Fact (1 < L)] {x z z' : Fin D → ZMod L} {μ ν κ κ' : Fin D}
    (hee : (z, κ) ≠ (z', κ')) (h : (z, κ) ∈ (hypercubicPlaquette x μ ν).links)
    (h' : (z', κ') ∈ (hypercubicPlaquette x μ ν).links) :
    (κ = μ ∧ κ' = ν) ∨ (κ = ν ∧ κ' = μ) ∨ ∃ ρ, κ = κ' ∧
      ((κ = μ ∧ ρ = ν) ∨ (κ = ν ∧ ρ = μ)) ∧ (z' = z + Pi.single ρ 1 ∨ z = z' + Pi.single ρ 1) := by
  rw [mem_links_hypercubicPlaquette_iff] at h h'
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · refine .inr (.inr ⟨ν, rfl, .inl ⟨rfl, rfl⟩, ?_⟩)
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    exacts [absurd rfl hee, .inl rfl, .inr rfl, absurd rfl hee]
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · refine .inr (.inr ⟨μ, rfl, .inr ⟨rfl, rfl⟩, ?_⟩)
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    exacts [absurd rfl hee, .inl rfl, .inr rfl, absurd rfl hee]

/-- Two different links of a plaquette determine its directions. -/
private theorem directions_of_two_links [Fact (1 < L)] {x y : Fin D → ZMod L} {μ ν μ' ν' : Fin D}
    (hμν : μ < ν) (hμν' : μ' < ν') {e e' : (Fin D → ZMod L) × Fin D} (hee : e ≠ e')
    (h₁ : e ∈ (hypercubicPlaquette x μ ν).links) (h₂ : e ∈ (hypercubicPlaquette y μ' ν').links)
    (h₃ : e' ∈ (hypercubicPlaquette x μ ν).links) (h₄ : e' ∈ (hypercubicPlaquette y μ' ν').links) :
    μ = μ' ∧ ν = ν' := by
  obtain ⟨z, κ⟩ := e
  obtain ⟨z', κ'⟩ := e'
  have hone : (1 : ZMod L) ≠ 0 := one_ne_zero
  have horder : ∀ {κ ρ : Fin D}, ((κ = μ ∧ ρ = ν) ∨ (κ = ν ∧ ρ = μ)) →
      ((κ = μ' ∧ ρ = ν') ∨ (κ = ν' ∧ ρ = μ')) → μ = μ' ∧ ν = ν' := by
    rintro κ ρ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨rfl, rfl⟩, absurd hμν hμν'.not_gt, absurd hμν hμν'.not_gt, ⟨rfl, rfl⟩]
  have hdir : ∀ {ρ σ : Fin D}, (z' = z + Pi.single ρ 1 ∨ z = z' + Pi.single ρ 1) →
      (z' = z + Pi.single σ 1 ∨ z = z' + Pi.single σ 1) → ρ = σ := by
    intro ρ σ h h'
    by_contra hρσ
    have h1 : z' ρ = z ρ := by
      rcases h' with h' | h' <;>
      · have := congrFun h' ρ
        rw [Pi.add_apply, Pi.single_eq_of_ne hρσ, add_zero] at this
        exact this.symm ▸ rfl
    rcases h with h | h
    · have h2 := congrFun h ρ
      rw [Pi.add_apply, Pi.single_eq_same, h1] at h2
      exact hone (by linear_combination -h2)
    · have h2 := congrFun h ρ
      rw [Pi.add_apply, Pi.single_eq_same, h1] at h2
      exact hone (by linear_combination -h2)
  rcases two_links hee h₁ h₃ with h | h | ⟨ρ, h0, h, hz⟩ <;>
    rcases two_links hee h₂ h₄ with h' | h' | ⟨σ, h0', h', hz'⟩
  · exact horder (.inl h) (.inl h')
  · exact horder (.inl h) (.inr h')
  · exact absurd (h.1.symm.trans (h0'.trans h.2)) hμν.ne
  · exact horder (.inr h) (.inl h')
  · exact horder (.inr h) (.inr h')
  · exact absurd (h.2.symm.trans (h0'.symm.trans h.1)) hμν.ne
  · exact absurd (h'.1.symm.trans (h0.trans h'.2)) hμν'.ne
  · exact absurd (h'.2.symm.trans (h0.symm.trans h'.1)) hμν'.ne
  · obtain rfl := hdir hz hz'
    exact horder h h'

/-- Even on the two-point torus, two different planes can have
at most one common link. -/
theorem card_inter_links_of_ne_planes [Fact (1 < L)]
    {p q : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}} (hpq : p.2 ≠ q.2) :
    ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card ≤ 1 := by
  rw [card_le_one]
  intro e he e' he'
  by_contra hee
  rw [mem_inter] at he he'
  obtain ⟨h1, h2⟩ := directions_of_two_links p.2.property q.2.property hee he.1 he.2 he'.1 he'.2
  exact hpq (Subtype.ext (Prod.ext h1 h2))

/-- **Two different plaquettes have at most one common link**, for the period `L ≥ 3`. -/
theorem card_inter_links_hypercubicSquares_le (hL : 3 ≤ L)
    {p q : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}} (hpq : p ≠ q) :
    ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card ≤ 1 := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [card_le_one]
  intro e he e' he'
  by_contra hee
  rw [mem_inter] at he he'
  obtain ⟨h1, h2⟩ := directions_of_two_links p.2.property q.2.property hee he.1 he.2 he'.1 he'.2
  have h3 : p.2 = q.2 := Subtype.ext (Prod.ext h1 h2)
  have h4 : e ∈ (hypercubicPlaquette q.1 p.2.val.1 p.2.val.2).links := by
    rw [h1, h2]; exact he.2
  have h5 : e' ∈ (hypercubicPlaquette q.1 p.2.val.1 p.2.val.2).links := by
    rw [h1, h2]; exact he'.2
  exact hpq (Prod.ext (eq_of_two_links_plane hL p.2.property.ne hee he.1 h4 he'.1 h5) h3)

/-- **The links in exactly one of two plaquettes determine the pair**: for `p ≠ q` the plaquettes
`p, r` and `q, s` have the same symmetric difference only if `r = p` and `s = q`, or `r = q` and
`s = p`. -/
theorem eq_or_eq_of_symmDiff_links_eq (hL : 3 ≤ L)
    {p q r s : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}} (hpq : p ≠ q)
    (h : (hypercubicSquares L D p).2.links ∆ (hypercubicSquares L D r).2.links =
      (hypercubicSquares L D q).2.links ∆ (hypercubicSquares L D s).2.links) :
    (r = p ∧ s = q) ∨ (r = q ∧ s = p) := by
  have : Fact (1 < L) := ⟨by omega⟩
  set ℓ := fun p ↦ (hypercubicSquares L D p).2.links with hℓ
  have hcard : ∀ p, (ℓ p).card = 4 := fun p ↦ card_links_hypercubicSquares p
  have hinj : ∀ {p q}, ℓ p = ℓ q → p = q := fun {p q} h ↦ by
    by_contra hne
    have h1 := card_inter_links_hypercubicSquares_le hL hne
    change (ℓ p ∩ ℓ q).card ≤ 1 at h1
    rw [h, inter_self, hcard] at h1
    omega
  change ℓ p ∆ ℓ r = ℓ q ∆ ℓ s at h
  by_cases hrp : r = p
  · subst hrp
    rw [symmDiff_self, eq_comm, symmDiff_eq_bot] at h
    exact .inl ⟨rfl, (hinj h).symm⟩
  by_cases hrq : r = q
  · subst hrq
    rw [symmDiff_comm (ℓ p)] at h
    exact .inr ⟨rfl, (hinj (symmDiff_right_injective _ h)).symm⟩
  exfalso
  -- the links in exactly one of the three plaquettes are too many
  have h1 : ℓ s = (ℓ p ∆ ℓ q) ∆ ℓ r := by
    have h2 : ℓ q ∆ (ℓ p ∆ ℓ r) = ℓ s := by rw [h, symmDiff_symmDiff_cancel_left]
    rw [← h2, ← symmDiff_assoc, symmDiff_comm (ℓ q)]
  have hsd : ∀ A B : Finset ((Fin D → ZMod L) × Fin D),
      (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := fun A B ↦ by
    rw [symmDiff_eq_sup_sdiff_inf]
    have h3 := card_union_add_card_inter A B
    have h4 := card_sdiff_add_card_eq_card (inter_subset_union (s := A) (t := B))
    omega
  have h5 := hsd (ℓ p) (ℓ q)
  have h6 := hsd (ℓ p ∆ ℓ q) (ℓ r)
  have h7 : ((ℓ p ∆ ℓ q) ∩ ℓ r).card ≤ (ℓ p ∩ ℓ r).card + (ℓ q ∩ ℓ r).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro e he
    rw [mem_inter, mem_symmDiff] at he
    rw [mem_union, mem_inter, mem_inter]
    tauto
  have h8 := card_inter_links_hypercubicSquares_le hL hpq
  have h9 := card_inter_links_hypercubicSquares_le hL (Ne.symm hrp)
  have h10 := card_inter_links_hypercubicSquares_le hL (Ne.symm hrq)
  have h11 := hcard s
  rw [h1] at h11
  rw [hcard, hcard] at h5
  rw [hcard] at h6
  change (ℓ p ∩ ℓ q).card ≤ 1 at h8
  change (ℓ p ∩ ℓ r).card ≤ 1 at h9
  change (ℓ q ∩ ℓ r).card ≤ 1 at h10
  omega

/-- **Two different plaquettes of the same directions have a common link** if and only if they are
neighbours in one of these directions. -/
theorem not_disjoint_links_hypercubicSquares_iff [Fact (1 < L)] {x y : Fin D → ZMod L}
    (hxy : x ≠ y) (q : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    ¬Disjoint (hypercubicSquares L D (x, q)).2.links (hypercubicSquares L D (y, q)).2.links ↔
      ∃ ρ, (ρ = q.1.1 ∨ ρ = q.1.2) ∧ (x = y + Pi.single ρ 1 ∨ y = x + Pi.single ρ 1) := by
  have hne := q.2.ne
  have h1 : ∀ (z w : Fin D → ZMod L) κ,
      (w, κ) ∈ (hypercubicSquares L D (z, q)).2.links ↔
        (κ = q.1.1 ∧ (w = z ∨ w = z + Pi.single q.1.2 1)) ∨
          (κ = q.1.2 ∧ (w = z ∨ w = z + Pi.single q.1.1 1)) := fun z w κ ↦
    mem_links_hypercubicPlaquette_iff
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨⟨w, κ⟩, h2, h3⟩
    rw [h1] at h2 h3
    have key : ∀ ρ : Fin D, (w = x ∨ w = x + Pi.single ρ 1) → (w = y ∨ w = y + Pi.single ρ 1) →
        x = y + Pi.single ρ 1 ∨ y = x + Pi.single ρ 1 := by
      rintro ρ (rfl | rfl) (h | h)
      · exact absurd h hxy
      · exact .inl h
      · exact .inr h.symm
      · exact absurd (add_right_cancel h) hxy
    rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> rcases h3 with ⟨h4, h3⟩ | ⟨h4, h3⟩
    · exact ⟨_, .inr rfl, key _ h2 h3⟩
    · exact absurd h4 hne
    · exact absurd h4.symm hne
    · exact ⟨_, .inl rfl, key _ h2 h3⟩
  · rintro ⟨ρ, rfl | rfl, rfl | rfl⟩
    · exact ⟨(y + Pi.single q.1.1 1, q.1.2), (h1 _ _ _).2 (.inr ⟨rfl, .inl rfl⟩),
        (h1 _ _ _).2 (.inr ⟨rfl, .inr rfl⟩)⟩
    · exact ⟨(x + Pi.single q.1.1 1, q.1.2), (h1 _ _ _).2 (.inr ⟨rfl, .inr rfl⟩),
        (h1 _ _ _).2 (.inr ⟨rfl, .inl rfl⟩)⟩
    · exact ⟨(y + Pi.single q.1.2 1, q.1.1), (h1 _ _ _).2 (.inl ⟨rfl, .inl rfl⟩),
        (h1 _ _ _).2 (.inl ⟨rfl, .inr rfl⟩)⟩
    · exact ⟨(x + Pi.single q.1.2 1, q.1.1), (h1 _ _ _).2 (.inl ⟨rfl, .inr rfl⟩),
        (h1 _ _ _).2 (.inl ⟨rfl, .inl rfl⟩)⟩

end LGT
