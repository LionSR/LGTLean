/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PairFlip.Exchange
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# The pair-flip model on a rectangle of the square lattice

On the `a × b` square lattice with open boundaries and `a, b ≥ 2`, for every set of colours, two
configurations of the pair-flip model that both have two neighbours of the same colour are in the
same fragment if and only if they have the same charges (`rectangle_reachable_iff`). All other
configurations are frozen (`not_adj_of_not_hasDimer`).

The source, arXiv:2108.10324v2, `draft_fragmentation.tex`, lines 1183-1185, states for the square
lattice: "We do not find any Krylov subspaces of larger dimensions, it is likely that all
configurations with at least one dimer can be connected using the rules of Eq. (transitionrules). We
have numerically verified this for small system sizes on a square lattice."

**Local fix (charges):** the sentence is read as a statement for each value of the charges of
`eq:PFsymmetries`. These are introduced in lines 949-957 for every bipartite lattice and are
conserved, so that configurations with different charges are not connected. See
`docs/paper-gaps/mm21_pair_flip_charges.tex`.

The proof builds the rectangle from blocks of `2 × 3` sites. Some condition on the graph is needed:
on a cycle with six vertices and four colours the statement is false, by direct enumeration
(`scripts/numerics/pair_flip_grids.py`).
-/

namespace LGT.PairFlip

variable {V C : Type*} [DecidableEq V] {G : SimpleGraph V} {side : V → Bool}

/-- A block of `2 × 3` vertices is flexible. -/
theorem isFlexible_block (hside : ∀ u v, G.Adj u v → side u ≠ side v) {p₀ p₁ p₂ q₀ q₁ q₂ : V}
    (hp : G.Adj p₀ p₁) (hp' : G.Adj p₁ p₂) (hq : G.Adj q₀ q₁) (hq' : G.Adj q₁ q₂)
    (h₀ : G.Adj p₀ q₀) (h₁ : G.Adj p₁ q₁) (h₂ : G.Adj p₂ q₂) (hpne : p₀ ≠ p₂) (hqne : q₀ ≠ q₂)
    (hpq : p₀ ≠ q₁) (hpq' : p₂ ≠ q₁) (hqp : q₀ ≠ p₁) (hqp' : q₂ ≠ p₁) :
    IsFlexible G side C {p₀, p₁, p₂, q₀, q₁, q₂} := by
  have s1 := hside _ _ hp
  have s2 := hside _ _ hp'
  have s3 := hside _ _ hq
  have s4 := hside _ _ hq'
  have s5 := hside _ _ h₁
  have s6 : side p₀ ≠ side q₀ ∧ side p₀ ≠ side q₂ ∧ side p₂ ≠ side q₀ ∧ side p₂ ≠ side q₂ := by
    revert s1 s2 s3 s4 s5
    cases side p₀ <;> cases side p₁ <;> cases side p₂ <;> cases side q₀ <;> cases side q₁ <;>
      cases side q₂ <;> simp
  obtain ⟨n1, n2, n3, n4⟩ := s6
  refine IsFlexible.of_edge hside ?_ (u₀ := p₁) (v₀ := q₁) (by simp) (by simp) h₁ ?_
  · have key (x : V) (hx : x ∈ ({p₀, p₁, p₂, q₀, q₁, q₂} : Set V)) :
        (G.induce {p₀, p₁, p₂, q₀, q₁, q₂}).Reachable ⟨x, hx⟩ ⟨p₁, by simp⟩ := by
      have r1 : (G.induce {p₀, p₁, p₂, q₀, q₁, q₂}).Reachable ⟨q₁, by simp⟩ ⟨p₁, by simp⟩ :=
        SimpleGraph.Adj.reachable h₁.symm
      rcases id hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact SimpleGraph.Adj.reachable hp
      · exact .refl _
      · exact SimpleGraph.Adj.reachable hp'.symm
      · refine SimpleGraph.Reachable.trans (v := ⟨q₁, by simp⟩) ?_ r1
        exact SimpleGraph.Adj.reachable hq
      · exact r1
      · refine SimpleGraph.Reachable.trans (v := ⟨q₁, by simp⟩) ?_ r1
        exact SimpleGraph.Adj.reachable hq'.symm
    exact fun x y ↦ (key x.val x.property).trans (key y.val y.property).symm
  · have e1 : Exchanges G C p₁ q₁ p₀ p₂ :=
      exchanges_of_claw h₁ hp.symm hp' hpq.symm hpq'.symm hpne
    have e2 : Exchanges G C p₁ q₁ q₀ q₂ :=
      (exchanges_of_claw h₁.symm hq.symm hq' hqp.symm hqp'.symm hqne).symm_dimer
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl | rfl | rfl)
      hxy h1 h2 h3 h4
    all_goals first
      | exact exchanges_self _ _ _
      | exact e1
      | exact e1.symm
      | exact e2
      | exact e2.symm
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact absurd rfl h4
      | exact absurd hxy ‹_›
      | exact absurd hxy.symm ‹_›

/-- Two further vertices, which complete a square of a flexible set to a block of `2 × 3` vertices.
-/
theorem IsFlexible.insert_block (hside : ∀ u v, G.Adj u v → side u ≠ side v) {S S' : Set V}
    (hS : IsFlexible G side C S) {p₀ p₁ p₂ q₀ q₁ q₂ : V}
    (hp : G.Adj p₀ p₁) (hp' : G.Adj p₁ p₂) (hq : G.Adj q₀ q₁) (hq' : G.Adj q₁ q₂)
    (h₀ : G.Adj p₀ q₀) (h₁ : G.Adj p₁ q₁) (h₂ : G.Adj p₂ q₂) (hpne : p₀ ≠ p₂) (hqne : q₀ ≠ q₂)
    (hpq : p₀ ≠ q₁) (hpq' : p₂ ≠ q₁) (hqp : q₀ ≠ p₁) (hqp' : q₂ ≠ p₁)
    (m1 : p₀ ∈ S) (m2 : p₁ ∈ S) (m3 : q₀ ∈ S) (m4 : q₁ ∈ S)
    (hS' : ∀ x, x ∈ S' ↔ x ∈ S ∨ x = p₂ ∨ x = q₂) : IsFlexible G side C S' := by
  have h := hS.union hside
    (isFlexible_block hside hp hp' hq hq' h₀ h₁ h₂ hpne hqne hpq hpq' hqp hqp')
    (u := p₀) (v := p₁) (a := q₀) (b := q₁) ⟨m1, by simp⟩ ⟨m2, by simp⟩ ⟨m3, by simp⟩
    ⟨m4, by simp⟩ hp (hside _ _ hq) h₀.ne.symm hqp hpq.symm h₁.ne.symm
  have e : S' = S ∪ {p₀, p₁, p₂, q₀, q₁, q₂} := by
    ext x
    rw [hS', Set.mem_union]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h) <;> tauto
    · rintro (h | rfl | rfl | rfl | rfl | rfl | rfl) <;> tauto
  rwa [e]

/-- The `a × b` square lattice with open boundaries. -/
abbrev rectangle (a b : ℕ) : SimpleGraph (Fin a × Fin b) :=
  (SimpleGraph.pathGraph a).boxProd (SimpleGraph.pathGraph b)

/-- The sublattice of a site. -/
def sublattice {a b : ℕ} (x : Fin a × Fin b) : Bool := (x.1.val + x.2.val) % 2 == 1

variable {a b : ℕ}

theorem rectangle_adj (x y : Fin a × Fin b) : (rectangle a b).Adj x y ↔
    ((x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2.val = y.2.val) ∨
      ((x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) ∧ x.1.val = y.1.val) := by
  simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

theorem sublattice_ne (x y : Fin a × Fin b) (h : (rectangle a b).Adj x y) :
    sublattice x ≠ sublattice y := by
  rw [rectangle_adj] at h
  intro h'
  have h'' := congrArg (· = true) h'
  simp only [sublattice, beq_iff_eq, eq_iff_iff] at h''
  omega

/-- One more column of a rectangle with two rows. -/
theorem isFlexible_two_rows (ha : 2 ≤ a) (w : ℕ) (hw : 2 ≤ w) (hwb : w ≤ b) :
    IsFlexible (rectangle a b) sublattice C {x | x.1.val < 2 ∧ x.2.val < w} := by
  induction w, hw using Nat.le_induction with
  | base =>
    -- the square: there are no two further vertices on one side
    let o : Fin a × Fin b := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let r : Fin a × Fin b := (⟨0, by omega⟩, ⟨1, by omega⟩)
    let d : Fin a × Fin b := (⟨1, by omega⟩, ⟨0, by omega⟩)
    let e : Fin a × Fin b := (⟨1, by omega⟩, ⟨1, by omega⟩)
    refine IsFlexible.of_edge sublattice_ne ?_ (u₀ := o) (v₀ := r) (by simp [o]) (by simp [r])
      (by rw [rectangle_adj]; simp [o, r]) ?_
    · have key (x : Fin a × Fin b) (hx : x ∈ {x : Fin a × Fin b | x.1.val < 2 ∧ x.2.val < 2}) :
          ((rectangle a b).induce {x | x.1.val < 2 ∧ x.2.val < 2}).Reachable ⟨x, hx⟩
            ⟨o, by simp [o]⟩ := by
        have r1 : ((rectangle a b).induce {x | x.1.val < 2 ∧ x.2.val < 2}).Reachable
            ⟨r, by simp [r]⟩ ⟨o, by simp [o]⟩ :=
          SimpleGraph.Adj.reachable (by
            rw [SimpleGraph.comap_adj]
            exact (rectangle_adj _ _).2 (by simp [o, r]))
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := x
        obtain ⟨h1, h2⟩ := hx
        simp only at h1 h2
        by_cases hi0 : i = 0
        · by_cases hj0 : j = 0
          · subst hi0 hj0; exact .refl _
          · obtain rfl : j = 1 := by omega
            subst hi0; exact r1
        · obtain rfl : i = 1 := by omega
          by_cases hj0 : j = 0
          · subst hj0
            refine SimpleGraph.Adj.reachable ?_
            rw [SimpleGraph.comap_adj]
            exact (rectangle_adj _ _).2 (by simp [o])
          · obtain rfl : j = 1 := by omega
            refine (SimpleGraph.Adj.reachable ?_).trans r1
            rw [SimpleGraph.comap_adj]
            exact (rectangle_adj _ _).2 (by simp [r])
      exact fun x y ↦ (key x.val x.property).trans (key y.val y.property).symm
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨h1, h2⟩ ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ ⟨h1', h2'⟩ hxy n1 n2 n3 n4
      have h3 := congrArg (· = true) hxy
      simp only [sublattice, beq_iff_eq, eq_iff_iff] at h3
      simp only [o, r, ne_eq, Prod.mk.injEq, Fin.mk.injEq] at h1 h2 h1' h2' n1 n2 n3 n4
      obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by omega
      exact exchanges_self _ _ _
  | succ w hw ih =>
    have h := ih (by omega)
    refine h.insert_block sublattice_ne
      (p₀ := (⟨0, by omega⟩, ⟨w - 2, by omega⟩)) (p₁ := (⟨0, by omega⟩, ⟨w - 1, by omega⟩))
      (p₂ := (⟨0, by omega⟩, ⟨w, by omega⟩)) (q₀ := (⟨1, by omega⟩, ⟨w - 2, by omega⟩))
      (q₁ := (⟨1, by omega⟩, ⟨w - 1, by omega⟩)) (q₂ := (⟨1, by omega⟩, ⟨w, by omega⟩))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    any_goals (refine (rectangle_adj _ _).2 ?_; dsimp only; omega)
    any_goals (simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, Set.mem_ofPred_eq]; omega)
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq, Set.mem_ofPred_eq]
    omega

/-- The first `h` rows, and `k` further sites of the next row. -/
theorem isFlexible_rows (ha : 2 ≤ a) (hb : 2 ≤ b) (h : ℕ) (hh : 2 ≤ h) (hha : h ≤ a) :
    IsFlexible (rectangle a b) sublattice C {x | x.1.val < h} := by
  induction h, hh using Nat.le_induction with
  | base =>
    have h := isFlexible_two_rows (C := C) (a := a) (b := b) ha b hb le_rfl
    have e : {x : Fin a × Fin b | x.1.val < 2} = {x | x.1.val < 2 ∧ x.2.val < b} := by
      ext x
      simp
    rwa [e]
  | succ h hh ih =>
    have h0 := ih (by omega)
    have key (k : ℕ) (hk : 2 ≤ k) (hkb : k ≤ b) : IsFlexible (rectangle a b) sublattice C
        {x | x.1.val < h ∨ x.1.val = h ∧ x.2.val < k} := by
      induction k, hk using Nat.le_induction with
      | base =>
        refine h0.insert_block sublattice_ne
          (p₀ := (⟨h - 2, by omega⟩, ⟨0, by omega⟩)) (p₁ := (⟨h - 1, by omega⟩, ⟨0, by omega⟩))
          (p₂ := (⟨h, by omega⟩, ⟨0, by omega⟩)) (q₀ := (⟨h - 2, by omega⟩, ⟨1, by omega⟩))
          (q₁ := (⟨h - 1, by omega⟩, ⟨1, by omega⟩)) (q₂ := (⟨h, by omega⟩, ⟨1, by omega⟩))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        any_goals (refine (rectangle_adj _ _).2 ?_; dsimp only; omega)
        any_goals (simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, Set.mem_ofPred_eq]; omega)
        rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq, Set.mem_ofPred_eq]
        omega
      | succ k hk ihk =>
        refine (ihk (by omega)).insert_block sublattice_ne
          (p₀ := (⟨h - 1, by omega⟩, ⟨k - 2, by omega⟩))
          (p₁ := (⟨h - 1, by omega⟩, ⟨k - 1, by omega⟩)) (p₂ := (⟨h - 1, by omega⟩, ⟨k, by omega⟩))
          (q₀ := (⟨h, by omega⟩, ⟨k - 2, by omega⟩)) (q₁ := (⟨h, by omega⟩, ⟨k - 1, by omega⟩))
          (q₂ := (⟨h, by omega⟩, ⟨k, by omega⟩))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        any_goals (refine (rectangle_adj _ _).2 ?_; dsimp only; omega)
        any_goals (simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, Set.mem_ofPred_eq]; omega)
        any_goals exact Or.inr ⟨rfl, by dsimp only; omega⟩
        rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq, Set.mem_ofPred_eq]
        omega
    have e : {x : Fin a × Fin b | x.1.val < h + 1} =
        {x | x.1.val < h ∨ x.1.val = h ∧ x.2.val < b} := by
      ext x
      simp only [Set.mem_ofPred_eq, x.2.isLt, and_true]
      omega
    rw [e]
    exact key b hb le_rfl

theorem isFlexible_rectangle (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsFlexible (rectangle a b) sublattice C Set.univ := by
  have h := isFlexible_rows (C := C) ha hb a ha le_rfl
  have e : (Set.univ : Set (Fin a × Fin b)) = {x | x.1.val < a} := by
    ext x
    simp
  rwa [e]

/-- Every site of the rectangle has two neighbours. -/
theorem exists_adj_ne (ha : 2 ≤ a) (hb : 2 ≤ b) (x z : Fin a × Fin b) :
    ∃ y, (rectangle a b).Adj x y ∧ y ≠ z := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := x
  obtain ⟨i', hi', h1⟩ : ∃ i', i' < a ∧ (i + 1 = i' ∨ i' + 1 = i) := by
    by_cases h : i + 1 < a
    · exact ⟨i + 1, h, .inl rfl⟩
    · exact ⟨i - 1, by omega, .inr (by omega)⟩
  obtain ⟨j', hj', h2⟩ : ∃ j', j' < b ∧ (j + 1 = j' ∨ j' + 1 = j) := by
    by_cases h : j + 1 < b
    · exact ⟨j + 1, h, .inl rfl⟩
    · exact ⟨j - 1, by omega, .inr (by omega)⟩
  by_cases hz : z = (⟨i', hi'⟩, ⟨j, hj⟩)
  · refine ⟨(⟨i, hi⟩, ⟨j', hj'⟩), (rectangle_adj _ _).2 (.inr ⟨h2, rfl⟩), ?_⟩
    rw [hz]
    simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq]
    omega
  · exact ⟨(⟨i', hi'⟩, ⟨j, hj⟩), (rectangle_adj _ _).2 (.inl ⟨h1, rfl⟩), fun h ↦ hz h.symm⟩

/-- **The fragments of the pair-flip model on a rectangle.** On the `a × b` square lattice with open
boundaries, `a, b ≥ 2`, and for every set of colours, two configurations that both have two
neighbours of the same colour are in the same fragment if and only if they have the same charges. -/
theorem rectangle_reachable_iff [DecidableEq C] (ha : 2 ≤ a) (hb : 2 ≤ b)
    {s s' : Fin a × Fin b → C} (hs : HasDimer (rectangle a b) s)
    (hs' : HasDimer (rectangle a b) s') :
    (moveGraph (rectangle a b) C).Reachable s s' ↔ charge sublattice s = charge sublattice s' :=
  reachable_iff_charge_eq sublattice_ne (isFlexible_rectangle ha hb) (exists_adj_ne ha hb) hs hs'

/-- **The number of fragments on a rectangle**: the configurations without two neighbours of the
same colour, that is, the proper colourings, and one fragment for each value of the charges of the
other configurations. -/
theorem rectangle_card_fragment [Finite C] [DecidableEq C] (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Nat.card (moveGraph (rectangle a b) C).ConnectedComponent =
      Nat.card {s : Fin a × Fin b → C // ¬HasDimer (rectangle a b) s} +
        Nat.card (Set.range fun s : {s : Fin a × Fin b → C // HasDimer (rectangle a b) s} ↦
          charge sublattice s.val) :=
  card_fragment fun _ _ ↦ rectangle_reachable_iff ha hb

end LGT.PairFlip
