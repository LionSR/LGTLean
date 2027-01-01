/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.StrongCouplingPEPS
import LGTLean.Gauge.DivergenceFree

/-!
# How many plaquettes can meet a closed flux?

Suppose a nonempty bridgeless set consists of `n` links of the open square lattice.
Then `n ≥ 4`, and at most `2 n - 3` plaquettes touch the set. If one of its links
is specified, at most `2 n - 5` of these plaquettes avoid that link.
See `docs/conjectures/compact_qed_gap.md`, §1, counting lemma.

We include the formal squares outside the boundary until the last step. Every
link then meets exactly two squares. Remove the leftmost horizontal link of
the bottom occupied horizontal row. It shares a square with the upward link
at its left end. At the top occupied horizontal row remove the two downward
links at its extreme ends. Each shares a square with a surviving horizontal
link. Thus the three removed links together contribute at most three new
squares. The argument also covers the case of one elementary plaquette.
-/

open Finset ManyBody

noncomputable section

namespace LGT.PlanarLinks

variable {L : ℕ}

private abbrev Point (L : ℕ) := SquareLatticeVertex L L

/-- Formal upper right corners, including those outside the open box. -/
private def adjacent (e : Link L) : Finset (ℕ × ℕ) :=
  {(e.1.1.val + 1, e.1.2.val + 1),
    if e.2 = 0 then (e.1.1.val + 1, e.1.2.val) else (e.1.1.val, e.1.2.val + 1)}

private theorem card_adjacent (e : Link L) : (adjacent e).card = 2 := by
  unfold adjacent
  rw [card_insert_of_notMem, card_singleton]
  split_ifs <;> simp

private theorem mem_adjacent_iff {e : Link L} {p : Corner L} :
    (p.val.1.val + 1, p.val.2.val + 1) ∈ adjacent e ↔ e ∈ (plaquette p).links := by
  obtain ⟨v, j⟩ := e
  fin_cases j <;> simp [mem_links_plaquette, adjacent] <;> omega

/-- Removing a link with a surviving neighbour loses at most one square. -/
private theorem erase_link {J : Finset (Link L)} {e f : Link L}
    (he : e ∈ J) (hf : f ∈ J) (hne : f ≠ e)
    (hshare : (adjacent e ∩ adjacent f).Nonempty) :
    (J.biUnion adjacent).card ≤ ((J.erase e).biUnion adjacent).card + 1 := by
  obtain ⟨p, hp⟩ := hshare
  obtain ⟨hpe, hpf⟩ := mem_inter.mp hp
  have hp' : p ∈ (J.erase e).biUnion adjacent :=
    mem_biUnion.mpr ⟨f, mem_erase.mpr ⟨hne, hf⟩, hpf⟩
  have hpos := card_pos.mpr (show (adjacent e ∩ (J.erase e).biUnion adjacent).Nonempty from
    ⟨p, mem_inter.mpr ⟨hpe, hp'⟩⟩)
  have hc := card_union_add_card_inter (adjacent e) ((J.erase e).biUnion adjacent)
  rw [← biUnion_insert, insert_erase he, card_adjacent] at hc
  omega

variable {J : Finset (Link L)}

/-- Two horizontal links at different heights are forced by two cuts. -/
private theorem two_levels (hb : (squareLinks L).IsBridgeless (· ∈ J)) (hne : J.Nonempty) :
    ∃ a b : Point L, (a, 0) ∈ J ∧ (b, 0) ∈ J ∧ a.2.val < b.2.val := by
  obtain ⟨v, hv⟩ : ∃ v, (v, 0) ∈ J := by
    obtain ⟨⟨u, j⟩, hu⟩ := hne
    fin_cases j
    · exact ⟨u, hu⟩
    obtain ⟨⟨w, i⟩, hne', hw, hw'⟩ := hb
      (fun z ↦ z.1.val = u.1.val ∧ z.2.val ≤ u.2.val) (u, 1) hu (by simp [squareLinks])
    fin_cases i
    · exact ⟨w, hw⟩
    · exfalso
      apply hne'
      simp [squareLinks] at hw'
      refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) rfl <;> simp only <;> omega
  obtain ⟨⟨w, i⟩, hne', hw, hw'⟩ := hb (fun z ↦ z.1.val ≤ v.1.val) (v, 0) hv
    (by simp [squareLinks])
  fin_cases i
  · have hy : w.2.val ≠ v.2.val := by
      intro h
      apply hne'
      simp [squareLinks] at hw'
      refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext h)) rfl
      simp only
      omega
    rcases lt_or_gt_of_ne hy with h | h
    · exact ⟨w, v, hw, hv, h⟩
    · exact ⟨v, w, hv, hw, h⟩
  · exact (hw' (by simp [squareLinks])).elim

/-- If just one horizontal link crosses the boundary of part of a vertical
line, some vertical link crosses the same boundary. -/
private theorem vertical_crossing (hb : (squareLinks L).IsBridgeless (· ∈ J))
    {a : Point L} (ha : (a, 0) ∈ J) (x : ℕ) (R : ℕ → Prop)
    (hx : a.1.val = x ∨ a.1.val + 1 = x) (hR : R a.2.val)
    (hu : ∀ w : Point L, (w, 0) ∈ J → (w.1.val = x ∨ w.1.val + 1 = x) → R w.2.val → w = a) :
    ∃ b : Point L, (b, 1) ∈ J ∧ b.1.val = x ∧ ¬ (R b.2.val ↔ R (b.2.val + 1)) := by
  obtain ⟨⟨w, j⟩, hne, hw, hw'⟩ := hb (fun z ↦ z.1.val = x ∧ R z.2.val) (a, 0) ha (by
    simp [squareLinks, hR]
    omega)
  fin_cases j
  · exfalso
    apply hne
    simp [squareLinks] at hw'
    exact Prod.ext (hu w hw (by tauto) (by tauto)) rfl
  · simp [squareLinks] at hw'
    exact ⟨w, hw, by tauto, by tauto⟩

/-- Three erasures suffice, even when two of the shared squares coincide. -/
private theorem count_three {a b c u v w : Point L}
    (ha : (a, 0) ∈ J) (hb : (b, 0) ∈ J) (hc : (c, 0) ∈ J)
    (hu : (u, 1) ∈ J) (hv : (v, 1) ∈ J) (hw : (w, 1) ∈ J)
    (hba : b ≠ a) (hca : c ≠ a) (hwv : w ≠ v)
    (h1 : (adjacent (a, 0) ∩ adjacent (u, 1)).Nonempty)
    (h2 : (adjacent (v, 1) ∩ adjacent (b, 0)).Nonempty)
    (h3 : (adjacent (w, 1) ∩ adjacent (c, 0)).Nonempty) :
    4 ≤ J.card ∧ (J.biUnion adjacent).card + 3 ≤ 2 * J.card := by
  let J₁ := J.erase (a, 0)
  let J₂ := J₁.erase (v, 1)
  let J₃ := J₂.erase (w, 1)
  have hv' : (v, 1) ∈ J₁ := by simp [J₁, hv]
  have hw' : (w, 1) ∈ J₂ := by simp [J₂, J₁, hw, hwv]
  have hb' : (b, 0) ∈ J₁ := by simp [J₁, hb, hba]
  have hc' : (c, 0) ∈ J₂ := by simp [J₂, J₁, hc, hca]
  have hp : J₃.Nonempty := ⟨(c, 0), by simp [J₃, hc']⟩
  have ha₁ : J₁.card + 1 = J.card := card_erase_add_one ha
  have ha₂ : J₂.card + 1 = J₁.card := card_erase_add_one hv'
  have ha₃ : J₃.card + 1 = J₂.card := card_erase_add_one hw'
  have h₁ : (J.biUnion adjacent).card ≤ (J₁.biUnion adjacent).card + 1 :=
    erase_link ha hu (by simp) h1
  have h₂ : (J₁.biUnion adjacent).card ≤ (J₂.biUnion adjacent).card + 1 :=
    erase_link hv' hb' (by simp) h2
  have h₃ : (J₂.biUnion adjacent).card ≤ (J₃.biUnion adjacent).card + 1 :=
    erase_link hw' hc' (by simp) h3
  have h₄ : (J₃.biUnion adjacent).card ≤ J₃.card * 2 :=
    card_biUnion_le_card_mul _ _ _ fun e _ ↦ (card_adjacent e).le
  have hpos := hp.card_pos
  omega

/-- The two top corners and the lower left corner each give a saving of one. -/
private theorem count_adjacent (hb : (squareLinks L).IsBridgeless (· ∈ J)) (hne : J.Nonempty) :
    4 ≤ J.card ∧ (J.biUnion adjacent).card + 3 ≤ 2 * J.card := by
  obtain ⟨i, j, hi, hj, hij⟩ := two_levels hb hne
  let H := univ.filter (fun v : Point L ↦ (v, 0) ∈ J)
  have memH : ∀ v, v ∈ H ↔ (v, 0) ∈ J := fun _ ↦ by simp [H]
  have hH : H.Nonempty := ⟨i, (memH i).mpr hi⟩
  obtain ⟨p, hp, hpmin⟩ := H.exists_min_image (fun z ↦ z.2.val) hH
  obtain ⟨q, hq, hqmax⟩ := H.exists_max_image (fun z ↦ z.2.val) hH
  have hpq := (hpmin i ((memH _).mpr hi)).trans_lt (hij.trans_le (hqmax j ((memH _).mpr hj)))
  let B := H.filter (fun z ↦ z.2.val = p.2.val)
  let T := H.filter (fun z ↦ z.2.val = q.2.val)
  have hB : B.Nonempty := ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  have hT : T.Nonempty := ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
  obtain ⟨a, ha, hamin⟩ := B.exists_min_image (fun z ↦ z.1.val) hB
  obtain ⟨b, hb', hbmin⟩ := T.exists_min_image (fun z ↦ z.1.val) hT
  obtain ⟨c, hc, hcmax⟩ := T.exists_max_image (fun z ↦ z.1.val) hT
  have hbc := hbmin c hc
  obtain ⟨haH, hay⟩ := mem_filter.mp ha
  obtain ⟨hbH, hby⟩ := mem_filter.mp hb'
  obtain ⟨hcH, hcy⟩ := mem_filter.mp hc
  have haJ := (memH _).mp haH
  have hbJ := (memH _).mp hbH
  have hcJ := (memH _).mp hcH
  -- The lower half-line at the left endpoint meets only one occupied horizontal link.
  obtain ⟨u, hu, hux, huy⟩ := vertical_crossing hb haJ a.1.val (· ≤ a.2.val)
    (.inl rfl) le_rfl (by
      intro z hz hx hy
      have hzH := (memH z).mpr hz
      have hpz := hpmin z hzH
      have h := hamin z (mem_filter.mpr ⟨hzH, by omega⟩)
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  -- The corresponding two cuts at the top use the upwards half-lines.
  obtain ⟨v, hv, hvx, hvy⟩ := vertical_crossing hb hbJ b.1.val (b.2.val ≤ ·)
    (.inl rfl) le_rfl (by
      intro z hz hx hy
      have hzH := (memH z).mpr hz
      have hzq := hqmax z hzH
      have h := hbmin z (mem_filter.mpr ⟨hzH, by omega⟩)
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  obtain ⟨w, hw, hwx, hwy⟩ := vertical_crossing hb hcJ (c.1.val + 1) (c.2.val ≤ ·)
    (.inr rfl) le_rfl (by
      intro z hz hx hy
      have hzH := (memH z).mpr hz
      have hzq := hqmax z hzH
      have h := hcmax z (mem_filter.mpr ⟨hzH, by omega⟩)
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  refine count_three haJ hbJ hcJ hu hv hw ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    subst b
    omega
  · intro h
    subst c
    omega
  · intro h
    subst w
    omega
  · refine ⟨(a.1.val + 1, a.2.val + 1), ?_⟩
    simp [adjacent]
    omega
  · refine ⟨(b.1.val + 1, b.2.val), ?_⟩
    simp [adjacent]
    omega
  · refine ⟨(c.1.val + 1, c.2.val), ?_⟩
    simp [adjacent]
    omega

/-- A nonempty bridgeless set of links on the open square has at least four members. -/
theorem four_le_card_of_isBridgeless (hb : (squareLinks L).IsBridgeless (· ∈ J))
    (hne : J.Nonempty) : 4 ≤ J.card :=
  (count_adjacent hb hne).1

/-- The counting lemma of `docs/conjectures/compact_qed_gap.md`, §1, first bound.
A closed flux with `n` occupied links meets at most `2 n - 3` plaquettes.
The same is true of every nonempty bridgeless set of links. -/
theorem card_meeting_plaquettes_add_three_le (hb : (squareLinks L).IsBridgeless (· ∈ J))
    (hne : J.Nonempty) :
    (univ.filter fun p : Corner L ↦ ∃ e ∈ (plaquette p).links, e ∈ J).card + 3 ≤ 2 * J.card := by
  refine le_trans (Nat.add_le_add_right ?_ 3) (count_adjacent hb hne).2
  refine card_le_card_of_injOn (fun p ↦ (p.val.1.val + 1, p.val.2.val + 1)) ?_ ?_
  · intro p hp
    obtain ⟨e, he, heJ⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨e, heJ, mem_adjacent_iff.mpr he⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Corner.ext_val h.1 h.2

/-- The counting lemma of `docs/conjectures/compact_qed_gap.md`, §1, second bound.
This includes the case in which the specified link lies on the boundary. -/
theorem card_meeting_plaquettes_avoiding_add_five_le
    (hb : (squareLinks L).IsBridgeless (· ∈ J)) {e : Link L} (he : e ∈ J) :
    ((univ.filter fun p : Corner L ↦ ∃ f ∈ (plaquette p).links, f ∈ J).filter
      fun p ↦ e ∉ (plaquette p).links).card + 5 ≤ 2 * J.card := by
  have ha : adjacent e ⊆ J.biUnion adjacent := fun _ h ↦ mem_biUnion.mpr ⟨e, he, h⟩
  have hcard := card_sdiff_add_card_eq_card ha
  rw [card_adjacent] at hcard
  have hbound := (count_adjacent hb ⟨e, he⟩).2
  rw [← hcard] at hbound
  refine le_trans (Nat.add_le_add_right (m := ((J.biUnion adjacent) \ adjacent e).card) ?_ 5)
    (by omega)
  refine card_le_card_of_injOn (fun p ↦ (p.val.1.val + 1, p.val.2.val + 1)) ?_ ?_
  · intro p hp
    obtain ⟨hp', hpe⟩ := mem_filter.mp hp
    obtain ⟨f, hf, hfJ⟩ := (mem_filter.mp hp').2
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨f, hfJ, mem_adjacent_iff.mpr hf⟩,
      fun h ↦ hpe (mem_adjacent_iff.mp h)⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Corner.ext_val h.1 h.2

end LGT.PlanarLinks

end
