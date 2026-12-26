/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PairFlip.Defs

/-!
# Exchanges of colours by a moving dimer

In the pair-flip model on a graph a pair of neighbours of the same colour, a dimer, can exchange
the colours of other vertices. `Exchanges G C u v x y` says that the colours of `x` and `y` can be
exchanged in every configuration with a dimer on `u, v`. For a bipartite graph:

* if `c` has the three neighbours `a, x, y`, a dimer on `c, a` exchanges `x` and `y`
  (`exchanges_of_claw`);
* a set `S` of vertices is *flexible* (`IsFlexible`) if it is connected and a dimer on any edge in
  `S` exchanges any two other vertices in `S` on the same side. It suffices to know this for one
  edge (`IsFlexible.of_edge`), since a dimer can be moved along a path (`exchanges_slide`);
* two flexible sets have a flexible union if they share an edge and two further vertices, one on
  each side (`IsFlexible.union`);
* if the set of all vertices is flexible and every vertex has two neighbours, two configurations
  that have a dimer are in the same fragment if and only if they have the same charges
  (`reachable_iff_charge_eq`).
-/

open Finset

namespace LGT.PairFlip

variable {V C : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Give the two vertices of a dimer another colour. -/
def recolour (s : V → C) (u v : V) (c : C) : V → C :=
  fun x ↦ if x = u ∨ x = v then c else s x

theorem reachable_recolour {s : V → C} {u v : V} (huv : G.Adj u v) (h : s u = s v) (c : C) :
    (moveGraph G C).Reachable s (recolour s u v c) := by
  by_cases hs : s = recolour s u v c
  · rw [← hs]
  · refine SimpleGraph.Adj.reachable ⟨hs, u, v, huv, h, ?_, fun x hu hv ↦ ?_⟩
    · simp [recolour]
    · simp [recolour, hu, hv]

/-- With a dimer on `u, v`, the colours of `x` and `y` can be exchanged. -/
def Exchanges (G : SimpleGraph V) (C : Type*) (u v x y : V) : Prop :=
  ∀ s : V → C, s u = s v → (moveGraph G C).Reachable s (s ∘ Equiv.swap x y)

theorem Exchanges.symm_dimer {u v x y : V} (h : Exchanges G C u v x y) : Exchanges G C v u x y :=
  fun s hs ↦ h s hs.symm

theorem Exchanges.symm {u v x y : V} (h : Exchanges G C u v x y) : Exchanges G C u v y x :=
  fun s hs ↦ by rw [Equiv.swap_comm]; exact h s hs

theorem exchanges_self (u v x : V) : Exchanges G C u v x x := fun s _ ↦ by simp

theorem Exchanges.trans {u v x y z : V} (h : Exchanges G C u v x y) (h' : Exchanges G C u v y z)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    Exchanges G C u v x z := by
  intro s hs
  by_cases hxy : x = y
  · rw [hxy]; exact h' s hs
  by_cases hyz : y = z
  · rw [← hyz]; exact h s hs
  by_cases hxz : x = z
  · rw [hxz]; exact exchanges_self u v z s hs
  have h1 := h s hs
  have e1 : ∀ w, w = u ∨ w = v → (s ∘ Equiv.swap x y) w = s w := by
    rintro w (rfl | rfl) <;>
      simp [Equiv.swap_apply_of_ne_of_ne, hxu.symm, hyu.symm, hxv.symm, hyv.symm]
  have h2 := h' (s ∘ Equiv.swap x y) (by rw [e1 u (.inl rfl), e1 v (.inr rfl), hs])
  have e2 : ∀ w, w = u ∨ w = v → ((s ∘ Equiv.swap x y) ∘ Equiv.swap y z) w = s w := by
    rintro w (rfl | rfl)
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hyu.symm hzu.symm, e1 _ (.inl rfl)]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hyv.symm hzv.symm, e1 _ (.inr rfl)]
  have h3 := h ((s ∘ Equiv.swap x y) ∘ Equiv.swap y z)
    (by rw [e2 u (.inl rfl), e2 v (.inr rfl), hs])
  have e : ((s ∘ Equiv.swap x y) ∘ Equiv.swap y z) ∘ Equiv.swap x y = s ∘ Equiv.swap x z := by
    ext w
    simp only [Function.comp_apply]
    congr 1
    simp only [Equiv.swap_apply_def]
    grind
  rw [e] at h3
  exact (h1.trans h2).trans h3

/-- Three moves around a vertex with three neighbours exchange two of them. -/
theorem exchanges_of_claw {c a x y : V} (ha : G.Adj c a) (hx : G.Adj c x) (hy : G.Adj c y)
    (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) : Exchanges G C c a x y := by
  intro s hs
  have hca := ha.ne
  have hcx := hx.ne
  have hcy := hy.ne
  have r1 := reachable_recolour ha hs (s x)
  have r2 := reachable_recolour (s := recolour s c a (s x)) hx (by simp [recolour]) (s y)
  have r3 := reachable_recolour (s := recolour (recolour s c a (s x)) c x (s y)) hy
    (by simp [recolour, hcy.symm, hay.symm, hxy.symm]) (s x)
  have r4 := reachable_recolour
    (s := recolour (recolour (recolour s c a (s x)) c x (s y)) c y (s x)) ha
    (by simp [recolour, hay, hax, hca.symm]) (s c)
  have e : recolour (recolour (recolour (recolour s c a (s x)) c x (s y)) c y (s x)) c a (s c) =
      s ∘ Equiv.swap x y := by
    ext w
    simp only [recolour, Function.comp_apply, Equiv.swap_apply_def]
    grind
  rw [← e]
  exact ((r1.trans r2).trans r3).trans r4

/-- A dimer moves along a path and carries a colour back. -/
theorem exchanges_slide {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) {x y : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (h : Exchanges G C v w (Equiv.swap u w x) (Equiv.swap u w y)) : Exchanges G C u v x y := by
  intro s hs
  by_cases hxy : x = y
  · rw [hxy]; exact exchanges_self u v y s hs
  have hv := huv.ne
  have hw := hvw.ne
  have r1 := reachable_recolour huv hs (s w)
  have r2 := h (recolour s u v (s w)) (by simp [recolour, huw.symm, hw.symm])
  refine (r1.trans r2).trans ?_
  by_cases hxw : x = w
  · -- the vertex `w` is exchanged with `y`
    have hyw : y ≠ w := fun h ↦ hxy (hxw.trans h.symm)
    have r3 := reachable_recolour
      (s := recolour s u v (s w) ∘ Equiv.swap (Equiv.swap u w x) (Equiv.swap u w y)) hvw
      (by simp only [recolour, Function.comp_apply, Equiv.swap_apply_def]; grind) (s y)
    have r4 := reachable_recolour (s := recolour (recolour s u v (s w) ∘
      Equiv.swap (Equiv.swap u w x) (Equiv.swap u w y)) v w (s y)) huv
      (by simp only [recolour, Function.comp_apply, Equiv.swap_apply_def]; grind) (s u)
    refine (r3.trans r4).trans (Eq.subst (motive := fun t ↦ (moveGraph G C).Reachable _ t) ?_
      (SimpleGraph.Reachable.refl _))
    ext z
    simp only [recolour, Function.comp_apply, Equiv.swap_apply_def]
    grind
  by_cases hyw : y = w
  · have r3 := reachable_recolour
      (s := recolour s u v (s w) ∘ Equiv.swap (Equiv.swap u w x) (Equiv.swap u w y)) hvw
      (by simp only [recolour, Function.comp_apply, Equiv.swap_apply_def]; grind) (s x)
    have r4 := reachable_recolour (s := recolour (recolour s u v (s w) ∘
      Equiv.swap (Equiv.swap u w x) (Equiv.swap u w y)) v w (s x)) huv
      (by simp only [recolour, Function.comp_apply, Equiv.swap_apply_def]; grind) (s u)
    refine (r3.trans r4).trans (Eq.subst (motive := fun t ↦ (moveGraph G C).Reachable _ t) ?_
      (SimpleGraph.Reachable.refl _))
    ext z
    simp only [recolour, Function.comp_apply, Equiv.swap_apply_def]
    grind
  · have r3 := reachable_recolour
      (s := recolour s u v (s w) ∘ Equiv.swap (Equiv.swap u w x) (Equiv.swap u w y)) huv
      (by simp only [recolour, Function.comp_apply, Equiv.swap_apply_def]; grind) (s u)
    refine r3.trans (Eq.subst (motive := fun t ↦ (moveGraph G C).Reachable _ t) ?_
      (SimpleGraph.Reachable.refl _))
    ext z
    simp only [recolour, Function.comp_apply, Equiv.swap_apply_def]
    grind

/-! ### Flexible sets of vertices -/

omit [DecidableEq V] in
/-- A property of the oriented edges in a connected set that is kept when an edge is reversed or
moved along a path holds for all edges if it holds for one. -/
theorem forall_edges_of_edge {S : Set V} (hS : (G.induce S).Preconnected) {P : V → V → Prop}
    (hsymm : ∀ u v, P u v → P v u)
    (hslide : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → u ≠ w → P u v → P v w)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ S) (hv₀ : v₀ ∈ S) (h₀ : G.Adj u₀ v₀) (hP : P u₀ v₀) :
    ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → P u v := by
  have step (u v : V) (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) (h : P u v) :
      ∀ w ∈ S, G.Adj v w → P v w := by
    intro w hw hvw
    by_cases huw : u = w
    · rw [← huw]; exact hsymm u v h
    · exact hslide u hu v hv w hw huv hvw huw h
  have key (x y : S) (w : (G.induce S).Walk x y) (hx : ∀ w ∈ S, G.Adj x w → P x w) :
      ∀ w ∈ S, G.Adj y w → P y w := by
    induction w with
    | nil => exact hx
    | cons h _ ih =>
      exact ih (step _ _ (Subtype.prop _) (Subtype.prop _) h (hx _ (Subtype.prop _) h))
  intro u hu v hv huv
  obtain ⟨w⟩ := hS ⟨v₀, hv₀⟩ ⟨u, hu⟩
  exact key _ _ w (step u₀ v₀ hu₀ hv₀ h₀ hP) v hv huv

/-- A connected set of vertices in which a dimer on any edge exchanges any two other vertices on the
same side. -/
structure IsFlexible (G : SimpleGraph V) (side : V → Bool) (C : Type*) (S : Set V) : Prop where
  preconnected : (G.induce S).Preconnected
  exchanges : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∀ x ∈ S, ∀ y ∈ S, side x = side y →
    x ≠ u → x ≠ v → y ≠ u → y ≠ v → Exchanges G C u v x y

variable {side : V → Bool}

/-- It suffices to know the exchanges for one edge. -/
theorem IsFlexible.of_edge (hside : ∀ u v, G.Adj u v → side u ≠ side v) {S : Set V}
    (hS : (G.induce S).Preconnected) {u₀ v₀ : V} (hu₀ : u₀ ∈ S) (hv₀ : v₀ ∈ S)
    (h₀ : G.Adj u₀ v₀) (h : ∀ x ∈ S, ∀ y ∈ S, side x = side y →
      x ≠ u₀ → x ≠ v₀ → y ≠ u₀ → y ≠ v₀ → Exchanges G C u₀ v₀ x y) :
    IsFlexible G side C S := by
  refine ⟨hS, forall_edges_of_edge hS (P := fun u v ↦ ∀ x ∈ S, ∀ y ∈ S, side x = side y →
    x ≠ u → x ≠ v → y ≠ u → y ≠ v → Exchanges G C u v x y) ?_ ?_ hu₀ hv₀ h₀ h⟩
  · intro u v h x hx y hy hxy h1 h2 h3 h4
    exact (h x hx y hy hxy h2 h1 h4 h3).symm_dimer
  · intro u hu v hv w hw huv hvw huw h x hx y hy hxy h1 h2 h3 h4
    have huw' : side w = side u := by
      have h5 := hside u v huv
      have h6 := hside v w hvw
      revert h5 h6
      cases side u <;> cases side v <;> cases side w <;> simp
    have hmem (z : V) (hz : z ∈ S) : Equiv.swap w u z ∈ S := by
      rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    have hsd (z : V) : side (Equiv.swap w u z) = side z := by
      rw [Equiv.swap_apply_def]; split_ifs with e e
      · rw [e, huw']
      · rw [e, huw']
      · rfl
    have hne (z : V) (hzv : z ≠ v) (hzw : z ≠ w) :
        Equiv.swap w u z ≠ u ∧ Equiv.swap w u z ≠ v := by
      have := huv.ne
      have := hvw.ne
      rw [Equiv.swap_apply_def]
      grind
    refine (exchanges_slide hvw.symm huv.symm huw.symm h2 h1 h4 h3 ?_).symm_dimer
    exact (h _ (hmem x hx) _ (hmem y hy) (by rw [hsd, hsd, hxy]) (hne x h1 h2).1 (hne x h1 h2).2
      (hne y h3 h4).1 (hne y h3 h4).2).symm_dimer

/-- Two flexible sets that share an edge and one further vertex on each side have a flexible
union. -/
theorem IsFlexible.union (hside : ∀ u v, G.Adj u v → side u ≠ side v) {S T : Set V}
    (hS : IsFlexible G side C S) (hT : IsFlexible G side C T) {u v a b : V}
    (hu : u ∈ S ∩ T) (hv : v ∈ S ∩ T) (ha : a ∈ S ∩ T) (hb : b ∈ S ∩ T) (huv : G.Adj u v)
    (hab : side a ≠ side b) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    IsFlexible G side C (S ∪ T) := by
  have hconn : (G.induce (S ∪ T)).Preconnected := by
    have h (x : V) (hx : x ∈ S ∪ T) :
        (G.induce (S ∪ T)).Reachable ⟨x, hx⟩ ⟨u, .inl hu.1⟩ := by
      rcases hx with hx | hx
      · exact (hS.preconnected ⟨x, hx⟩ ⟨u, hu.1⟩).map
          (G.induceHomOfLE Set.subset_union_left).toHom
      · exact (hT.preconnected ⟨x, hx⟩ ⟨u, hu.2⟩).map
          (G.induceHomOfLE Set.subset_union_right).toHom
    exact fun x y ↦ (h x.val x.property).trans (h y.val y.property).symm
  refine IsFlexible.of_edge hside hconn (.inl hu.1) (.inl hv.1) huv ?_
  -- a vertex in the intersection on the side of `x`
  have hz (x : V) : ∃ z ∈ S ∩ T, side z = side x ∧ z ≠ u ∧ z ≠ v := by
    by_cases h : side a = side x
    · exact ⟨a, ha, h, hau, hav⟩
    · refine ⟨b, hb, ?_, hbu, hbv⟩
      revert hab h
      cases side a <;> cases side b <;> cases side x <;> simp
  have key (x : V) (hx : x ∈ S ∪ T) (hxu : x ≠ u) (hxv : x ≠ v) (z : V) (hz : z ∈ S ∩ T)
      (hzx : side z = side x) (hzu : z ≠ u) (hzv : z ≠ v) : Exchanges G C u v x z := by
    rcases hx with hx | hx
    · exact hS.exchanges u hu.1 v hv.1 huv x hx z hz.1 hzx.symm hxu hxv hzu hzv
    · exact hT.exchanges u hu.2 v hv.2 huv x hx z hz.2 hzx.symm hxu hxv hzu hzv
  intro x hx y hy hxy hxu hxv hyu hyv
  obtain ⟨z, hz, hzx, hzu, hzv⟩ := hz x
  exact (key x hx hxu hxv z hz hzx hzu hzv).trans
    (key y hy hyu hyv z hz (hzx.trans hxy) hzu hzv).symm hxu hxv hzu hzv hyu hyv

/-! ### The fragments -/

omit [DecidableEq V] in
/-- A dimer can be brought to any edge of a connected graph. -/
theorem exists_reachable_dimer (hG : G.Preconnected) {s : V → C} (hs : HasDimer G s) {u v : V}
    (huv : G.Adj u v) : ∃ s', (moveGraph G C).Reachable s s' ∧ s' u = s' v := by
  classical
  obtain ⟨u₀, v₀, h₀, hs⟩ := hs
  have hS : (G.induce (Set.univ : Set V)).Preconnected := by
    intro x y
    exact (hG x y).map G.induceUnivIso.symm.toEmbedding.toHom
  refine forall_edges_of_edge hS
    (P := fun u v ↦ ∃ s', (moveGraph G C).Reachable s s' ∧ s' u = s' v) ?_ ?_ trivial trivial h₀
    ⟨s, .refl _, hs⟩ u trivial v trivial huv
  · rintro u v ⟨s', h, h'⟩
    exact ⟨s', h, h'.symm⟩
  · rintro u - v - w - huv hvw huw ⟨s', h, h'⟩
    refine ⟨_, h.trans (reachable_recolour huv h' (s' w)), ?_⟩
    simp [recolour, huw.symm]

variable [Fintype V] [DecidableEq C]

/-- No colour except possibly `c₀` occurs on both sides. -/
def IsReduced (side : V → Bool) (c₀ : C) (s : V → C) : Prop :=
  ∀ x y, side x ≠ side y → s x = s y → s x = c₀

omit [Fintype V] [DecidableEq C] in
/-- With a dimer at a fixed edge, all other pairs of equal colours on the two sides can be given the
colour of the dimer. -/
theorem exists_reachable_reduced [Finite V] (hside : ∀ u v, G.Adj u v → side u ≠ side v)
    (hflex : IsFlexible G side C Set.univ) (hdeg : ∀ x a, ∃ y, G.Adj x y ∧ y ≠ a) {u v : V}
    (huv : G.Adj u v) (c₀ : C) (s : V → C) (hu : s u = c₀) (hv : s v = c₀) :
    ∃ s', (moveGraph G C).Reachable s s' ∧ s' u = c₀ ∧ s' v = c₀ ∧ IsReduced side c₀ s' := by
  classical
  have := Fintype.ofFinite V
  induction hn : #{x | s x ≠ c₀} using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hr : IsReduced side c₀ s
    · exact ⟨s, .refl _, hu, hv, hr⟩
    unfold IsReduced at hr
    push Not at hr
    obtain ⟨x, y, hxy, hs, hc⟩ := hr
    have hxu : x ≠ u := by rintro rfl; exact hc hu
    have hxv : x ≠ v := by rintro rfl; exact hc hv
    have hyu : y ≠ u := by rintro rfl; exact hc (hs.trans hu)
    have hyv : y ≠ v := by rintro rfl; exact hc (hs.trans hv)
    -- a neighbour of `x` outside the dimer
    obtain ⟨z, hxz, hzu, hzv⟩ : ∃ z, G.Adj x z ∧ z ≠ u ∧ z ≠ v := by
      have h1 := hside u v huv
      by_cases h : side x = side u
      · obtain ⟨z, hz, hzv⟩ := hdeg x v
        refine ⟨z, hz, ?_, hzv⟩
        rintro rfl
        exact hside _ _ hz h
      · obtain ⟨z, hz, hzu⟩ := hdeg x u
        refine ⟨z, hz, hzu, ?_⟩
        rintro rfl
        have h2 := hside _ _ hz
        revert h h1 h2
        cases side x <;> cases side u <;> cases side z <;> simp
    have hzy : side z = side y := by
      have h2 := hside _ _ hxz
      revert hxy h2
      cases side x <;> cases side y <;> cases side z <;> simp
    have hzx := hxz.ne
    have hyx : y ≠ x := by rintro rfl; exact hxy rfl
    have r1 := hflex.exchanges u trivial v trivial huv y trivial z trivial hzy.symm hyu hyv hzu hzv
      s (hu.trans hv.symm)
    have hd : (s ∘ Equiv.swap y z) x = (s ∘ Equiv.swap y z) z := by
      rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hyx.symm hzx, hs]
    have r2 := reachable_recolour hxz hd c₀
    set s₁ := recolour (s ∘ Equiv.swap y z) x z c₀ with hs₁
    have hu₁ : s₁ u = c₀ := by
      simp only [hs₁, recolour, Function.comp_apply, Equiv.swap_apply_def]; grind
    have hv₁ : s₁ v = c₀ := by
      simp only [hs₁, recolour, Function.comp_apply, Equiv.swap_apply_def]; grind
    have hlt : #{x | s₁ x ≠ c₀} < n := by
      rw [← hn]
      have h1 : ({x | s₁ x ≠ c₀} : Finset V).map (Equiv.swap y z).toEmbedding ⊆
          ({x | s x ≠ c₀} : Finset V).erase x := by
        intro w hw
        obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
        have h2 := (mem_filter.1 hw').2
        simp only [hs₁, recolour, Function.comp_apply] at h2
        rw [mem_erase, mem_filter, Equiv.coe_toEmbedding]
        split_ifs at h2 with h3
        · exact absurd rfl h2
        · refine ⟨?_, mem_univ _, h2⟩
          rw [not_or] at h3
          intro h4
          have h5 : w' = Equiv.swap y z x := by rw [← h4, Equiv.swap_apply_self]
          rw [Equiv.swap_apply_of_ne_of_ne hyx.symm hzx] at h5
          exact h3.1 h5
      have h2 := card_le_card h1
      rw [card_map] at h2
      exact h2.trans_lt (card_erase_lt_of_mem (by simp [hc]))
    obtain ⟨s', h1, h2⟩ := ih _ hlt s₁ hu₁ hv₁ rfl
    exact ⟨s', (r1.trans r2).trans h1, h2⟩

/-- Two configurations with the same number of vertices of each colour on each side, and with a
dimer of one colour on the same edge, are connected by exchanges. -/
theorem reachable_of_card_eq (hflex : IsFlexible G side C Set.univ) {u v : V} (huv : G.Adj u v)
    (s s' : V → C) (hs : s u = s v) (hu : s u = s' u) (hv : s v = s' v)
    (hcard : ∀ b c, #{x | side x = b ∧ s x = c} = #{x | side x = b ∧ s' x = c}) :
    (moveGraph G C).Reachable s s' := by
  induction hn : #{x | s x ≠ s' x} using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h : s = s'
    · rw [h]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    -- a vertex on the side of `x` with the colour that `x` should have
    obtain ⟨y, hy, hy'⟩ : ∃ y, (side y = side x ∧ s y = s' x) ∧ s' y ≠ s' x := by
      by_contra! hno
      have h1 : ({y | side y = side x ∧ s y = s' x} : Finset V) ⊆
          ({y | side y = side x ∧ s' y = s' x} : Finset V) := by
        intro y hy
        have h2 := (mem_filter.1 hy).2
        exact mem_filter.2 ⟨mem_univ y, h2.1, hno y h2⟩
      have h2 := eq_of_subset_of_card_le h1 (hcard _ _).ge
      have h3 : x ∈ ({y | side y = side x ∧ s' y = s' x} : Finset V) := by simp
      rw [← h2] at h3
      exact hx (mem_filter.1 h3).2.2
    have hxu : x ≠ u := by rintro rfl; exact hx hu
    have hxv : x ≠ v := by rintro rfl; exact hx hv
    have hyu : y ≠ u := by rintro rfl; exact hy' (hu ▸ hy.2)
    have hyv : y ≠ v := by rintro rfl; exact hy' (hv ▸ hy.2)
    have r1 := hflex.exchanges u trivial v trivial huv x trivial y trivial hy.1.symm hxu hxv hyu hyv
      s hs
    set s₁ := s ∘ Equiv.swap x y with hs₁
    have hu₁ : s₁ u = s u := by
      rw [hs₁, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxu.symm hyu.symm]
    have hv₁ : s₁ v = s v := by
      rw [hs₁, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxv.symm hyv.symm]
    have hcard₁ : ∀ b c, #{x | side x = b ∧ s₁ x = c} = #{x | side x = b ∧ s' x = c} := by
      intro b c
      rw [← hcard b c]
      refine card_equiv (Equiv.swap x y) fun z ↦ ?_
      simp only [mem_filter, mem_univ, true_and, hs₁, Function.comp_apply]
      have : side (Equiv.swap x y z) = side z := by
        rw [Equiv.swap_apply_def]; split_ifs with e e
        · rw [e, hy.1]
        · rw [e, hy.1]
        · rfl
      rw [this]
    have hlt : #{z | s₁ z ≠ s' z} < n := by
      rw [← hn]
      refine card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
      · have h1 := (mem_filter.1 hz).2
        refine mem_filter.2 ⟨mem_univ z, ?_⟩
        rw [hs₁, Function.comp_apply, Equiv.swap_apply_def] at h1
        split_ifs at h1 with e e
        · rw [e] at h1; exact absurd hy.2 h1
        · rw [e, hy.2]; exact hy'.symm
        · exact h1
      · have h1 := (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ x, hx⟩))).2
        rw [hs₁, Function.comp_apply, Equiv.swap_apply_left] at h1
        exact h1 hy.2
    exact r1.trans (ih _ hlt s₁ (by rw [hu₁, hv₁, hs]) (hu₁.trans hu) (hv₁.trans hv) hcard₁ rfl)

omit [DecidableEq V] in
theorem charge_eq_card (s : V → C) (c : C) : charge side s c =
    #{x | side x = false ∧ s x = c} - (#{x | side x = true ∧ s x = c} : ℤ) := by
  rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib, charge]
  refine sum_congr rfl fun x _ ↦ ?_
  cases side x <;> by_cases h : s x = c <;> simp [h]

/-- **The fragments of the pair-flip model.** Let the graph be bipartite and flexible, with at least
two neighbours for each vertex. Two configurations that both have two neighbours of the same colour
are in the same fragment if and only if they have the same charges. -/
theorem reachable_iff_charge_eq (hside : ∀ u v, G.Adj u v → side u ≠ side v)
    (hflex : IsFlexible G side C Set.univ) (hdeg : ∀ x a, ∃ y, G.Adj x y ∧ y ≠ a)
    {s s' : V → C} (hs : HasDimer G s) (hs' : HasDimer G s') :
    (moveGraph G C).Reachable s s' ↔ charge side s = charge side s' := by
  refine ⟨charge_eq_of_reachable hside, fun hQ ↦ ?_⟩
  have hG : G.Preconnected := fun x y ↦
    (hflex.preconnected ⟨x, trivial⟩ ⟨y, trivial⟩).map G.induceUnivIso.toEmbedding.toHom
  obtain ⟨u, v, huv, h0⟩ := id hs
  obtain ⟨t, ht, htuv⟩ := exists_reachable_dimer hG hs' huv
  let c₀ := s u
  have h1 := reachable_recolour huv htuv c₀
  obtain ⟨r, hr, hru, hrv, hr'⟩ := exists_reachable_reduced hside hflex hdeg huv c₀ s rfl h0.symm
  obtain ⟨r', hr1, hru', hrv', hr1'⟩ := exists_reachable_reduced hside hflex hdeg huv c₀
    (recolour t u v c₀) (by simp [recolour]) (by simp [recolour])
  have hQ' : charge side r = charge side r' := by
    rw [← charge_eq_of_reachable hside hr, hQ,
      charge_eq_of_reachable hside ((ht.trans h1).trans hr1)]
  -- a colour different from `c₀` is on one side only
  have hzero (r : V → C) (hr : IsReduced side c₀ r) (c : C) (hc : c ≠ c₀) :
      #{x | side x = false ∧ r x = c} = 0 ∨ #{x | side x = true ∧ r x = c} = 0 := by
    by_contra! hne
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero hne.1)
    obtain ⟨y, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero hne.2)
    obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨-, hy1, hy2⟩ := mem_filter.1 hy
    exact hc (hx2 ▸ hr x y (by rw [hx1, hy1]; simp) (hx2.trans hy2.symm))
  have hne (b : Bool) (c : C) (hc : c ≠ c₀) :
      #{x | side x = b ∧ r x = c} = #{x | side x = b ∧ r' x = c} := by
    have e := congrFun hQ' c
    rw [charge_eq_card, charge_eq_card] at e
    rcases hzero r hr' c hc with h2 | h2 <;> rcases hzero r' hr1' c hc with h3 | h3 <;>
      cases b <;> omega
  have hcard (b : Bool) (c : C) :
      #{x | side x = b ∧ r x = c} = #{x | side x = b ∧ r' x = c} := by
    by_cases hc : c = c₀
    · rw [hc]
      -- the other colours fill the rest of the side
      have e (q : V → C) : #{x | side x = b ∧ q x = c₀} + #{x | side x = b ∧ q x ≠ c₀} =
          #{x | side x = b} := by
        rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]
      have e' : #{x | side x = b ∧ r x ≠ c₀} = #{x | side x = b ∧ r' x ≠ c₀} := by
        let D : Finset C := (univ.image r ∪ univ.image r').erase c₀
        have h4 (q : V → C) (hq : ∀ x, q x ∈ univ.image r ∪ univ.image r') :
            #{x | side x = b ∧ q x ≠ c₀} = ∑ d ∈ D, #{x | side x = b ∧ q x = d} := by
          rw [card_eq_sum_card_fiberwise (f := q) (t := D) fun x hx ↦
            mem_erase.2 ⟨(mem_filter.1 hx).2.2, hq x⟩]
          refine sum_congr rfl fun d hd ↦ ?_
          rw [filter_filter]
          congr 1
          ext x
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨⟨h5, -⟩, h6⟩; exact ⟨h5, h6⟩
          · rintro ⟨h5, h6⟩; exact ⟨⟨h5, h6 ▸ (mem_erase.1 hd).1⟩, h6⟩
        rw [h4 r fun x ↦ mem_union_left _ (mem_image_of_mem r (mem_univ x)),
          h4 r' fun x ↦ mem_union_right _ (mem_image_of_mem r' (mem_univ x))]
        exact sum_congr rfl fun d hd ↦ hne b d (mem_erase.1 hd).1
      have e1 := e r
      have e2 := e r'
      omega
    · exact hne b c hc
  exact (hr.trans (reachable_of_card_eq hflex huv r r' (hru.trans hrv.symm) (hru.trans hru'.symm)
    (hrv.trans hrv'.symm) hcard)).trans ((ht.trans h1).trans hr1).symm

/-! ### The number of fragments -/

omit [DecidableEq V] [Fintype V] [DecidableEq C] in
/-- A move leads to a configuration with a dimer. -/
theorem hasDimer_iff_of_reachable {s s' : V → C} (h : (moveGraph G C).Reachable s s') :
    HasDimer G s ↔ HasDimer G s' := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h _ ih =>
    rw [← ih]
    obtain ⟨-, u, v, huv, h1, h2, -⟩ := h
    exact ⟨fun _ ↦ ⟨u, v, huv, h2⟩, fun _ ↦ ⟨u, v, huv, h1⟩⟩

omit [DecidableEq V] [Fintype V] [DecidableEq C] in
/-- A configuration without a dimer is a fragment of its own. -/
theorem eq_of_reachable_of_not_hasDimer {s s' : V → C} (hs : ¬HasDimer G s)
    (h : (moveGraph G C).Reachable s s') : s = s' := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons h _ => exact absurd h (not_adj_of_not_hasDimer hs _)

omit [DecidableEq V] in
/-- If the configurations with a dimer are classified by their charges, the fragments are the
configurations without a dimer and the values of the charges of the others. -/
theorem card_fragment [Finite C] (h : ∀ s s' : V → C, HasDimer G s → HasDimer G s' →
      ((moveGraph G C).Reachable s s' ↔ charge side s = charge side s')) :
    Nat.card (moveGraph G C).ConnectedComponent = Nat.card {s : V → C // ¬HasDimer G s} +
      Nat.card (Set.range fun s : {s : V → C // HasDimer G s} ↦ charge side s.val) := by
  classical
  let f : (V → C) → {s : V → C // ¬HasDimer G s} ⊕
      Set.range fun s : {s : V → C // HasDimer G s} ↦ charge side s.val := fun s ↦
    if hs : HasDimer G s then .inr ⟨charge side s, ⟨s, hs⟩, rfl⟩ else .inl ⟨s, hs⟩
  have hf (s s' : V → C) : (moveGraph G C).Reachable s s' ↔ f s = f s' := by
    by_cases hs : HasDimer G s <;> by_cases hs' : HasDimer G s'
    · simp only [f, hs, hs', dite_true]
      rw [h s s' hs hs', Sum.inr.injEq, Subtype.ext_iff]
    · simp only [f, hs, hs', dite_true, dite_false, reduceCtorEq, iff_false]
      exact fun hr ↦ hs' ((hasDimer_iff_of_reachable hr).1 hs)
    · simp only [f, hs, hs', dite_true, dite_false, reduceCtorEq, iff_false]
      exact fun hr ↦ hs ((hasDimer_iff_of_reachable hr).2 hs')
    · simp only [f, hs, hs', dite_false, Sum.inl.injEq, Subtype.mk.injEq]
      exact ⟨eq_of_reachable_of_not_hasDimer hs, fun e ↦ e ▸ .refl _⟩
  have hsurj : Function.Surjective f := by
    rintro (⟨s, hs⟩ | ⟨_, ⟨s, hs⟩, rfl⟩)
    · exact ⟨s, by simp [f, hs]⟩
    · exact ⟨s, by simp [f, hs]⟩
  have : Finite (Set.range fun s : {s : V → C // HasDimer G s} ↦ charge side s.val) :=
    Set.finite_range _
  rw [← Nat.card_sum]
  refine Nat.card_congr (Equiv.ofBijective
    (SimpleGraph.ConnectedComponent.lift f fun s s' w _ ↦ (hf s s').1 w.reachable) ⟨?_, ?_⟩)
  · intro F F'
    induction F using SimpleGraph.ConnectedComponent.ind
    induction F' using SimpleGraph.ConnectedComponent.ind
    exact fun e ↦ SimpleGraph.ConnectedComponent.sound ((hf _ _).2 e)
  · intro y
    obtain ⟨s, hs⟩ := hsurj y
    exact ⟨(moveGraph G C).connectedComponentMk s, hs⟩

end LGT.PairFlip
