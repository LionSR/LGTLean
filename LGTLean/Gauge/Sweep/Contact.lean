/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Skeleton

/-!
# Moving control values while computing boundary links

The setting is a layout `l : LGT.GaugeSweep.Layout V E I M`: a directed graph with vertices `V`,
links `E` and a root vertex, in which a link may carry a mark `m : M`; a division of the vertices
into blocks `i : I`; a finite set `l.core` of vertices, called boundary vertices here; and one
chosen link for every block, its pivot. For a group `G`, an input `x = (k, c)` consists of a gauge
transformation `k : V → G` with `k root = 1` and of a control value `c m : G` for every mark. The
value of the link `e` is

  `u e = k (src e) * c (mark e) * (k (dst e))⁻¹`   (`LGT.GaugeSweep.Layout.result`),

without the middle factor if `e` has no mark. A link with both ends at boundary vertices is a
boundary link, every other link an interior link. The home block is the block of the root.

A record (`LGT.GaugeSweep.Bag`) is a list of vertices, marks and links; a site with this record
knows the values `k v`, `c m` and `u e` of its entries. A reversible program
(`ManyBody.Routing.Path`) changes the records of one site at no cost, or of two sites at cost one,
such that the sites involved together determine the same data before and after; the costs in the
statements are upper bounds. At all times the record of each site is determined by at most `b` group
elements (`LGT.GaugeSweep.Layout.Small`). In this file the sites are the blocks.

A step on two blocks that computes the boundary links from the block `z.1` to the block `z.2` can
move, copy or remove control values in the two blocks at the same time. Describe the places of the
control values by a relation `C m i`, "the value of `m` is stored in the block `i`". A change from
`C` to `D` is possible in this step if it concerns only the two blocks and if, for each mark `m`,

`m` is stored in one of the two blocks before the step if and only if it is stored in one of them
after the step or some link from `z.1` to `z.2` has the mark `m`.

In the last case `c m` can be recomputed from the gauges at the ends of the link and the value of
the link. These conditions are `LGT.GaugeSweep.Layout.Contact`, and
`LGT.GaugeSweep.Layout.Contact.step` shows that they suffice.

## Main definitions

* `LGT.GaugeSweep.Layout.Contact` — an admissible change of the places of the control values.
* `LGT.GaugeSweep.Layout.frame` — the records after the steps for a set of pairs of blocks.

## Main results

* `LGT.GaugeSweep.Layout.Contact.step` — the change is made in one two-block step.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable {C D : M → I → Prop} {z : I × I} {S T : Finset (I × I)} {m : M}

/-- Some boundary link from the block `z.1` to the block `z.2` has the mark `m`. -/
def Uses (l : Layout V E I M) (z : I × I) (m : M) : Prop :=
  ∃ e, l.OnCore e ∧ l.src e = z.1 ∧ l.dst e = z.2 ∧ l.mark e = some m

/-- The places of the control values may change from `C` to `D` in the step that computes the
boundary links from the block `z.1` to the block `z.2`. Here `C m i` says that the value of the
mark `m` is stored in the block `i`. -/
structure Contact (l : Layout V E I M) (z : I × I) (C D : M → I → Prop) : Prop where
  /-- Nothing changes in the other blocks. -/
  fixed : ∀ m i, i ≠ z.1 → i ≠ z.2 → (C m i ↔ D m i)
  /-- The marks available in the two blocks before the step are those available in them after the
  step, together with the marks of the links from `z.1` to `z.2`. -/
  balance : ∀ m, (C m z.1 ∨ C m z.2) ↔ ((D m z.1 ∨ D m z.2) ∨ l.Uses z m)

open scoped Classical in
/-- The records after the steps for the pairs in `S`: the block `i` stores the gauges at its
boundary vertices, the control values `m` with `C m i`, and the values of the boundary links that
start in `i` and end in `i` or in a block `j` with `(i, j) ∈ S`. -/
def frame (l : Layout V E I M) (S : Finset (I × I)) (C : M → I → Prop) :=
  l.buffers (fun i ↦ univ.filter fun m ↦ C m i) (l.ready S)

/-- Under `l.Room b`, these records are determined by `b` group elements per block. -/
theorem Room.frame (h : l.Room b) (S : Finset (I × I)) (C : M → I → Prop) (i : I) :
    l.Small b (l.frame S C i) := h.buffers (l.ready_sub _) _ _

/-- Two inputs agree on the record `l.frame S C i` if and only if they agree on its gauges, its
control values and its link values. -/
theorem frame_iff (x y : l.Input G) : l.agrees (l.frame S C i) x y ↔
    (∀ v ∈ l.bank i, x.1.val v = y.1.val v) ∧ (∀ m, C m i → x.2 m = y.2 m) ∧
    (∀ e ∈ l.ready S i, l.result x e = l.result y e) := by
  simp [agrees, frame, buffers]

private theorem Contact.rest (h : l.Contact z C D) (ha : i ≠ z.1) (hb : i ≠ z.2) :
    l.frame S C i = l.frame (insert z S) D i := by
  have ht : l.ready S i = l.ready (insert z S) i := by
    ext e
    have hn : (i, l.dst e) ≠ z := fun hh ↦ ha (congrArg Prod.fst hh)
    simp [ready, hn]
  simp only [frame, buffers, ht]
  congr 1
  ext m
  simp [h.fixed m i ha hb]

omit [Fintype M] in
/-- More links are known after the steps for more pairs. -/
theorem ready_mono (h : S ⊆ T) (i : I) : l.ready S i ⊆ l.ready T i := by
  intro e he
  obtain ⟨he, hh⟩ := mem_filter.1 he
  exact mem_filter.2 ⟨he, hh.imp_right (@h _)⟩

variable {x y : l.Input G}

private theorem Contact.make (h : l.Contact z C D) (a : l.agrees (l.frame S C z.1) x y)
    (b : l.agrees (l.frame S C z.2) x y) (hi : i = z.1 ∨ i = z.2) :
    l.agrees (l.frame (insert z S) D i) x y := by
  obtain ⟨ha, _, hc⟩ := (frame_iff x y).1 (show l.agrees (l.frame S C i) x y by
    rcases hi with rfl | rfl <;> assumption)
  obtain ⟨h1, h2, _⟩ := (frame_iff x y).1 a
  obtain ⟨h3, h4, _⟩ := (frame_iff x y).1 b
  have ctrl (m : M) (h' : (D m z.1 ∨ D m z.2) ∨ l.Uses z m) :
      x.2 m = y.2 m := ((h.balance m).2 h').elim (h2 _) (h4 _)
  refine (frame_iff _ _).2 ⟨ha, fun m hm ↦ ctrl m (.inl ?_), fun e he ↦ ?_⟩
  · rcases hi with h | h
    · exact .inl (h ▸ hm)
    exact .inr (h ▸ hm)
  obtain ⟨ho, ht⟩ := mem_filter.1 he
  by_cases hp : (i, l.dst e) = z
  · have hs := congrArg Prod.fst hp
    have hd := congrArg Prod.snd hp
    obtain ⟨⟨h5, h6⟩, h7⟩ := l.mem_outgoing.1 ho
    have hu : l.initial x e = l.initial y e := by
      unfold initial
      cases hm : l.mark e with
      | none => rfl
      | some m => exact ctrl m (.inr ⟨_, ⟨h5, h6⟩, h7.trans hs, hd, hm⟩)
    rw [result, result, hu, h1 _ (l.mem_bank.2 ⟨h5, h7.trans hs⟩),
      h3 _ (l.mem_bank.2 ⟨h6, hd⟩)]
  exact hc e (mem_filter.2 ⟨ho, ht.imp_right fun h ↦ (mem_insert.1 h).resolve_left hp⟩)


private theorem Contact.read (h : l.Contact z C D)
    (a : l.agrees (l.frame (insert z S) D z.1) x y)
    (b : l.agrees (l.frame (insert z S) D z.2) x y)
    (hi : i = z.1 ∨ i = z.2) : l.agrees (l.frame S C i) x y := by
  have hh : l.agrees (l.frame (insert z S) D i) x y := by
    rcases hi with rfl | rfl <;> assumption
  obtain ⟨ha, _, hc⟩ := (frame_iff x y).1 hh
  obtain ⟨h1, h2, h3⟩ := (frame_iff x y).1 a
  obtain ⟨h4, h5, _⟩ := (frame_iff x y).1 b
  refine (frame_iff x y).2 ⟨ha, fun m hm ↦ ?_,
    fun e he ↦ hc _ (ready_mono (subset_insert ..) i he)⟩
  have he : C m z.1 ∨ C m z.2 := by
    rcases hi with hh | hh
    · exact .inl (hh ▸ hm)
    exact .inr (hh ▸ hm)
  rcases (h.balance m).1 he with (hh | hh) | ⟨e, ht, hs, hd, hu⟩
  · exact h2 _ hh
  · exact h5 _ hh
  refine recover_control hu (h1 _ (l.mem_bank.2 ⟨ht.1, hs⟩))
    (h4 _ (l.mem_bank.2 ⟨ht.2, hd⟩)) (h3 _ ?_)
  exact mem_filter.2 ⟨l.mem_outgoing.2 ⟨ht, hs⟩, Or.inr (mem_insert.2
    (.inl (Prod.ext rfl hd)))⟩

variable (G) in
/-- If `l.Room b` and the change from `C` to `D` is admissible at the pair `z`, then one two-block
step computes the links from `z.1` to `z.2` and changes the places of the control values from `C`
to `D`. -/
theorem Contact.step (h : l.Contact z C D) (hroom : l.Room b) (S : Finset (I × I)) :
    Path (l.Small b) (l.agrees (G := G)) 1 (l.frame S C) (l.frame (insert z S) D) :=
  .change z.1 z.2 ⟨hroom.frame .., hroom.frame ..⟩ ⟨hroom.frame .., hroom.frame ..⟩
    (fun _ ↦ h.rest) fun _ _ ↦
      ⟨fun ⟨a, b⟩ ↦ ⟨h.make a b (.inl rfl), h.make a b (.inr rfl)⟩,
       fun ⟨a, b⟩ ↦ ⟨h.read a b (.inl rfl), h.read a b (.inr rfl)⟩⟩

end LGT.GaugeSweep.Layout

end
