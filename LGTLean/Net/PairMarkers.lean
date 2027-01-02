/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ColoredPairs

/-!
# Marking two vertices of each colour

Let `f : I → C` be a colouring of a linearly ordered set, and consider the directed edges between
distinct points of `I` (`ManyBody.ArrowPair I`). Mark at most two vertices of every colour by the
tags `0` and `1`, and give the tag `2` to all others. The pairs (colour, tag) are a finer colouring
with at most three classes for each colour. For every directed edge `p` there is then a directed
edge `rep p` whose ends have the same colours as those of `p`, and which is the only directed edge
with its refined colours. It joins marked vertices. Two marks are necessary if both ends have the
same colour.

## Main definitions

* `ManyBody.PairMarkers f`: tags and representatives `rep p` with these properties.

## Main results

* `ManyBody.exists_pairMarkers`: they exist for every colouring of a nonempty set.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C : Type*} [LinearOrder I]
open ArrowPair

/-- Tags of the vertices with values in `{0, 1, 2}`, together with a representative for every pair
of colours of the ends of a directed edge. The representative is the only directed edge whose ends
have its colours and tags. -/
structure PairMarkers (f : I → C) where
  /-- The tag of a vertex. -/
  tag : I → Fin 3
  /-- The directed edge that represents the colours of the ends of `p`. -/
  rep : ArrowPair I → ArrowPair I
  /-- The representative of `p` has the same colours at its ends as `p`. -/
  colors_rep : ∀ p, colors f (rep p) = colors f p
  /-- The representative is the only directed edge with its colours and tags at the ends. -/
  fixed : ∀ p q, colors (fun i ↦ (f i, tag i)) q =
    colors (fun i ↦ (f i, tag i)) (rep p) → q = rep p
  /-- The representative of `p` only depends on the colours of the ends of `p`. -/
  same : ∀ p q, colors f p = colors f q → rep p = rep q

omit [LinearOrder I] in
private theorem exists_pick [Nonempty I] (f : I → C) (g : C → I → Prop) :
    ∃ a : C → I, ∀ c, (∃ i, f i = c ∧ g c i) → f (a c) = c ∧ g c (a c) := by
  classical
  have h (c : C) : ∃ x, (∃ i, f i = c ∧ g c i) → f x = c ∧ g c x := by
    by_cases he : ∃ i, f i = c ∧ g c i
    · exact ⟨he.choose, fun _ ↦ he.choose_spec⟩
    · exact ⟨Classical.arbitrary I, fun h ↦ (he h).elim⟩
  exact Classical.axiomOfChoice h

/-- For every colouring `f` of a nonempty set there are tags and representatives as in
`ManyBody.PairMarkers`. -/
theorem exists_pairMarkers [Nonempty I] (f : I → C) : Nonempty (PairMarkers f) := by
  classical
  obtain ⟨a, ha⟩ := exists_pick f (fun _ _ ↦ True)
  obtain ⟨b, hb⟩ := exists_pick f (fun c i ↦ i ≠ a c)
  have h₁ (i) : f (a (f i)) = f i := (ha _ ⟨i, rfl, trivial⟩).1
  let tag (i : I) : Fin 3 := if i = a (f i) then 0 else if i = b (f i) then 1 else 2
  let g (i) := (f i, tag i)
  have hn (x y) (h : x = a (f x) ∨ x = b (f x)) (e : g y = g x) : y = x := by
    obtain ⟨hf, ht⟩ := Prod.mk.inj e
    unfold tag at ht
    rw [hf] at ht
    split_ifs at ht <;> grind
  let u (p : ArrowPair I) := a (f (src p))
  let v (p : ArrowPair I) := if f (src p) = f (dst p) then b (f (dst p)) else a (f (dst p))
  have hv (p) : u p ≠ v p ∧ f (v p) = f (dst p) := by
    unfold u v
    split
    next h =>
      have he : ∃ i, f i = f (dst p) ∧ i ≠ a (f (dst p)) := by
        by_cases h' : dst p = a (f (dst p))
        · exact ⟨src p, h, by rw [← h']; exact src_ne_dst p⟩
        · exact ⟨dst p, rfl, h'⟩
      rw [h]
      exact ⟨(hb _ he).2.symm, (hb _ he).1⟩
    next h =>
      exact ⟨fun e ↦ h ((h₁ _).symm.trans ((congrArg f e).trans (h₁ _))), h₁ _⟩
  refine ⟨tag, fun p ↦ directed (u p) (v p) (hv p).1, ?_, ?_, ?_⟩
  · intro p
    simp only [colors, src_directed, dst_directed]
    exact Prod.ext (h₁ _) (hv p).2
  · intro p q e
    simp only [colors, src_directed, dst_directed] at e
    apply ArrowPair.ext
    · rw [src_directed]
      exact hn _ _ (.inl (congrArg a (h₁ _).symm)) (congrArg Prod.fst e)
    · rw [dst_directed]
      refine hn _ _ ?_ (congrArg Prod.snd e)
      rw [(hv p).2]
      unfold v
      split <;> simp
  · intro p q e
    obtain ⟨hs, hd⟩ := Prod.mk.inj e
    apply ArrowPair.ext <;> simp [u, v, hs, hd]

end ManyBody

end
