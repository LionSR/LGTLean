/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ColoredPairs

/-!
# Two markers per colour suffice for directed pairs

Select one or two vertices of each nonempty colour. Mark them separately
and leave all other vertices of this colour in a common class. Every
original type of edge now has a singleton representative in the refined
partition. This file belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C : Type*} [LinearOrder I]
open ArrowPair

/-- A refinement by three tags, including the unmarked tag. -/
structure PairMarkers (f : I → C) where
  tag : I → Fin 3
  rep : ArrowPair I → ArrowPair I
  colors_rep : ∀ p, colors f (rep p) = colors f p
  fixed : ∀ p q, colors (fun i ↦ (f i, tag i)) q =
    colors (fun i ↦ (f i, tag i)) (rep p) → q = rep p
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
