/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Copy

/-!
# Compute boundary links a bundle at a time

The values of all links from block `i` to block `j` can be computed
at `i` in one interaction, without changing `j`. Loops within a block
are private operations.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable (l)

/-- Off-diagonal pairs of communicating blocks. -/
def bridges := l.pairs.filter fun z ↦ z.1 ≠ z.2

/-- The links already available once the pairs in `S` have interacted. -/
def ready (S : Finset (I × I)) (i : I) :=
  (l.outgoing i).filter fun e ↦ i = l.dst e ∨ (i, l.dst e) ∈ S

omit [Fintype M] in
theorem ready_sub (S : Finset (I × I)) (i : I) : l.ready S i ⊆ l.outgoing i :=
  filter_subset ..

omit [Fintype M] in
theorem ready_full : l.ready l.bridges = l.outgoing := by
  funext i
  refine Subset.antisymm (filter_subset ..) (fun e he ↦ mem_filter.2 ⟨he, ?_⟩)
  obtain ⟨h, hi⟩ := l.mem_outgoing.1 he
  rw [← hi]
  exact or_iff_not_imp_left.2 fun hn ↦ mem_filter.2 ⟨l.mem_pairs h, hn⟩

variable {l} {Y : I → Finset E}

private theorem generate {x y : l.Input G}
    (hi : l.agrees (l.buffers (fun _ ↦ univ) Y i) x y)
    (hj : l.agrees (l.buffers (fun _ ↦ univ) Y j) x y)
    (he : e ∈ l.outgoing i) (ht : l.dst e = j) : l.result x e = l.result y e := by
  obtain ⟨⟨hs, hd⟩, hi'⟩ := l.mem_outgoing.1 he
  have hm : l.initial x e = l.initial y e := by
    unfold initial
    cases l.mark e with
    | none => rfl
    | some m => exact hi.2.1 _ (mem_univ m)
  rw [result, result, hi.1 _ (l.mem_bank.2 ⟨hs, hi'⟩), hj.1 _ (l.mem_bank.2 ⟨hd, ht⟩), hm]

variable (G)

private theorem start [Finite I] (h : l.Room b) :
    Path (l.Small b) (l.agrees (G := G)) 0 (l.buffers (fun _ ↦ univ) (fun _ ↦ ∅))
      (l.buffers (fun _ ↦ univ) (l.ready ∅)) := by
  refine .free (h.buffers (fun _ ↦ empty_subset _) _) (h.buffers (l.ready_sub ∅) _)
    (fun i x y ↦ ⟨fun hi ↦ ⟨hi.1, hi.2.1, fun e he ↦ ?_⟩,
      fun hi ↦ ⟨hi.1, hi.2.1, fun e he ↦ False.elim (notMem_empty e he)⟩⟩)
  have ht := mem_filter.1 (show e ∈ l.ready ∅ i from he)
  exact generate hi hi ht.1 (ht.2.resolve_right (notMem_empty _)).symm

private theorem join (h : l.Room b) (S : Finset (I × I)) (i j : I) :
    Path (l.Small b) (l.agrees (G := G)) 1 (l.buffers (fun _ ↦ univ) (l.ready S))
      (l.buffers (fun _ ↦ univ) (l.ready (insert (i, j) S))) := by
  refine .refine i j ⟨h.buffers (l.ready_sub _) _ _, h.buffers (l.ready_sub _) _ _⟩
    (h.buffers (l.ready_sub _) _ _) (fun k hk ↦ ?_) (fun x y hi ↦ ?_)
    (fun x y hi hj ↦ ?_)
  · simp [buffers, ready, hk]
  · refine ⟨hi.1, hi.2.1, fun e he ↦ hi.2.2 e ?_⟩
    obtain ⟨ha, hb⟩ := mem_filter.1 (show e ∈ l.ready S i from he)
    exact mem_filter.2 ⟨ha, hb.imp_right fun h ↦ mem_insert_of_mem h⟩
  refine ⟨hi.1, hi.2.1, fun e he ↦ ?_⟩
  have ht := mem_filter.1 (show e ∈ l.ready (insert (i, j) S) i from he)
  rcases ht.2 with ht' | ht'
  · exact generate hi hi ht.1 ht'.symm
  rcases mem_insert.1 ht' with hj' | hs
  · exact generate hi hj ht.1 (Prod.mk.inj hj').2
  exact hi.2.2 e (mem_filter.2 ⟨ht.1, Or.inr hs⟩)

theorem boundary [Finite I] (h : l.Room b) :
    Path (l.Small b) (l.agrees (G := G)) l.bridges.card
      (l.buffers (fun _ ↦ univ) (fun _ ↦ ∅)) (l.buffers (fun _ ↦ univ) l.outgoing) := by
  have hh := Path.batch l.bridges (fun S ↦ l.buffers (fun _ ↦ univ) (l.ready S))
    (fun i _ S _ _ ↦ join G h S i.1 i.2)
  rw [ready_full] at hh
  simpa only [Nat.zero_add] using (start G h).trans hh

end LGT.GaugeSweep.Layout

end
