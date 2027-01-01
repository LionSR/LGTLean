/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Timing

/-!
# Availability of the two endpoints

Before emitting a link, the block knows both endpoints from the
buffer and the fresh site together. Afterwards the destination
remains available, and only the source may have been lost.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

/-- One legal step, with exactly `S` completed. -/
structure Next (t : l.Timing) (S : Finset E) (e : E) : Prop where
  inner : e ∈ l.inner
  fresh : e ∉ S
  past : Earlier l.inner t.score S
  ready : ∀ j ∈ l.inner, t.score j < t.score e → j ∈ S

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Next.done (h : t.Next S e) : Earlier l.inner t.score (insert e S) :=
  h.past.insert h.inner h.ready

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Next.ends (h : t.Next S e) (hl : l.Valid) : l.src e = l.dst e :=
  (hl.interior _ (l.mem_inner.1 h.inner)).1

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Next.resident (h : t.Next S e) (hl : l.Valid) (hi : l.Incident e v) :
    l.owner v = l.src e := by
  rcases hi with rfl | rfl
  exacts [rfl, (h.ends hl).symm]

theorem Next.before (h : t.Next S e) (hl : l.Valid) (hi : l.Incident e v) :
    v ∈ t.kept S (l.src e) ∨ v ∈ t.raw e := by
  by_cases hv : v ∈ l.core
  · exact .inl (t.mem_kept.2 ⟨.inl hv, h.resident hl hi⟩)
  by_cases hd : t.down v = e
  · exact .inr (t.mem_raw.2 ⟨hv, hd⟩)
  left
  refine t.mem_kept.2 ⟨.inr (t.mem_frontier.2 ⟨hv, ?_, ?_⟩), h.resident hl hi⟩
  · exact h.ready _ (l.mem_inner.2 (t.first_inner hv)) (t.first v hv e hi hd)
  intro hu
  have hn : t.up v ≠ e := fun he ↦ h.fresh (he ▸ hu)
  exact h.fresh (h.past.2 _ hu e h.inner (t.last v hv e hi hn))

theorem Next.save (h : t.Next S e) (hl : l.Valid)
    (hv : v ∈ t.kept S (l.src e) ∨ v ∈ t.raw e) (hne : t.up v ≠ e) :
    v ∈ t.kept (insert e S) (l.src e) := by
  simp only [mem_kept, mem_raw, mem_frontier, mem_insert] at hv ⊢
  rcases hv with ⟨hh, hi⟩ | ⟨hc, hd⟩
  · exact ⟨hh.imp_right (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, .inr h2, not_or.2 ⟨hne, h3⟩⟩), hi⟩
  refine ⟨.inr ⟨hc, .inl hd, not_or.2 ⟨hne, ?_⟩⟩, h.resident hl (.inr ?_)⟩
  · intro hu
    have hii : l.Incident e v := .inr (hd ▸ t.enters v hc)
    exact h.fresh (h.past.2 _ hu e h.inner (t.last v hc e hii hne))
  rw [← hd, t.enters v hc]

theorem Next.destination (h : t.Next S e) (hl : l.Valid) :
    l.graph.dst e ∈ t.kept (insert e S) (l.src e) := by
  by_cases hv : l.graph.dst e ∈ l.core
  · exact t.mem_kept.2 ⟨.inl hv, (h.ends hl).symm⟩
  refine h.save hl (h.before hl (.inr rfl)) fun he ↦ t.escape _ hv ?_
  rw [he]

end LGT.GaugeSweep.Layout.Timing

end
