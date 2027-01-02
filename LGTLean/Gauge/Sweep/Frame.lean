/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.JointRelease
import LGTLean.Gauge.Sweep.Flow
import LGTLean.Gauge.Sweep.Prepare

/-!
# One schedule for the entire boundary

First prepare the link bundles that transport the controls. Then
fill the reserved pairs in decreasing tree order. Both stages reuse
the same space and each pair is charged in just one of the stages.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable {C D : M → I → Prop} {z : I × I} {S T : Finset (I × I)} {m : M}

theorem frame_empty (l : Layout V E I M) (S : Finset (I × I)) :
    l.frame S emptyPacket = l.buffers (fun _ ↦ ∅) (l.ready S) := by
  classical
  unfold frame
  apply congrArg (fun C ↦ l.buffers C (l.ready S))
  funext i
  exact eq_empty_of_forall_notMem fun _ h ↦ (mem_filter.1 h).2

omit [Fintype E] in
theorem home_controls (l : Layout V E I M) (i : I) (m : M) :
    m ∈ l.central univ i ↔ l.atHome m i := by
  by_cases h : i = l.home <;> simp [central, atHome, h]

variable (G)

theorem open_frame [Finite I] (h : l.Room b) (hlocal : ∀ e, l.OnCore e → l.src e = l.dst e →
    l.mark e = none) :
    Path (l.Small b) (l.agrees (G := G)) 0 l.loaded (l.frame ∅ l.atHome) := by
  refine .free (h.buffers (fun _ ↦ empty_subset _) _) (h.frame _ _) (fun i x y ↦ ?_)
  rw [frame_iff]
  refine ⟨fun ha ↦ ⟨ha.1, fun m hm ↦ ha.2.1 _ ((l.home_controls _ _).2 hm), ?_⟩,
    fun ha ↦ ⟨ha.1, fun m hm ↦ ha.2.1 _ ((l.home_controls _ _).1 hm),
      fun e he ↦ (notMem_empty _ he).elim⟩⟩
  intro e he
  obtain ⟨hh, ht⟩ := mem_filter.1 he
  have hd := (ht.resolve_right (notMem_empty _)).symm
  obtain ⟨he, hs⟩ := l.mem_outgoing.1 hh
  simp only [result, initial, hlocal _ he (hs.trans hd.symm),
    ha.1 _ (l.mem_bank.2 ⟨he.1, hs⟩), ha.1 _ (l.mem_bank.2 ⟨he.2, hd⟩)]

variable [Fintype I]

/-- The separated stages cover each directed pair exactly as needed. -/
theorem Flow.close {n : ℕ} (hf : l.Flow n S l.atHome emptyPacket) (p : l.Tree)
    (h : l.Room b) (hr : l.root ∈ l.core) (hc : l.Connected)
    (hlocal : ∀ e, l.OnCore e → l.src e = l.dst e → l.mark e = none)
    (hd : Disjoint S p.reserved) (hcov : l.bridges ⊆ S ∪ p.reserved) :
    Path (l.Small b) (l.agrees (G := G)) (n + p.reserved.card) l.loaded l.readyLinks := by
  have hp := hf G h ∅
  rw [empty_union, frame_empty] at hp
  have ht := p.finish G h hc hr hcov
  have he : (S ∪ p.reserved) \ p.reserved = S := by
    ext a
    rw [mem_sdiff, mem_union]
    exact ⟨fun h ↦ h.1.resolve_right h.2, fun h ↦ ⟨.inl h, disjoint_left.1 hd h⟩⟩
  rw [he] at ht
  simpa only [zero_add] using ((open_frame G h hlocal).trans hp).trans ht

variable [Fintype V] [DecidableEq V] [DecidableEq E] {t : l.Timing}

/-- Count only the excess over one attachment per site. -/
theorem route_of_boundary {k : ℕ} (hl : l.Valid) (hw : t.Width b)
    (hb : 0 < b) (h : l.Room b) (hr : l.Readable)
    (hp : Path (l.Small b) (l.agrees (G := G)) k l.loaded l.readyLinks) :
    l.Route G b (l.inner.card + k + l.remote.card) (t.running ∅) output := by
  have hh : l.Route G b k (l.place l.loaded) (l.place l.readyLinks) := by
    refine hp.place l.pivot l.place hl.place (fun i j e he ↦ ?_)
    simp [place, he]
  have hs := Timing.sweep G hl hw hb
  have he : l.live l.inner = univ := by
    refine eq_univ_iff_forall.2 fun m ↦ ?_
    obtain ⟨e, he, hm, _⟩ := hr m
    exact live_before hm (fun hi ↦ l.mem_inner.1 hi he)
  have ha : Timing.frontierEnd l = l.loaded := by rw [Timing.frontierEnd, he, loaded]
  rw [ha] at hs
  exact (hs.trans hh).trans (deliver G hl
    (fun i ↦ h.fits (i := i) (empty_subset _) _ Subset.rfl) hb)

end LGT.GaugeSweep.Layout

end
