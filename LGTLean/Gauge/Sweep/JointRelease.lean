/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.TreeEdges

/-!
# Bundle delivery and gauge removal in one contact

Read the schedule in reverse. From the parent gauges and an anchor
link, recover the gauge at one vertex of the child. The internal
links then determine all its other gauges. In the same contact
remove every link from the parent to that child.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Tree

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable {p : l.Tree} {S : Finset I} {x y : l.Input G}

omit [Fintype M] in
theorem child_gauges (hc : l.Connected) (hs : l.home ∉ S)
    (hj : j ≠ l.home) (hn : j ∉ S) (hp : p.parent j ∈ insert l.home S)
    (hi : l.agrees (p.state S (p.parent j)) x y) (ht : l.agrees (p.state S j) x y) :
    ∀ v ∈ l.bank j, x.1.val v = y.1.val v := by
  obtain ⟨e, he, h1, h2⟩ := p.anchor j hj
  have hm := p.plain j hj e he h1 h2
  have hr : e ∈ p.retained S (p.parent j) :=
    p.mem_retained.2 ⟨l.mem_outgoing.2 ⟨he, h1⟩, fun h ↦ hn (h2 ▸ h.1)⟩
  have hd := (result_iff hm (hi.2.2 _ hr)).1 (gauges hi hp _ (l.mem_bank.2 ⟨he.1, h1⟩))
  exact recover hs hc ht ⟨_, l.mem_bank.2 ⟨he.2, h2⟩, hd⟩

variable (G)

theorem activate (h : l.Room b) (hc : l.Connected) (hs : l.home ∉ S)
    (hj : j ≠ l.home) (hn : j ∉ S) (hp : p.parent j ∈ insert l.home S) :
    Path (l.Small b) (l.agrees (G := G)) 1 (p.state S) (p.state (insert j S)) := by
  refine .change j (p.parent j) ⟨p.fits h _ _, p.fits h _ _⟩
    ⟨p.fits h _ _, p.fits h _ _⟩ (fun _ h1 h2 ↦ p.fixed h1 h2) (fun x y ↦ ?_)
  constructor
  · rintro ⟨ht, hi⟩
    exact ⟨gain ht (child_gauges hc hs hj hn hp hi ht), gain hi (gauges hi hp)⟩
  rintro ⟨ht, hi⟩
  have hv := gauges ht (mem_insert_of_mem (mem_insert_self ..))
  exact ⟨restore hj hp ht hv, restore hj hp hi hv⟩

variable [Fintype I]

omit [Fintype M] in
theorem final_state (p : l.Tree) {D : Finset (I × I)} (hd : l.bridges ⊆ D) :
    p.state (univ.erase l.home) = l.buffers (fun _ ↦ ∅) (l.ready (D \ p.reserved)) := by
  funext a
  have hh : p.retained (univ.erase l.home) a = l.ready (D \ p.reserved) a := by
    ext e
    simp only [mem_retained, ready, mem_filter, mem_sdiff, p.mem_reserved, mem_erase,
      mem_univ, and_true]
    refine and_congr_right fun he ↦ ?_
    obtain ⟨he, hs⟩ := l.mem_outgoing.1 he
    by_cases ha : a = l.dst e
    · have hn : ¬ (l.dst e ≠ l.home ∧ p.parent (l.dst e) = a) :=
        fun h ↦ p.ne h.1 (h.2.trans ha)
      simp [ha, ha ▸ hn]
    have hb : (a, l.dst e) ∈ D := hd (mem_filter.2 ⟨hs ▸ l.mem_pairs he, ha⟩)
    simp [hb, ha]
  simp [state, insert_erase (mem_univ _), buffers, hh]

/-- All reserved directed pairs, one contact each. -/
theorem finish (p : l.Tree) (h : l.Room b) (hc : l.Connected) (hr : l.root ∈ l.core)
    {D : Finset (I × I)} (hd : l.bridges ⊆ D) :
    Path (l.Small b) (l.agrees (G := G)) p.reserved.card
      (l.buffers (fun _ ↦ ∅) (l.ready (D \ p.reserved))) l.readyLinks := by
  have hh : Path (l.Small b) (l.agrees (G := G)) (univ.erase l.home).card
      (p.state ∅) (p.state (univ.erase l.home)) := by
    refine .ordered _ p.height p.state (fun j hj S hn hs hp ↦ ?_)
    have hu := (mem_erase.1 hj).1
    have hv : l.home ∉ S := fun he ↦ (mem_erase.1 (hs.1 he)).1 rfl
    refine activate G h hc hv hu hn ?_
    by_cases ho : p.parent j = l.home
    · exact mem_insert.2 (.inl ho)
    exact mem_insert_of_mem (hp _ (mem_erase.2 ⟨ho, mem_univ _⟩) (p.lower _ hu))
  rw [p.start, p.final_state hd, card_erase_of_mem (mem_univ _), card_univ] at hh
  have he : l.active ∅ = l.readyLinks := by funext i; simp [active, readyLinks]
  have ha := activate_home G h hc hr
  rw [he] at ha
  simpa only [p.size, Nat.add_zero] using hh.symm.trans ha.symm

end LGT.GaugeSweep.Layout.Tree

end
