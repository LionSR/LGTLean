/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Relay

/-!
# A tree of block interactions

One directed contact per nonroot block is special. It transports
the links between the parent and child and discharges the child's
remaining boundary gauges in the same gate.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

/-- Oriented parent edges in the block graph. The links along any
one of these contacts carry no mark. -/
structure Tree (l : Layout V E I M) where
  parent : I → I
  height : I → ℕ
  lower : ∀ i ≠ l.home, height (parent i) < height i
  anchor : ∀ i ≠ l.home, ∃ e, l.OnCore e ∧ l.src e = parent i ∧ l.dst e = i
  plain : ∀ i ≠ l.home, ∀ e, l.OnCore e → l.src e = parent i → l.dst e = i → l.mark e = none

namespace Tree

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}
variable {p : l.Tree} {S : Finset I} {x y : l.Input G}

omit [Fintype E] [Fintype M] [DecidableEq I] in
theorem ne (p : l.Tree) (h : i ≠ l.home) : p.parent i ≠ i := by
  intro he
  have hh := p.lower i h
  rw [he] at hh
  exact (lt_irrefl _ hh)

variable (p)

/-- Reserved contacts. -/
def reserved [Fintype I] : Finset (I × I) :=
  (univ.erase l.home).image fun i ↦ (p.parent i, i)

omit [Fintype E] [Fintype M] in
theorem mem_reserved [Fintype I] :
    (i, j) ∈ p.reserved ↔ j ≠ l.home ∧ p.parent j = i := by simp [reserved]

omit [Fintype E] [Fintype M] in
theorem size [Fintype I] : p.reserved.card = Fintype.card I - 1 := by
  rw [reserved, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
    card_erase_of_mem (mem_univ _), card_univ]

/-- Remove the links entering the already reactivated blocks. -/
def retained (S : Finset I) (i : I) :=
  (l.outgoing i).filter fun e ↦ ¬(l.dst e ∈ S ∧ p.parent (l.dst e) = i)

omit [Fintype M] in
theorem mem_retained : e ∈ p.retained S i ↔
    e ∈ l.outgoing i ∧ ¬(l.dst e ∈ S ∧ p.parent (l.dst e) = i) :=
  mem_filter

/-- In reverse time, restore gauges at every visited site. -/
def state (S : Finset I) (i : I) : Bag V E M :=
  ⟨if i ∈ insert l.home S then l.bank i else ∅, ∅, p.retained S i⟩

omit [Fintype M] in
theorem start : p.state ∅ = l.active {l.home} := by
  funext i
  simp [state, active, retained]

theorem fits (h : l.Room b) (S : Finset I) (i : I) : l.Small b (p.state S i) := by
  apply h.fits (i := i) _ _ (filter_subset ..)
  split
  exacts [Subset.rfl, empty_subset _]

variable {p}

omit [Fintype M] in
theorem internal (hs : l.home ∉ S) (he : e ∈ l.outgoing i) (hd : l.dst e = i) :
    e ∈ p.retained S i :=
  p.mem_retained.2 ⟨he, fun hh ↦ p.ne (fun h ↦ hs (h ▸ hh.1)) (hh.2.trans hd.symm)⟩

omit [Fintype M] in
theorem recover (hs : l.home ∉ S) (hc : l.Connected)
    (hi : l.agrees (p.state S i) x y)
    (hv : ∃ v ∈ l.bank i, x.1.val v = y.1.val v) (v : V) (hv' : v ∈ l.bank i) :
    x.1.val v = y.1.val v :=
  hc i (fun v ↦ x.1.val v = y.1.val v) hv
    (fun e he hd hm ↦ result_iff hm (hi.2.2 e (internal hs he hd))) v hv'

omit [Fintype M] in
theorem gauges (hi : l.agrees (p.state S i) x y) (hs : i ∈ insert l.home S) :
    ∀ v ∈ l.bank i, x.1.val v = y.1.val v :=
  fun v hv ↦ hi.1 v (by simpa only [state, ite_eq_left hs] using hv)

omit [Fintype M] in
theorem step_kept (p : l.Tree) :
    e ∈ p.retained (insert j S) i ↔
      e ∈ p.retained S i ∧ ¬(l.dst e = j ∧ p.parent j = i) := by
  simp only [mem_retained, mem_insert]
  grind

omit [Fintype M] in
theorem fixed (p : l.Tree) (hi : i ≠ j) (hp : i ≠ p.parent j) :
    p.state S i = p.state (insert j S) i := by
  have he : p.retained S i = p.retained (insert j S) i := by
    ext
    simp [step_kept, Ne.symm hp]
  simp [state, hi, he]

omit [Fintype M] in
theorem gain (hi : l.agrees (p.state S i) x y)
    (hv : ∀ v ∈ l.bank i, x.1.val v = y.1.val v) :
    l.agrees (p.state (insert j S) i) x y := by
  refine ⟨fun v h ↦ hv v ?_, hi.2.1, fun e he ↦ hi.2.2 e (p.step_kept.1 he).1⟩
  simp only [state] at h
  split at h
  exacts [h, (notMem_empty _ h).elim]

omit [Fintype M] in
theorem restore (hj : j ≠ l.home) (hp : p.parent j ∈ insert l.home S)
    (hi : l.agrees (p.state (insert j S) i) x y)
    (hv : ∀ v ∈ l.bank j, x.1.val v = y.1.val v) :
    l.agrees (p.state S i) x y := by
  refine ⟨fun v h ↦ hi.1 v ?_, hi.2.1, fun e he ↦ ?_⟩
  · simp only [state, mem_insert] at h ⊢
    split_ifs at h ⊢ <;> grind
  by_cases hd : l.dst e = j ∧ p.parent j = i
  · obtain ⟨⟨ha, hb⟩, hs⟩ := l.mem_outgoing.1 (p.mem_retained.1 he).1
    have hm := p.plain j hj e ⟨ha, hb⟩ (hs.trans hd.2.symm) hd.1
    have hh : i ∈ insert l.home (insert j S) → x.1.val (l.graph.src e) = y.1.val (l.graph.src e) :=
      fun h ↦ gauges hi h _ (l.mem_bank.2 ⟨ha, hs⟩)
    have ht : i ∈ insert l.home (insert j S) := by
      rw [← hd.2, insert_comm]
      exact mem_insert_of_mem hp
    simp only [result, initial, hm, hh ht, hv _ (l.mem_bank.2 ⟨hb, hd.1⟩)]
  exact hi.2.2 e (p.step_kept.2 ⟨he, hd⟩)

end Tree

end LGT.GaugeSweep.Layout

end
