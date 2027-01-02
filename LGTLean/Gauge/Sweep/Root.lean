/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Copy

/-!
# Recovering the boundary gauges in a rooted order

Forgetting the gauges is reversible. To see this, start at the fixed
root and follow unmarked links through each block and then across a
bridge to the next block. The number of bridges is one less than the
number of blocks.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

/-- A connected boundary inside each block. -/
def Connected (l : Layout V E I M) : Prop :=
  ∀ (i : I) (P : V → Prop), (∃ v ∈ l.bank i, P v) →
    (∀ e ∈ l.outgoing i, l.dst e = i → l.mark e = none →
      (P (l.graph.src e) ↔ P (l.graph.dst e))) → ∀ v ∈ l.bank i, P v

/-- A traversal of the blocks from home by unmarked core links. -/
def Rooted (l : Layout V E I M) (level : I → ℕ) : Prop :=
  l.root ∈ l.core ∧ ∀ i ≠ l.home, ∃ e, l.OnCore e ∧ l.mark e = none ∧
    l.dst e = i ∧ level (l.src e) < level i

variable (l)

/-- Block buffers with the gauges at the sites of `S` restored. -/
def active (S : Finset I) (i : I) : Bag V E M :=
  ⟨if i ∈ S then l.bank i else ∅, ∅, l.outgoing i⟩

variable {l}

theorem Room.active (h : l.Room b) (S : Finset I) (i : I) : l.Small b (l.active S i) := by
  apply h.fits (i := i) _ _ Subset.rfl
  split
  exacts [Subset.rfl, empty_subset _]

omit [Fintype M] in
private theorem recover (hc : l.Connected) (S : Finset I) {x y : l.Input G}
    (hi : l.agrees (l.active S i) x y)
    (hv : ∃ v ∈ l.bank i, x.1.val v = y.1.val v) (v : V) (hv' : v ∈ l.bank i) :
    x.1.val v = y.1.val v :=
  hc i (fun v ↦ x.1.val v = y.1.val v) hv
    (fun e he _ hm ↦ result_iff hm (hi.2.2 e he)) v hv'

variable (G)

theorem activate_home (h : l.Room b) (hc : l.Connected) (hr : l.root ∈ l.core) :
    Path (l.Small b) (l.agrees (G := G)) 0 (l.active ∅) (l.active {l.home}) := by
  refine .local l.home (h.active _ _) (h.active _ _) (fun i hi ↦ by simp [active, hi])
    fun x y ↦ ⟨fun hi ↦ ⟨fun v hv ↦ ?_, hi.2⟩,
      fun hi ↦ ⟨fun v hv ↦ by simp [active] at hv, hi.2⟩⟩
  exact recover hc ∅ hi ⟨l.root, l.mem_bank.2 ⟨hr, rfl⟩, x.1.property.trans y.1.property.symm⟩ v
    (by simpa [active] using hv)


private theorem activate (h : l.Room b) (hc : l.Connected) (S : Finset I)
    (he : l.OnCore e) (hm : l.mark e = none) (hd : l.dst e = i) (hs : l.src e ∈ S) :
    Path (l.Small b) (l.agrees (G := G)) 1 (l.active S) (l.active (insert i S)) := by
  refine .refine i (l.src e) ⟨h.active _ _, h.active _ _⟩ (h.active _ _)
    (fun j hj ↦ by simp [active, hj]) (fun x y hi ↦ ?_) (fun x y hi hj ↦ ?_)
  · refine ⟨fun v hv ↦ hi.1 _ ?_, hi.2⟩
    simp only [active, mem_insert_self, ↓reduceIte]
    by_cases hn : i ∈ S
    · simpa only [active, ite_eq_left hn] using hv
    simp [active, hn] at hv
  have h1 := (result_iff hm (hj.2.2 e (l.mem_outgoing.2 ⟨he, rfl⟩))).1
    (hj.1 _ (by simp only [active, ite_eq_left hs]; exact l.mem_bank.2 ⟨he.1, rfl⟩))
  refine ⟨fun v hv ↦ recover hc S hi ⟨_, l.mem_bank.2 ⟨he.2, hd⟩, h1⟩ v ?_, hi.2⟩
  simpa [active] using hv

theorem release_vertices [Fintype I] (h : l.Room b) (hc : l.Connected)
    {level : I → ℕ} (ht : l.Rooted level) :
    Path (l.Small b) (l.agrees (G := G)) (Fintype.card I - 1)
      (l.buffers (fun _ ↦ ∅) l.outgoing) (l.active ∅) := by
  let f := fun S : Finset I ↦ l.active (insert l.home S)
  have hh : Path (l.Small b) (l.agrees (G := G)) (univ.erase l.home).card (f ∅)
      (f (univ.erase l.home)) := by
    refine .ordered _ level f (fun i hi S _ _ hs ↦ ?_)
    obtain ⟨e, he, hm, hd, hl⟩ := ht.2 i (mem_erase.1 hi).1
    have hv : l.src e ∈ insert l.home S := by
      by_cases ho : l.src e = l.home
      · exact mem_insert.2 (Or.inl ho)
      exact mem_insert_of_mem (hs _ (mem_erase.2 ⟨ho, mem_univ _⟩) hl)
    unfold f
    rw [insert_comm]
    exact activate G h hc _ he hm hd hv
  have he : l.active univ = l.buffers (fun _ ↦ ∅) l.outgoing := by
    funext i
    simp [active, buffers]
  rw [card_erase_of_mem (mem_univ _), card_univ] at hh
  simp only [f, insert_erase (mem_univ _), he] at hh
  exact (hh.symm.trans (activate_home G h hc ht.1).symm).mono (by simp)

end LGT.GaugeSweep.Layout

end
