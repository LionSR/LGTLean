/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Relay

/-!
# One interaction per nonpivot boundary link

Detach each value from its buffer and place it at its physical
address. The buffer itself holds the last value. No cleanup pass
is needed.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable [Fintype I] [DecidableEq E] (l)

/-- Store the final answer at one site. -/
def output (e : E) : Bag V E M := ⟨∅, ∅, {e}⟩

/-- The links of `U` have already been delivered. -/
def issue (U : Finset E) (e : E) : Bag V E M :=
  if l.pivot (l.src e) = e then ⟨∅, ∅, l.outgoing (l.src e) \ U⟩
  else if e ∈ U then output e else l.standby e

variable {l}

omit [Fintype M] [Fintype I] in
theorem issue_empty : l.issue ∅ = l.place l.readyLinks := by
  funext e
  simp [issue, place, readyLinks]

omit [Fintype M] in
theorem Valid.issue_full (hl : l.Valid) : l.issue l.remote = output := by
  funext e
  by_cases hp : l.IsPivot e
  · have hr : l.outgoing (l.src e) \ l.remote = {e} := by
      ext f
      rw [mem_sdiff, mem_outgoing, hl.mem_remote, mem_singleton]
      constructor
      · rintro ⟨⟨hf, h⟩, hn⟩
        have hp' : l.IsPivot f := Classical.byContradiction fun hh ↦ hn ⟨hf, hh⟩
        exact hp'.symm.trans ((congrArg l.pivot h).trans hp)
      rintro rfl
      exact ⟨⟨hl.onCore hp, rfl⟩, fun h ↦ h.2 hp⟩
    rw [issue, ite_eq_left (show l.pivot (l.src e) = e from hp), hr]
    rfl
  rw [issue, ite_eq_right (show l.pivot (l.src e) ≠ e from hp)]
  by_cases hc : l.OnCore e <;> simp [hl.mem_remote, hc, hp, standby, output]

omit [Fintype M] [Fintype I] in
private theorem issue_fits (h : ∀ j, l.Small b (l.readyLinks j))
    (hb : 0 < b) (U : Finset E) (e : E) :
    l.Small b (l.issue U e) := by
  rw [issue]
  split
  · obtain ⟨a, ha, he⟩ := h (l.src e)
    exact ⟨a, ha, fun x y hh ↦ ⟨(he x y hh).1, (he x y hh).2.1,
      fun f hf ↦ (he x y hh).2.2 f (mem_sdiff.1 hf).1⟩⟩
  apply l.small
  unfold standby output Bag.fits
  split_ifs <;> simp [show 1 ≤ b from hb]

omit [Fintype M] [Fintype I] in
private theorem issue_fix (U : Finset E) (e f : E) (h1 : f ≠ e) (h2 : f ≠ l.pivot (l.src e)) :
    l.issue U f = l.issue (insert e U) f := by
  simp only [issue, mem_insert, h1, false_or]
  split
  · rename_i hf
    have he : e ∉ l.outgoing (l.src f) :=
      fun h ↦ h2 (hf.symm.trans (congrArg l.pivot (l.mem_outgoing.1 h).2.symm))
    have ht : l.outgoing (l.src f) \ U = l.outgoing (l.src f) \ insert e U := by
      ext a
      by_cases ha : a = e <;> simp [ha, he]
    rw [ht]
  rfl


variable (G)

omit [Fintype M] in
private theorem issue_one (hl : l.Valid) (h : ∀ j, l.Small b (l.readyLinks j))
    (hb : 0 < b) (he : e ∈ l.remote)
    (U : Finset E) (hu : e ∉ U) : l.Route G b 1 (l.issue U) (l.issue (insert e U)) := by
  have hc := (hl.mem_remote.1 he).1
  have hp : l.pivot (l.src e) ≠ e := (hl.mem_remote.1 he).2
  have ha : l.issue U e = ⟨∅, ∅, ∅⟩ := by simp [issue, hp, hu, standby, hc]
  have hh : l.issue (insert e U) e = output e := by simp [issue, hp]
  have hf (T : Finset E) :
      l.issue T (l.pivot (l.src e)) = ⟨∅, ∅, l.outgoing (l.src e) \ T⟩ := by
    simp [issue, hl.base]
  refine .change e (l.pivot (l.src e)) ⟨issue_fits h hb _ _, issue_fits h hb _ _⟩
    ⟨issue_fits h hb _ _, issue_fits h hb _ _⟩ (issue_fix U e) (fun x y ↦ ?_)
  rw [ha, hh, hf, hf]
  simp only [agrees, output, notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    mem_singleton, forall_eq, mem_sdiff, mem_insert]
  have he' : e ∈ l.outgoing (l.src e) := l.mem_outgoing.2 ⟨hc, rfl⟩
  grind

omit [Fintype M] in
/-- Only nonpivot links still on the boundary require an interaction. -/
theorem deliver (hl : l.Valid) (h : ∀ j, l.Small b (l.readyLinks j)) (hb : 0 < b) :
    l.Route G b l.remote.card (l.place l.readyLinks) output := by
  have hh := Path.batch l.remote l.issue (fun _ he U _ hu ↦ issue_one G hl h hb he U hu)
  rwa [issue_empty, hl.issue_full] at hh

end LGT.GaugeSweep.Layout

end
