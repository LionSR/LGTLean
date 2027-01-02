/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Sweep
import LGTLean.Gauge.Sweep.BoundaryStage

/-!
# One circuit plan for every gauge and every control input

After the interior sweep, no interior gauges remain. The plan on
the boundary pivots can now be used unchanged.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

variable [Fintype M]

omit [Fintype M] in
theorem kept_end (t : l.Timing) (i : I) : t.kept l.inner i = l.bank i := by
  ext v
  by_cases h : v ∈ l.core
  · simp [h]
  simp [h, t.last_inner h]

def frontierEnd (l : Layout V E I M) := l.buffers (l.central (l.live l.inner)) (fun _ ↦ ∅)

theorem running_end (t : l.Timing) : t.running l.inner = l.place (frontierEnd l) := by
  funext e
  rw [running, place]
  split
  · simp only [frontierEnd, buffers, buffer, kept_end]
  by_cases he : l.OnCore e
  · simp [he, seed, t.raw_empty he, standby]
  simp [he, standby, output]

variable (G)

theorem sweep (hl : l.Valid) (hw : t.Width b) (hb : 0 < b) :
    l.Route G b l.inner.card (t.running ∅) (l.place (frontierEnd l)) := by
  rw [← t.running_end]
  exact .ordered l.inner t.score t.running (fun e he S hn hp hr ↦
    Next.gate G ⟨he, hn, hp, hr⟩ hl hw hb)

/-- An abstract reversible program for all inputs, including
noncommuting choices of control values. -/
theorem route [Fintype I] (hl : l.Valid) (h : l.Room b) (hw : t.Width b)
    (hb : 0 < b) (hr : l.Readable) (hc : l.Connected)
    {level : I → ℕ} (ht : l.Rooted level) :
    l.Route G b l.cost (t.running ∅) output :=
  finish G hl h hb hr hc ht (by
    have he : l.live l.inner = univ := by
      refine eq_univ_iff_forall.2 fun m ↦ ?_
      obtain ⟨e, he, hm, _⟩ := hr m
      exact live_before hm (fun hi ↦ l.mem_inner.1 hi he)
    simpa only [frontierEnd, he, loaded] using sweep G hl hw hb)

end LGT.GaugeSweep.Layout.Timing

end
