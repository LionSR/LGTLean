/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Root
import LGTLean.Gauge.Sweep.ControlRelease
import LGTLean.Net.Routing.Placement

/-!
# The full boundary computation

Distribute the controls, form each bundle, undo distribution, erase
the controls and finally erase the boundary gauges. The nonprivate
cost beyond producing the inter-block links is at most three times
the number of non-root blocks plus the number of control symbols.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable [Fintype I]

def relayCost (l : Layout V E I M) :=
  3 * (Fintype.card I - 1) + l.bridges.card + Fintype.card M

def loaded (l : Layout V E I M) := l.buffers (l.central univ) (fun _ ↦ ∅)

def readyLinks (l : Layout V E I M) (i : I) : Bag V E M := ⟨∅, ∅, l.outgoing i⟩

variable (G) in
theorem relay (h : l.Room b) (hr : l.Readable) (hc : l.Connected)
    {level : I → ℕ} (ht : l.Rooted level) :
    Path (l.Small b) (l.agrees (G := G)) l.relayCost l.loaded l.readyLinks := by
  have h1 := broadcast G h (Y := fun _ ↦ ∅) (fun _ ↦ empty_subset _)
  have h2 := boundary G h
  have h3 := (broadcast G h (Y := l.outgoing) (fun _ ↦ Subset.rfl)).symm
  have h4 := release_controls G h hr
  have h5 := release_vertices G h hc ht
  have he : l.active ∅ = l.readyLinks := by funext i; simp [active, readyLinks]
  rw [he] at h5
  exact ((((h1.trans h2).trans h3).trans h4).trans h5).mono (by unfold relayCost; omega)

variable [DecidableEq E] (l)

/-- Interior sites hold their final values while the boundary is being processed. -/
def standby (e : E) : Bag V E M :=
  ⟨∅, ∅, if e ∈ l.outer then ∅ else {e}⟩

/-- Install the block buffers at the pivots. -/
def place (Z : I → Bag V E M) (e : E) :=
  if l.pivot (l.src e) = e then Z (l.src e) else l.standby e

variable {l}

omit [Fintype I] [DecidableEq I] [Fintype M] in
theorem Valid.place (h : l.Valid) (Z : I → Bag V E M) (i : I) :
    l.place Z (l.pivot i) = Z i := by simp [Layout.place, h.base]

variable (G) in
theorem place_relay (hl : l.Valid) (h : l.Room b) (hr : l.Readable)
    (hc : l.Connected) {level : I → ℕ} (ht : l.Rooted level) :
    l.Route G b l.relayCost (l.place l.loaded) (l.place l.readyLinks) := by
  refine (relay G h hr hc ht).place l.pivot l.place hl.place (fun i j e he ↦ ?_)
  simp [place, he]

end LGT.GaugeSweep.Layout

end
