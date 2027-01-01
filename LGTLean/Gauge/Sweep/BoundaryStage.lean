/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Release

/-!
# The cost of the boundary stage

After charging one interaction per physical link, only a constant
per block and one per ordered neighboring pair remain.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable [Fintype I] [DecidableEq E]

omit [Fintype M] [DecidableEq I] in
theorem Valid.outputs (hl : l.Valid) :
    l.inner.card + l.remote.card + Fintype.card I = Fintype.card E := by
  have hh : univ.image l.pivot ⊆ l.outer := by
    intro e he
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    exact l.mem_outer.2 (hl.retained i)
  have ht := card_sdiff_add_card_eq_card hh
  rw [card_image_of_injective _ hl.pivot_inj, card_univ] at ht
  rw [add_assoc, remote, ht, inner, card_compl]
  have := card_le_univ l.outer
  omega

/-- Interaction count for the three stages. -/
def cost (l : Layout V E I M) :=
  l.inner.card + l.relayCost + l.remote.card

theorem Valid.cost (hl : l.Valid) : l.cost + 3 =
    Fintype.card E + 2 * Fintype.card I + l.bridges.card + Fintype.card M := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.2 ⟨l.home⟩
  have ht := hl.outputs
  unfold Layout.cost relayCost
  omega

variable (G) in
theorem finish (hl : l.Valid) (h : l.Room b) (hb : 0 < b) (hr : l.Readable)
    (hc : l.Connected) {level : I → ℕ} (ht : l.Rooted level)
    {F : E → Bag V E M} (hp : l.Route G b l.inner.card F (l.place l.loaded)) :
    l.Route G b l.cost F output :=
  (hp.trans (place_relay G hl h hr hc ht)).trans (deliver G hl
    (fun i ↦ h.fits (i := i) (empty_subset _) _ Subset.rfl) hb)

end LGT.GaugeSweep.Layout

end
