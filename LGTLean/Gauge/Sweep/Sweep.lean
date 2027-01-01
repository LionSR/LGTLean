/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Exchange

/-!
# A two-site sweep at bounded capacity

Each interior link needs exactly one update in this schedule, even
if the value at its destination is used for the first time and the
source for the last time in that update.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

variable [Fintype M]

/-- Sufficient width of the moving buffer, including any persistent
controls. -/
def Width (t : l.Timing) (b : ℕ) : Prop :=
  ∀ S, Earlier l.inner t.score S → ∀ i,
    ((t.kept S i).erase l.root).card + (l.central (l.live S) i).card ≤ b

/-- Only the pivot and the site of the current link need to change. -/
def running (t : l.Timing) (S : Finset E) (e : E) :=
  if l.pivot (l.src e) = e then t.buffer S (l.src e)
  else if e ∈ S then output e else t.seed e

omit [Fintype E] in
theorem pivot (t : l.Timing) (hl : l.Valid) (S : Finset E) (i : I) :
    t.running S (l.pivot i) = t.buffer S i := by simp [running, hl.base]

theorem fits (hw : t.Width b) (hb : 0 < b) (hp : Earlier l.inner t.score S) (e : E) :
    l.Small b (t.running S e) := by
  unfold running
  split
  · apply l.small_erase
    simpa only [buffer, card_empty, add_zero] using hw S hp (l.src e)
  apply l.small
  unfold Bag.fits
  split
  · simpa [output] using (show 1 ≤ b from hb)
  simpa [seed] using (t.raw_size e).trans hb

private theorem fixed (h : t.Next S e) (hl : l.Valid) (k : E) (hk : k ≠ l.pivot (l.src e))
    (hk' : k ≠ e) : t.running S k = t.running (insert e S) k := by
  simp only [running, mem_insert, hk', false_or]
  split
  · rename_i hp
    have hi : l.src k ≠ l.src e := fun he ↦ hk (hp.symm.trans (congrArg l.pivot he))
    simp only [buffer, h.stable hl hi, h.unchanged hl hi]
  rfl

variable (G) in
theorem Next.gate (h : t.Next S e) (hl : l.Valid) (hw : t.Width b) (hb : 0 < b) :
    l.Route G b 1 (t.running S) (t.running (insert e S)) := by
  have hn : l.pivot (l.src e) ≠ e := fun he ↦ (l.mem_inner.1 h.inner) (hl.onCore he)
  refine .change (l.pivot (l.src e)) e ⟨fits hw hb h.past _, fits hw hb h.past _⟩
    ⟨fits hw hb h.done _, fits hw hb h.done _⟩ (fixed h hl) (fun x y ↦ ?_)
  have he1 : t.running S e = t.seed e := by simp [running, hn, h.fresh]
  have he2 : t.running (insert e S) e = output e := by simp [running, hn]
  rw [pivot t hl, pivot t hl, he1, he2]
  exact h.exchange G hl x y

end LGT.GaugeSweep.Layout.Timing

end
