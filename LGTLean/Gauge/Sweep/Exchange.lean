/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Live
import LGTLean.Gauge.Sweep.Release

/-!
# Local conservation of information in a row sweep

At the last use of a gauge, the emitted link and its destination
determine the old value. The argument is independent of the order
of unrelated updates.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

theorem Next.stable (h : t.Next S e) (hl : l.Valid) (hi : i ≠ l.src e) :
    t.kept S i = t.kept (insert e S) i := by
  ext v
  by_cases hv : l.owner v = i
  · by_cases hc : v ∈ l.core
    · simp [hc]
    have hd : t.down v ≠ e := fun he ↦ hi
      (hv.symm.trans (h.resident hl (.inr (he ▸ t.enters v hc))))
    have hu : t.up v ≠ e := fun he ↦ hi
      (hv.symm.trans (h.resident hl (.inl (he ▸ t.leaves v hc))))
    simp [hd, hu]
  simp [hv]

omit [Fintype E] in
private theorem sources (h : v ∈ t.kept (insert e S) i) :
    v ∈ t.kept S i ∨ v ∈ t.raw e := by
  simp only [mem_kept, mem_raw, mem_frontier, mem_insert] at h ⊢
  grind

variable [Fintype M]

/-- The home block stores exactly the controls still needed. -/
def buffer (t : l.Timing) (S : Finset E) (i : I) : Bag V E M :=
  ⟨t.kept S i, l.central (l.live S) i, ∅⟩

def seed (t : l.Timing) (e : E) : Bag V E M := ⟨t.raw e, ∅, ∅⟩

variable (G) in
theorem Next.exchange (h : t.Next S e) (hl : l.Valid) (x y : l.Input G) :
    (l.agrees (t.buffer S (l.src e)) x y ∧ l.agrees (t.seed e) x y) ↔
    (l.agrees (t.buffer (insert e S) (l.src e)) x y ∧ l.agrees (output e) x y) := by
  simp only [agrees, buffer, seed, output, notMem_empty, IsEmpty.forall_iff,
    implies_true, and_true, true_and, mem_singleton, forall_eq]
  constructor
  · rintro ⟨⟨hk, hc⟩, hr⟩
    have hh (v) (hv : v ∈ t.kept S (l.src e) ∨ v ∈ t.raw e) :
        x.1.val v = y.1.val v := hv.elim (hk v) (hr v)
    refine ⟨⟨fun v hv ↦ hh v (sources hv), fun m hm ↦
      hc m (l.kept_controls hm)⟩, ?_⟩
    simp only [result, h.available hl hc,
      hh _ (h.before hl (.inl rfl)), hh _ (h.before hl (.inr rfl))]
  rintro ⟨⟨hk, hc⟩, he⟩
  have hctrl := h.recover hl hk hc he
  have hh (v) (hv : v ∈ t.kept S (l.src e) ∨ v ∈ t.raw e) : x.1.val v = y.1.val v := by
    by_cases ha : v ∈ l.core
    · exact hk v (t.mem_kept.2 ⟨.inl ha, hv.elim (fun h ↦ (t.mem_kept.1 h).2)
        fun h ↦ False.elim ((t.mem_raw.1 h).1 ha)⟩)
    by_cases hu : t.up v = e
    · have h1 : x.1.val (l.graph.src e) = y.1.val (l.graph.src e) := by
        simpa only [result, h.available hl hctrl, hk _ (h.destination hl), mul_left_inj] using he
      rwa [← hu, t.leaves v ha] at h1
    exact hk v (h.save hl hv hu)
  exact ⟨⟨fun v h ↦ hh v (.inl h), hctrl⟩, fun v h ↦ hh v (.inr h)⟩

end LGT.GaugeSweep.Layout.Timing

end
