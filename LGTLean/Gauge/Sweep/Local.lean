/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Prepare
import LGTLean.Gauge.Sweep.Symbols

/-!
# The starting configurations form a product

Every unfixed gauge belongs to just one site. All controls live at
one site, which can receive a joint quantum input. Consequently any
choice of a reachable value at each site is simultaneously reachable.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

/-- Original site of a vertex gauge. -/
def address (t : l.Timing) (v : V) :=
  if v ∈ l.core then l.pivot (l.owner v) else t.down v

variable [Fintype M]

omit [Fintype E] in
private theorem where_vertex (t : l.Timing)
    (hv : v ∈ (t.running ∅ e).vertices) : t.address v = e := by
  by_cases he : l.pivot (l.src e) = e
  · have hh : v ∈ l.bank (l.src e) := by
      simpa only [running, he, ↓reduceIte, buffer, live_empty, kept_empty] using hv
    obtain ⟨h1, h2⟩ := l.mem_bank.1 hh
    rw [address, ite_eq_left h1, h2, he]
  obtain ⟨h1, h2⟩ := t.mem_raw.1
    (show v ∈ t.raw e by simpa only [running, he, ↓reduceIte, notMem_empty, seed] using hv)
  rw [address, ite_eq_right h1, h2]

omit [Fintype E] in
private theorem where_control (t : l.Timing) {m : M}
    (hm : m ∈ (t.running ∅ e).controls) : l.pivot l.home = e := by
  by_cases he : l.pivot (l.src e) = e
  · have hh : m ∈ l.central univ (l.src e) := by
      simpa only [running, he, ↓reduceIte, buffer, live_empty] using hm
    by_cases hs : l.src e = l.home
    · rw [← hs, he]
    simp [central, hs] at hh
  simp [running, he, seed] at hm

variable [Finite G]

/-- Product of local ranges, before executing any gates. -/
def start (t : l.Timing) (b : ℕ) (x : l.Input G) (e : E) :=
  l.compact b (t.running ∅ e) x

theorem start_eq (hw : t.Width b) (hb : 0 < b) (e : E) (x y : l.Input G) :
    t.start b x e = t.start b y e ↔ l.agrees (t.running ∅ e) x y :=
  l.compact_eq _ (fits hw hb ⟨empty_subset _, by simp⟩ e) _ _

theorem combine (hw : t.Width b) (hb : 0 < b) (f : E → l.Input G) :
    ∃ x : l.Input G, ∀ e, t.start b x e = t.start b (f e) e := by
  let k := fun v ↦ (f (t.address v)).1.val v
  let x : l.Input G := (⟨k, (f (t.address l.root)).1.property⟩, (f (l.pivot l.home)).2)
  refine ⟨x, fun e ↦ (start_eq hw hb _ _ _).2 ⟨fun v hv ↦ ?_, fun m hm ↦ ?_, fun a ha ↦ ?_⟩⟩
  · change (f (t.address v)).1.val v = _
    rw [t.where_vertex hv]
  · change (f (l.pivot l.home)).2 m = _
    rw [t.where_control hm]
  by_cases hi : l.pivot (l.src e) = e <;> simp [running, buffer, seed, hi] at ha

theorem controls (hl : l.Valid) (hw : t.Width b) (hb : 0 < b) {x y : l.Input G}
    (h : t.start b x (l.pivot l.home) = t.start b y (l.pivot l.home)) :
    x.2 = y.2 := by
  have hh := (start_eq hw hb _ _ _).1 h
  funext m
  exact hh.2.1 m (by simp [pivot t hl, buffer, central])

end LGT.GaugeSweep.Layout.Timing

end
