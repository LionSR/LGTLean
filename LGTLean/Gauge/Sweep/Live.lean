/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Copy
import LGTLean.Gauge.Sweep.Endpoint

/-!
# Releasing a control during an interior sweep

At the last marked link the output can replace the control as
long as the two endpoint gauges survive. The `Valid` condition
guarantees this through the source, since every target survives.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable {l : Layout V E I M} {e : E} {S T : Finset E} {m : M} {i : I}
  [Fintype M]

open scoped Classical in
/-- Drop a control once it has been used and there are no more uses. -/
def live (l : Layout V E I M) (S : Finset E) : Finset M :=
  univ.filter fun m ↦ ∀ e ∈ S, l.mark e = some m → ∃ a ∉ S, l.mark a = some m

theorem mem_live : m ∈ l.live S ↔
    ∀ e ∈ S, l.mark e = some m → ∃ a ∉ S, l.mark a = some m := by
  simp [live]

@[simp] theorem live_empty (l : Layout V E I M) : l.live ∅ = univ := by
  ext
  simp [mem_live]

theorem live_before (h : l.mark e = some m) (he : e ∉ S) : m ∈ l.live S :=
  mem_live.2 fun _ _ _ ↦ ⟨_, he, h⟩

theorem live_mono (l : Layout V E I M) (h : S ⊆ T) : l.live T ⊆ l.live S := by
  intro m hm
  apply mem_live.2
  intro a ha hh
  obtain ⟨f, hf, h'⟩ := mem_live.1 hm a (h ha) hh
  exact ⟨_, fun he ↦ hf (h he), h'⟩

variable [DecidableEq E] [DecidableEq I] [Fintype E]

omit [DecidableEq I] [Fintype E] in
theorem last_mark (hm : m ∈ l.live S) (h : m ∉ l.live (insert e S)) :
    l.mark e = some m := by
  by_contra he
  apply h
  refine mem_live.2 fun a ha hh ↦ ?_
  obtain ⟨f, hf, h'⟩ := mem_live.1 hm a
    ((mem_insert.1 ha).resolve_left fun h ↦ he (h ▸ hh)) hh
  exact ⟨_, fun h ↦ (mem_insert.1 h).elim (fun h ↦ he (h ▸ h')) hf, h'⟩

namespace Timing.Next

variable {t : l.Timing}

omit [DecidableEq I] in
theorem last_source (h : t.Next S e) (hl : l.Valid)
    (hm : m ∈ l.live S) (hd : m ∉ l.live (insert e S)) :
    l.graph.src e ∈ l.core := by
  have ha := (hl.interior e (l.mem_inner.1 h.inner)).2 m (last_mark hm hd)
  refine ha.2.resolve_right ?_
  rintro ⟨a, ha, he⟩
  exact hd (live_before he (fun hh ↦ l.mem_inner.1 (h.done.1 hh) ha))

theorem unchanged (h : t.Next S e) (hl : l.Valid) (hi : i ≠ l.src e) :
    l.central (l.live S) i = l.central (l.live (insert e S)) i := by
  by_cases he : i = l.home
  · rw [central, central, ite_eq_left he, ite_eq_left he]
    refine Subset.antisymm ?_ (l.live_mono (subset_insert ..))
    intro m hm
    by_contra hd
    exact hi (he.trans ((hl.interior e (l.mem_inner.1 h.inner)).2 m (last_mark hm hd)).1.symm)
  simp [central, he]

theorem available (h : t.Next S e) (hl : l.Valid) {x y : l.Input G}
    (hc : ∀ m ∈ l.central (l.live S) (l.src e), x.2 m = y.2 m) :
    l.initial x e = l.initial y e := by
  unfold initial
  cases hm : l.mark e with
  | none => rfl
  | some m =>
    apply hc
    rw [central, ite_eq_left ((hl.interior e (l.mem_inner.1 h.inner)).2 m hm).1]
    exact live_before hm h.fresh

end Timing.Next


omit [Fintype E] in
theorem kept_controls (l : Layout V E I M) :
    l.central (l.live (insert e S)) i ⊆ l.central (l.live S) i := by
  unfold central
  split
  exacts [l.live_mono (subset_insert ..), Subset.rfl]

variable [Fintype V] [DecidableEq V] {t : l.Timing}

theorem Timing.Next.recover (h : t.Next S e) (hl : l.Valid) {x y : l.Input G}
    (hk : ∀ v ∈ t.kept (insert e S) (l.src e), x.1.val v = y.1.val v)
    (hc : ∀ m ∈ l.central (l.live (insert e S)) (l.src e), x.2 m = y.2 m)
    (he : l.result x e = l.result y e) :
    ∀ m ∈ l.central (l.live S) (l.src e), x.2 m = y.2 m := by
  intro m hm
  unfold central at hm hc
  split at hm
  · rename_i ha
    rw [ite_eq_left ha] at hc
    by_cases hd : m ∈ l.live (insert e S)
    · exact hc m hd
    have hs := h.last_source hl hm hd
    exact recover_control (last_mark hm hd)
      (hk _ (t.mem_kept.2 ⟨.inl hs, rfl⟩)) (hk _ (h.destination hl)) he
  exact (notMem_empty _ hm).elim

end LGT.GaugeSweep.Layout

end
