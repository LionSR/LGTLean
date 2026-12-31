/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquarePatch.Rows

/-!
# The square supports a detour

Every crossing of the cut meets the frame connected to the lower
left corner. The construction does not require a parity choice on
the torus.
-/

open LGT.SquareTorus (pos)
open Finset

noncomputable section

namespace LGT.SquarePatch

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

theorem collar (h : Fits L s) (o : 𝒱) :
    (squareTorus L).Collar (disk o s) (rail o s) (rim o s) (pos o 1 1) := by
  refine ⟨filter_subset _ _, fun e he ↦ (mem_filter.1 he).2, ?_, ?_⟩
  · intro e hs ht
    have hL := h.space
    have := h.pos
    change e.1 ∈ disk o s at hs
    have hc := col_step o e
    have hr := row_step o e
    have hh := mem_disk.1 hs
    rw [mem_disk] at ht
    constructor
    · rw [mem_rim]
      omega
    exact connected (v := e.1) h hs (by omega)
  intro e ht hs
  change e.1 ∉ disk o s at hs
  have hc := col_step o e
  have hr := row_step o e
  have hh := mem_disk.1 ht
  rw [mem_disk] at hs
  constructor
  · rw [mem_rim]
    omega
  exact connected h ht (by omega)

private theorem corner (h : Fits L s) (o : 𝒱) (hi : i ≤ 3 * s + 1)
    (hj : j ≤ 3 * s + 1) (b : Bool) (hb : (if b then j else i) < 3 * s + 1) :
    (pos o i j, b) ∈ core o s ∧ col o (pos o i j) = i ∧ row o (pos o i j) = j := by
  obtain ⟨_, _⟩ := h
  have hx := col_pos (o := o) (j := j) (show i < L by omega)
  have hy := row_pos (o := o) (i := i) (show j < L by omega)
  refine ⟨mem_filter.2 ⟨mem_box.2 ⟨hx.le.trans hi, hy.le.trans hj⟩, ?_⟩, hx, hy⟩
  simpa only [hx, hy] using hb

theorem detour (h : Fits L s) (o : 𝒱) :
    (squareTorus L).Detour (disk o s) (core o s) (east o s) (north o s) (rail o s)
      (rim o s) (pos o 1 1) (pos o (s + 1) (s + 1)) (pos o (3 * s + 1) (3 * s + 1)) := by
  refine ⟨collar h o, in_disk h (by omega) (by omega) (by omega) (by omega), ?_,
    ?_, ?_, filter_subset _ _, filter_subset _ _, ?_⟩
  · obtain ⟨_, _⟩ := h
    rw [mem_disk, col_pos (by omega)]
    omega
  · refine Lattice.Linked.trans (y := pos o (3 * s + 1) (s + 1))
      (across (by omega) ?_) (upward (by omega) ?_)
    · intro k _ hk
      obtain ⟨hb, _, hy⟩ := corner h o hk.le (show s + 1 ≤ 3 * s + 1 by omega) false hk
      exact mem_filter.2 ⟨hb, .inl hy⟩
    intro k _ hk
    obtain ⟨hb, hx, _⟩ := corner h o le_rfl hk.le true hk
    exact mem_filter.2 ⟨hb, .inr hx⟩
  · refine Lattice.Linked.trans (y := pos o (s + 1) (3 * s + 1))
      (upward (by omega) ?_) (across (by omega) ?_)
    · intro k _ hk
      obtain ⟨hb, hx, _⟩ := corner h o (show s + 1 ≤ 3 * s + 1 by omega) hk.le true hk
      exact mem_filter.2 ⟨hb, .inl hx⟩
    intro k _ hk
    obtain ⟨hb, _, hy⟩ := corner h o hk.le le_rfl false hk
    exact mem_filter.2 ⟨hb, .inr hy⟩
  intro e he _
  change e.1 ∈ disk o s at he
  rw [mem_disk] at he
  have := h.pos
  refine mem_filter.2 ⟨mem_box.2 (by omega), ?_⟩
  split <;> omega

end LGT.SquarePatch

end
