/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Boundary

/-!
# Propagation inside and across cyclic intervals

Every coordinate within an interval is reached from its first
point by a nonwrapping path. Every interval except the first has
a bridge from a strictly earlier interval.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

variable {x y : ZMod L} {i : Axis L r}

theorem along (hr : 0 < r) (P : ZMod L → Prop)
    (h : ∀ x, index r x = i → index r (x + 1) = i → x + 1 ≠ 0 →
      (P x ↔ P (x + 1))) (hx : index r x = i) : P x ↔ P (low i) := by
  suffices ∀ n, ∀ x : ZMod L, x.val ≤ n → index r x = i → (P x ↔ P (low i)) from
    this _ x le_rfl hx
  intro n
  induction n with
  | zero =>
    intro y hy hi
    by_cases he : y = low i
    · rw [he]
    have := prev_val (back hr hi he).1
    omega
  | succ n ih =>
    intro y hy hi
    by_cases he : y = low i
    · rw [he]
    obtain ⟨hn, hb⟩ := back hr hi he
    have hv := prev_val hn
    have ht := h _ hb (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at ht
    exact ht.symm.trans (ih _ (by omega) hb)

theorem bridge (hr : 0 < r) (hi : i ≠ index r 0) :
    low i ≠ 0 ∧ Side r (low i - 1) ∧ (index r (low i - 1)).val < i.val := by
  have hn : low i ≠ 0 := fun h ↦ hi ((low_index hr i).symm.trans (congrArg _ h))
  have hv := prev_val hn
  rw [low_val hr] at hv
  have hp : (index r (low i - 1)).val < i.val := by
    obtain ⟨ha, -⟩ := bounds hr
      (rfl : index r (low i - 1) = index r (low i - 1))
    by_contra! ht
    have := Nat.mul_le_mul_left r ht
    omega
  refine ⟨hn, .inr (last_step hr (.inr ?_)), hp⟩
  rw [sub_add_cancel, low_index hr]
  exact fun h ↦ hp.ne (congrArg Fin.val h.symm)

theorem interior_pos (h : ¬Side r x) : x ≠ 0 := fun he ↦ h (he ▸ side_zero)

theorem interior_next (hr : 0 < r) (h : ¬Side r x) : x + 1 ≠ 0 :=
  ((step_sides hr x).resolve_right (fun hh ↦ h hh.1)).1

end LGT.SquareTorus.Tile

end
