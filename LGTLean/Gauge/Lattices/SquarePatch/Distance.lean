/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquarePatch.Regions
import LGTLean.Gauge.Lattices.TorusDistance

/-!
# Short distances and wraparound in a translated square
-/

open Finset LGT.AbelianDuality

noncomputable section

namespace LGT.SquarePatch

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {x y : ZMod L}

private theorem ordered (h : cycleDist x y ≤ r) (hy : y.val ≤ x.val) :
    x.val ≤ y.val + r ∨ y.val + L ≤ x.val + r := by
  rw [cycleDist, ZMod.valMinAbs_def_pos, ZMod.val_sub hy] at h
  split at h <;> omega

theorem cycle_short (h : cycleDist x y ≤ r) :
    (x.val ≤ y.val + r ∧ y.val ≤ x.val + r) ∨
      y.val + L ≤ x.val + r ∨ x.val + L ≤ y.val + r := by
  rcases le_total y.val x.val with hy | hx
  · have := ordered h hy
    omega
  rw [cycleDist_comm] at h
  have := ordered h hx
  omega

theorem local_short (h : Fits L s) {z : ZMod L} (hx : (x - z).val ≤ 3 * s + 1)
    (hy : (y - z).val ≤ 3 * s + 1) (hd : cycleDist x y < s) :
    (x - z).val < (y - z).val + s ∧ (y - z).val < (x - z).val + s := by
  have he : cycleDist (x - z) (y - z) = cycleDist x y := by
    rw [cycleDist, sub_sub_sub_cancel_right, cycleDist]
  have hi := cycle_short he.le
  have hh := h.space
  omega

theorem short (h : Fits L s) (he : e ∈ box o s) (hf : f ∈ box o s)
    (hd : (linkGeometry L).dist e f < s) :
    (col o e.1 < col o f.1 + s ∧ col o f.1 < col o e.1 + s) ∧
      (row o e.1 < row o f.1 + s ∧ row o f.1 < row o e.1 + s) := by
  obtain ⟨he₁, he₂⟩ := mem_box.1 he
  obtain ⟨hf₁, hf₂⟩ := mem_box.1 hf
  change cycleDist e.1.1 f.1.1 + cycleDist e.1.2 f.1.2 < s at hd
  exact ⟨local_short h he₁ hf₁ (by omega), local_short h he₂ hf₂ (by omega)⟩

theorem rim_gap (h : Fits L s) (he : e ∈ rim o s) :
    (∀ f ∈ east o s, s ≤ (linkGeometry L).dist e f) ∨
      (∀ f ∈ north o s, s ≤ (linkGeometry L).dist e f) := by
  by_contra! hn
  obtain ⟨⟨f, hf, hd⟩, g, hg, hd'⟩ := hn
  obtain ⟨hf, ha⟩ := mem_filter.1 hf
  obtain ⟨hg, hb⟩ := mem_filter.1 hg
  have h₁ := short h (rim_subset he) (core_subset hf) hd
  have h₂ := short h (rim_subset he) (core_subset hg) hd'
  rw [mem_rim] at he
  omega

end LGT.SquarePatch

end
