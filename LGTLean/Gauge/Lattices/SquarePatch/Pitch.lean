/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquarePatch.Distance

/-!
# A regular packing on tori of any side length

Both adjacent tiles and the cyclic gap between last and first
have the required clearance.
-/

open Finset LGT.AbelianDuality

noncomputable section

namespace LGT.SquarePatch

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-- Full tiles only. Remainders are left free. -/
abbrev Tile (L w : ℕ) := Fin (L / w) × Fin (L / w)

/-- Lower left corner in torus coordinates. -/
def origin (a : Tile L w) : 𝒱 :=
  (↑(a.1.val * w), ↑(a.2.val * w))

omit [NeZero L] in
theorem room (a : Fin (L / w)) : a.val * w + w ≤ L := by
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ a.isLt).trans (Nat.div_mul_le_self ..)

omit [NeZero L] in
theorem fits (hw : pitch s ≤ w) (hs : 0 < s) (a : Tile L w) : Fits L s :=
  ⟨hs, hw.trans ((Nat.le_add_left ..).trans (room a.1))⟩

theorem locate {a : Fin (L / w)} {x : ZMod L} (hw : pitch s ≤ w) (hs : 0 < s)
    (hx : (x - ↑(a.val * w)).val ≤ 3 * s + 1) :
    a.val * w ≤ x.val ∧ x.val ≤ a.val * w + (3 * s + 1) := by
  have h := room a
  unfold pitch at hw
  have he : (a.val * w : ℕ) + (x - ↑(a.val * w)).val < L := by omega
  have hv := ZMod.val_natCast_of_lt he
  rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel] at hv
  omega

omit [NeZero L] in
private theorem step_le {a b : Fin (L / w)} (h : a < b) :
    a.val * w + w ≤ b.val * w := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem same_tile {a b : Fin (L / w)} {x y : ZMod L} (hw : pitch s ≤ w)
    (hx : (x - ↑(a.val * w)).val ≤ 3 * s + 1)
    (hy : (y - ↑(b.val * w)).val ≤ 3 * s + 1)
    (hd : cycleDist x y < s) : a = b := by
  have hs : 0 < s := (Nat.zero_le _).trans_lt hd
  have ha := locate hw hs hx
  have hb := locate hw hs hy
  have ha' := room a
  have hb' := room b
  have h := cycle_short (le_refl (cycleDist x y))
  unfold pitch at hw
  rcases lt_trichotomy a b with h' | h' | h'
  · have := step_le h'
    omega
  · exact h'
  have := step_le h'
  omega

theorem tile_gap {a b : Tile L w} (hw : pitch s ≤ w) (hne : a ≠ b)
    (he : e ∈ box (origin a) s) (hf : f ∈ box (origin b) s) :
    s ≤ (linkGeometry L).dist e f := by
  by_contra! hd
  change cycleDist e.1.1 f.1.1 + cycleDist e.1.2 f.1.2 < s at hd
  obtain ⟨he₁, he₂⟩ := mem_box.1 he
  obtain ⟨hf₁, hf₂⟩ := mem_box.1 hf
  exact hne (Prod.ext (same_tile hw he₁ hf₁ (by omega))
    (same_tile hw he₂ hf₂ (by omega)))

theorem card_tile (L w : ℕ) : Fintype.card (Tile L w) = (L / w) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, sq]

end LGT.SquarePatch

end
