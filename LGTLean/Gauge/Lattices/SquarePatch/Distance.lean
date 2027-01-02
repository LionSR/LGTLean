/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquarePatch.Regions
import LGTLean.Gauge.Lattices.TorusDistance

/-!
# The frame of a square is far from one of two paths

On the torus `LGT.squareTorus L` with the vertices `(x, y)`, `x, y : ZMod L`, a link `((x, y), b)`
starts at `(x, y)` and leads to `(x + 1, y)` for `b = false` and to `(x, y + 1)` for `b = true`. Fix
a vertex `o` and a length `s ≥ 1` with `4 s + 1 ≤ L` (`LGT.SquarePatch.Fits L s`). The local
coordinates `(i, j)` of a vertex, or of the starting point of a link, are the representatives in
`{0, …, L - 1}` of the differences of its coordinates from those of `o` modulo `L`
(`LGT.SquarePatch.col o`, `LGT.SquarePatch.row o`).

The distance of two links is the `ℓ¹` distance of their starting points on the torus
(`LGT.AbelianDuality.linkGeometry`). Two links that start in the region `0 ≤ i, j ≤ 3 s + 1` and
have a distance less than `s` have local coordinates that differ by less than `s`: a short way
around the torus is impossible since `4 s + 1 ≤ L`. Consequently each link of the frame
`LGT.SquarePatch.rim o s` of the square `1 ≤ i, j ≤ 2 s + 1` has a distance of at least `s` from
all links of `LGT.SquarePatch.east o s`, or from all links of `LGT.SquarePatch.north o s`. These
contain the two paths from the centre of the square to the vertex `(3 s + 1, 3 s + 1)`.

## Main results

* `LGT.SquarePatch.short` — close links of the region have close local coordinates.
* `LGT.SquarePatch.rim_gap` — a link of the frame is far from one of the two paths.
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

/-- If two residues have distance at most `r` on the cycle, then their representatives `x`, `y` in
`{0, …, L - 1}` differ by at most `r` or by at least `L - r`. -/
theorem cycle_short (h : cycleDist x y ≤ r) :
    (x.val ≤ y.val + r ∧ y.val ≤ x.val + r) ∨
      y.val + L ≤ x.val + r ∨ x.val + L ≤ y.val + r := by
  rcases le_total y.val x.val with hy | hx
  · have := ordered h hy
    omega
  rw [cycleDist_comm] at h
  have := ordered h hx
  omega

/-- Two residues with local coordinates at most `3 s + 1` and distance less than `s` on the cycle
have local coordinates that differ by less than `s`. -/
theorem local_short (h : Fits L s) {z : ZMod L} (hx : (x - z).val ≤ 3 * s + 1)
    (hy : (y - z).val ≤ 3 * s + 1) (hd : cycleDist x y < s) :
    (x - z).val < (y - z).val + s ∧ (y - z).val < (x - z).val + s := by
  have he : cycleDist (x - z) (y - z) = cycleDist x y := by
    rw [cycleDist, sub_sub_sub_cancel_right, cycleDist]
  have hi := cycle_short he.le
  have hh := h.space
  omega

/-- Two links that start in the region `0 ≤ i, j ≤ 3 s + 1` and have distance less than `s` have
local coordinates that differ by less than `s`. -/
theorem short (h : Fits L s) (he : e ∈ box o s) (hf : f ∈ box o s)
    (hd : (linkGeometry L).dist e f < s) :
    (col o e.1 < col o f.1 + s ∧ col o f.1 < col o e.1 + s) ∧
      (row o e.1 < row o f.1 + s ∧ row o f.1 < row o e.1 + s) := by
  obtain ⟨he₁, he₂⟩ := mem_box.1 he
  obtain ⟨hf₁, hf₂⟩ := mem_box.1 hf
  change cycleDist e.1.1 f.1.1 + cycleDist e.1.2 f.1.2 < s at hd
  exact ⟨local_short h he₁ hf₁ (by omega), local_short h he₂ hf₂ (by omega)⟩

/-- Each link of the frame has a distance of at least `s` from all links of `east o s`, or a
distance of at least `s` from all links of `north o s`. -/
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
