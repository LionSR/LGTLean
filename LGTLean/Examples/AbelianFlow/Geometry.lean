/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusTopologicalDegeneracy

/-!
# Distances on the links of the square torus and crosses of a row and a column

The links of the `L × L` torus are the pairs of a base point in `ℤ_L × ℤ_L` and a direction. The
distance of two links is the sum of the two cyclic distances of their base points
(`linkGeometry L`). The cross at `z = (z₁, z₂)` consists of all links with base point in the column
`z₁` or in the row `z₂` (`windingCuts z`), and `clearance z e` is the smaller of the two cyclic
distances of the base point of `e` from that column and that row.

Every cross has at most `4 L` links. Both winding holonomies can be measured, and both can be
changed, by operators supported on one cross; see `LGT.AbelianFields.labelTest_holonomies_mem` and
`LGT.AbelianFields.windingShift_mem`. So an operator that has to be independent of the winding
should be far from some cross. We show that links with base points in a square of side `k + 1` have
clearance at least `r` from some cross if `2 r + k + 2 ≤ L`.

## Main definitions

* `LGT.AbelianDuality.windingCuts`: the cross.
* `LGT.AbelianDuality.clearance`: the smaller distance from its column and its row.

## Main results

* `LGT.AbelianDuality.card_windingCuts_le`: the number of links of a cross.
* `LGT.AbelianDuality.isDistance_clearance`: the distance coordinate used for observables.
* `LGT.AbelianDuality.exists_clearance_of_square`: a cross far from a given square.
-/

open Finset ManyBody.SpectralFlow

noncomputable section

namespace LGT.AbelianDuality

variable {L : ℕ} [NeZero L]

/-- The cross at `z`: the links of both directions whose base point lies in the column `z.1` or in
the row `z.2`. -/
def windingCuts (z : ZMod L × ZMod L) : Finset (TorusLink L L) :=
  (univ.image (fun x ↦ (x, z.2)) ∪ univ.image (fun y ↦ (z.1, y))) ×ˢ univ

/-- A link belongs to the cross at `z` if and only if its base point lies in the column `z.1` or in
the row `z.2`. -/
theorem mem_windingCuts {z : ZMod L × ZMod L} {e : TorusLink L L} :
    e ∈ windingCuts z ↔ e.1.1 = z.1 ∨ e.1.2 = z.2 := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  simp [windingCuts, or_comm, eq_comm]

/-- A cross has at most `4 L` links. -/
theorem card_windingCuts_le (z : ZMod L × ZMod L) : (windingCuts z).card ≤ 4 * L := by
  rw [windingCuts, card_product, card_univ, Fintype.card_bool]
  have h := card_union_le (univ.image fun x : ZMod L ↦ (x, z.2))
    (univ.image fun y : ZMod L ↦ (z.1, y))
  have h1 := h.trans (Nat.add_le_add card_image_le card_image_le)
  rw [card_univ, ZMod.card] at h1
  omega

/-- The smaller of the cyclic distances of the base point of the link `e` from the column `z.1` and
from the row `z.2`. -/
def clearance (z : ZMod L × ZMod L) (e : TorusLink L L) : ℕ :=
  min (cycleDist e.1.1 z.1) (cycleDist e.1.2 z.2)

/-- The links of the cross have clearance zero. -/
theorem clearance_eq_zero {z : ZMod L × ZMod L} {e : TorusLink L L} (he : e ∈ windingCuts z) :
    clearance z e = 0 := by
  rcases mem_windingCuts.1 he with he | he <;> simp [clearance, he, cycleDist_self]

/-- The function `e ↦ r - clearance z e`, cut off at zero, is 1-Lipschitz. It vanishes on the links
with clearance at least `r`, and has the value `r` on the cross. -/
theorem isDistance_clearance (z : ZMod L × ZMod L) (r : ℕ) :
    (linkGeometry L).IsDistance (fun e ↦ r - clearance z e) := by
  intro x y
  change r - clearance z x ≤ torusDist x.1 y.1 + (r - clearance z y)
  have h1 := cycleDist_triangle y.1.1 x.1.1 z.1
  have h2 := cycleDist_triangle y.1.2 x.1.2 z.2
  rw [cycleDist_comm y.1.1 x.1.1] at h1
  rw [cycleDist_comm y.1.2 x.1.2] at h2
  unfold clearance torusDist
  omega

omit [NeZero L] in
/-- On the cycle `ℤ_L` the points `a + i` and `a` have distance `i`, if `2 i ≤ L`. -/
theorem cycleDist_add_nat (a : ZMod L) {i : ℕ} (hi : 2 * i ≤ L) :
    cycleDist (a + (i : ZMod L)) a = i := by
  rw [cycleDist, add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half (by omega : i ≤ L / 2)]
  rfl

omit [NeZero L] in
/-- If `2 r + k + 2 ≤ L`, there is a cross from which all links with base points in the square
`v + {0, …, k}²` have clearance at least `r`. -/
theorem exists_clearance_of_square (v : ZMod L × ZMod L) {k r : ℕ} (h : 2 * r + k + 2 ≤ L) :
    ∃ z : ZMod L × ZMod L, ∀ e : TorusLink L L,
      (∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L))) →
        r ≤ clearance z e := by
  let f := fun a : ZMod L ↦ a + ((k / 2 : ℕ) : ZMod L) + ((L / 2 : ℕ) : ZMod L)
  have h1 (a : ZMod L) (i : ℕ) (hi : i ≤ k) : r ≤ cycleDist (a + (i : ZMod L)) (f a) := by
    have h2 := cycleDist_triangle (a + ((k / 2 : ℕ) : ZMod L)) (a + (i : ZMod L)) (f a)
    have hhalf : cycleDist (a + ((k / 2 : ℕ) : ZMod L)) (f a) = L / 2 := cycleDist_half _
    rw [hhalf] at h2
    rcases le_total i (k / 2) with h3 | h3
    · have h4 : a + ((k / 2 : ℕ) : ZMod L) = a + (i : ZMod L) + (↑(k / 2 - i) : ZMod L) := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le h3]
      rw [h4, cycleDist_add_nat _ (by omega)] at h2
      omega
    · have h4 : a + (i : ZMod L) = a + ((k / 2 : ℕ) : ZMod L) + (↑(i - k / 2) : ZMod L) := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le h3]
      have h5 : cycleDist (a + ((k / 2 : ℕ) : ZMod L)) (a + (i : ZMod L)) = i - k / 2 := by
        rw [cycleDist_comm, h4, cycleDist_add_nat _ (by omega)]
      rw [h5] at h2
      omega
  refine ⟨(f v.1, f v.2), fun e he ↦ ?_⟩
  obtain ⟨i, j, hi, hj, he⟩ := he
  rw [clearance, he]
  exact le_min (h1 _ _ hi) (h1 _ _ hj)

end LGT.AbelianDuality

end
