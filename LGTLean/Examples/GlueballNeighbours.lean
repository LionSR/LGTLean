/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballUniform
import LGTLean.Gauge.Lattices.HypercubicInternal

/-!
# Counting the plaquettes with a common link on a hypercubic torus

Let `(ℤ/L)^D` be the discrete torus with `L ≥ 3`. A plaquette is a pair `(z, i)` of a site and a
coordinate plane. `IsNeighbour z i j` says that the plaquettes `(z, i)` and `(0, j)` are different
and have a link in common. Every plaquette has `8 D - 12` such neighbours.

The file counts these pairs in the form in which they occur in hopping matrices at fixed momentum:
with the plane `j` of the plaquette at the origin fixed, or with the plane `i` of the translated
one fixed. The two agree since `IsNeighbour (-z) j i` is equivalent to `IsNeighbour z i j`.

## Main results

* `LGT.YangMills.sum_neighbour_right`, `LGT.YangMills.sum_neighbour_left`: each plaquette has
  `8 D - 12` neighbours.
* `LGT.YangMills.sum_neighbour_pair`: the sum of `f i + f j` over all neighbouring pairs.
-/

open Matrix

noncomputable section

namespace LGT.YangMills

variable {L D : ℕ}

/-- If the link `e` belongs to the plaquette `p`, its translate by `v` belongs to the translate of
`p`. -/
theorem mem_links_plaquetteShift {e : (Fin D → ZMod L) × Fin D}
    {p : PlaquetteIndex L D} (v : Fin D → ZMod L)
    (he : e ∈ (hypercubicSquares L D p).2.links) :
    torusLinkShift v e ∈ (hypercubicSquares L D (plaquetteShift v p)).2.links := by
  rw [← mem_map_fst_orientedSteps _ false, orientedSteps_plaquetteShift]
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ((mem_map_fst_orientedSteps p false e).2 he)
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, rfl⟩

/-- If `(z, i)` and `(0, j)` are neighbours, so are `(-z, j)` and `(0, i)`. -/
theorem isNeighbour_neg {z : Fin D → ZMod L} {i j : Plane D} (h : IsNeighbour z i j) :
    IsNeighbour (-z) j i := by
  constructor
  · intro he
    have hz : -z = 0 := congrArg Prod.fst he
    have hi : i = j := congrArg Prod.snd he.symm
    exact h.1 (Prod.ext (neg_eq_zero.1 hz) hi)
  obtain ⟨e, he, he'⟩ := Finset.not_disjoint_iff.1 h.2
  have ha := mem_links_plaquetteShift (-z) he'
  have hb := mem_links_plaquetteShift (-z) he
  rw [show plaquetteShift (-z) (0, j) = (-z, j) by
    exact Prod.ext (zero_add _) rfl] at ha
  rw [show plaquetteShift (-z) (z, i) = (0, i) by
    exact Prod.ext (add_neg_cancel _) rfl] at hb
  exact Finset.not_disjoint_iff.2 ⟨_, ha, hb⟩

/-- `(-z, j)` and `(0, i)` are neighbours if and only if `(z, i)` and `(0, j)` are. -/
theorem isNeighbour_neg_iff (z : Fin D → ZMod L) (i j : Plane D) :
    IsNeighbour (-z) j i ↔ IsNeighbour z i j :=
  ⟨fun h ↦ by simpa using isNeighbour_neg h, isNeighbour_neg⟩

variable [NeZero L]

open Classical in
/-- For `L ≥ 3` and a fixed plane `j`, the sum of a constant `u` over all `(z, i)` which are
neighbours of `(0, j)` is `(8 D - 12) u`. -/
theorem sum_neighbour_right (hL : 3 ≤ L) (j : Plane D) (u : ℝ) :
    (∑ z : Fin D → ZMod L, ∑ i : Plane D, if IsNeighbour z i j then u else 0) =
      (8 * D - 12) * u := by
  rw [← Fintype.sum_prod_type' (f := fun z i ↦ if IsNeighbour z i j then u else 0),
    ← sum_card_inter_links hL (0, j), Finset.sum_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, j) : PlaquetteIndex L D))]
  rw [ite_eq_right (fun h ↦ h.1 rfl), zero_add]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h := (Finset.mem_erase.1 hp).1
  rw [card_inter_links_eq hL, ite_eq_right h]
  obtain ⟨z, i⟩ := p
  simp [IsNeighbour, h]

open Classical in
/-- For `L ≥ 3` and a fixed plane `i`, the sum of a constant `u` over all `(z, j)` such that
`(z, i)` and `(0, j)` are neighbours is `(8 D - 12) u`. -/
theorem sum_neighbour_left (hL : 3 ≤ L) (i : Plane D) (u : ℝ) :
    (∑ z : Fin D → ZMod L, ∑ j : Plane D, if IsNeighbour z i j then u else 0) =
      (8 * D - 12) * u := by
  rw [← Equiv.sum_comp (Equiv.neg (Fin D → ZMod L))]
  simpa only [Equiv.neg_apply, isNeighbour_neg_iff] using sum_neighbour_right (L := L) hL i u

open Classical in
/-- For `L ≥ 3`, the sum of `f i + f j` over all `z, i, j` such that `(z, i)` and `(0, j)` are
neighbours is `2 (8 D - 12) ∑_i f i`. -/
theorem sum_neighbour_pair (hL : 3 ≤ L) (f : Plane D → ℝ) :
    (∑ z : Fin D → ZMod L, ∑ i, ∑ j, if IsNeighbour z i j then f i + f j else 0) =
      2 * (8 * D - 12) * ∑ i, f i := by
  have he (z : Fin D → ZMod L) (i j : Plane D) :
      (if IsNeighbour z i j then f i + f j else 0) =
        (if IsNeighbour z i j then f i else 0) + (if IsNeighbour z i j then f j else 0) := by
    split <;> simp
  simp_rw [he, Finset.sum_add_distrib]
  have hh (z : Fin D → ZMod L) :
      (∑ i, ∑ j, if IsNeighbour z i j then f j else 0) =
        ∑ j, ∑ i, if IsNeighbour z i j then f j else 0 := Finset.sum_comm
  simp_rw [hh]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun z j ↦ ∑ i : Plane D,
    if IsNeighbour (L := L) z i j then f j else 0)]
  simp_rw [sum_neighbour_left hL, sum_neighbour_right hL, ← Finset.mul_sum]
  ring

/-- The sum of `f i` over all `z, i, j` with `(z, i) = (0, j)` is `∑_i f i`. -/
theorem sum_same_square (f : Plane D → ℝ) :
    (∑ z : Fin D → ZMod L, ∑ i, ∑ j : Plane D, if (z, i) = (0, j) then f i else 0) =
      ∑ i, f i := by
  simp [Prod.mk.injEq, ite_and]

end LGT.YangMills
