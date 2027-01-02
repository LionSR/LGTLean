/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballExchange
import LGTLean.Gauge.Lattices.HypercubicNeighbourCount

/-!
# Hopping between translates of one oriented plaquette

To second order in the magnetic coupling, the hopping amplitude between two different oriented
plaquettes `i`, `j` of the torus `(ℤ/L)^D` is proportional to `squareExchange N i j`. This number
is the sum over their common links of `parallelExchange N` or `oppositeExchange N`, according to
whether they traverse the link in the same or in the opposite direction.

The trace of the band matrix at momentum `k` contains only the amplitudes between translates of
the same plaquette with the same orientation. Two different translates with a common link always
traverse it in opposite directions, and they differ by a unit vector in the plane of the
plaquette. Hence, for `L ≥ 3` and `x ≠ y`, the sum over all planes and both orientations of the
amplitude from `y` to `x` is `2 (D - 1) oppositeExchange N` if `x - y = ± e_μ` for some `μ`, and
`0` otherwise.

## Main results

* `LGT.YangMills.squareExchange_translate`: the amplitude between two translates.
* `LGT.YangMills.sum_squareExchange_translate`: the sum over the planes and orientations.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ}

private theorem eq_of_shared_step {x y : Fin D → ZMod L} {q : Plane D} {s r : Bool}
    {e : (Fin D → ZMod L) × Fin D}
    (hx : (e, r) ∈ orientedSteps (x, q) s) (hy : (e, r) ∈ orientedSteps (y, q) s) :
    x = y := by
  obtain ⟨z, κ⟩ := e
  have hn := q.property.ne
  cases s <;> cases r <;>
    simp only [orientedSteps, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps_forward, Lattice.Path.steps,
      Lattice.Path.steps_cast, reverseSteps, List.map_cons, Prod.map_apply, id_eq, Bool.not_false,
      Bool.not_true, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.mem_cons, Prod.mk.injEq, and_true, and_false, List.not_mem_nil,
      or_self, or_false, false_or] at hx hy
  all_goals
    rcases hx with ⟨hx, h⟩ | ⟨hx, h⟩ <;> rcases hy with ⟨hy, h'⟩ | ⟨hy, h'⟩ <;>
      first
      | exact hx.symm.trans hy
      | exact add_right_cancel (hx.symm.trans hy)
      | exact absurd (h.symm.trans h') hn
      | exact absurd (h'.symm.trans h) hn

/-- Let `L ≥ 3` and `x ≠ y`. For the plaquettes at `x` and `y` in the same plane `q` with the same
orientation, the coefficient is `oppositeExchange N` if `x - y` is plus or minus a unit vector of
the plane `q`, and `0` otherwise. -/
theorem squareExchange_translate (hL : 3 ≤ L) (N : ℕ) {x y : Fin D → ZMod L} (hxy : x ≠ y)
    (q : Plane D) (s : Bool) :
    squareExchange N ((x, q), s) ((y, q), s) =
      if ∃ μ, (μ = q.val.1 ∨ μ = q.val.2) ∧
        (x = y + Pi.single μ 1 ∨ y = x + Pi.single μ 1)
      then oppositeExchange N else 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hp : (x, q) ≠ (y, q) := fun h ↦ hxy (congrArg Prod.fst h)
  rw [squareExchange]
  dsimp only
  by_cases hd : Disjoint (hypercubicSquares L D (x, q)).2.links
      (hypercubicSquares L D (y, q)).2.links
  · rw [Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.sum_empty,
      ite_eq_right (mt (not_disjoint_links_hypercubicSquares_iff hxy q).2 (not_not.2 hd))]
  · obtain ⟨e, he⟩ := Finset.card_eq_one.1
      (le_antisymm (card_inter_links_hypercubicSquares_le hL hp)
      (Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1
        (mt Finset.disjoint_iff_inter_eq_empty.2 hd))))
    obtain ⟨hi, hj⟩ := Finset.mem_inter.1 (he.symm ▸ Finset.mem_singleton_self e :
      e ∈ (hypercubicSquares L D (x, q)).2.links ∩ (hypercubicSquares L D (y, q)).2.links)
    have hx := mem_squareDirection (i := ((x, q), s)) hi
    have hy := mem_squareDirection (i := ((y, q), s)) hj
    rw [ite_eq_left ((not_disjoint_links_hypercubicSquares_iff hxy q).1 hd),
      he, Finset.sum_singleton, ite_eq_right]
    intro h
    rw [h] at hx
    exact hxy (eq_of_shared_step hx hy)

private theorem axis_eq_of_step [Fact (1 < L)] {x y : Fin D → ZMod L} {μ ν : Fin D}
    (hμ : x = y + Pi.single μ 1 ∨ y = x + Pi.single μ 1)
    (hν : x = y + Pi.single ν 1 ∨ y = x + Pi.single ν 1) : μ = ν := by
  by_contra hn
  have he : x μ = y μ := by
    rcases hν with h | h
    · simpa [hn] using congrFun h μ
    · simpa [hn] using (congrFun h μ).symm
  rcases hμ with h | h <;> simpa [he] using congrFun h μ

/-- Let `L ≥ 3` and `x ≠ y`. The sum of the coefficients between the plaquettes at `x` and `y` over
all planes and both orientations is `2 (D - 1) oppositeExchange N` if `x - y` is plus or minus a
unit vector, and `0` otherwise. -/
theorem sum_squareExchange_translate (hL : 3 ≤ L) (N : ℕ) {x y : Fin D → ZMod L}
    (hxy : x ≠ y) :
    (∑ q : Plane D × Bool, squareExchange N ((x, q.1), q.2) ((y, q.1), q.2)) =
      if ∃ μ : Fin D, x = y + Pi.single μ 1 ∨ y = x + Pi.single μ 1
      then 2 * ((D - 1 : ℕ) : ℝ) * oppositeExchange N else 0 := by
  have : NeZero L := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, squareExchange_translate hL N hxy, Finset.sum_add_distrib]
  split_ifs with h
  · obtain ⟨μ, hμ⟩ := h
    have eq (q : Plane D) :
        (∃ ν, (ν = q.val.1 ∨ ν = q.val.2) ∧
          (x = y + Pi.single ν 1 ∨ y = x + Pi.single ν 1)) ↔
          (μ = q.val.1 ∨ μ = q.val.2) := by
      exact ⟨fun ⟨ν, hν, hv⟩ ↦ (axis_eq_of_step hμ hv).symm ▸ hν, fun h ↦ ⟨μ, h, hμ⟩⟩
    simp_rw [eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_directions_containing]
    ring
  have eq (q : Plane D) :
      ¬ ∃ ν, (ν = q.val.1 ∨ ν = q.val.2) ∧
          (x = y + Pi.single ν 1 ∨ y = x + Pi.single ν 1) :=
    fun ⟨ν, _, hv⟩ ↦ h ⟨ν, hv⟩
  simp [eq]

end LGT.YangMills
