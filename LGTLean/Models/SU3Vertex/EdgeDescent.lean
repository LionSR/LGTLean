/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.IntegerGauge

/-!
# The annihilation operator `T_B` on the last ket of a chain

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. The product of the three entries of `x` is written `V(x) = x 0 * x 1 * x 2`
(`volume x`). Let `T_B` be the determinant of the irreducible annihilation operators of species `b`
(`tripleAnnihilate true`).

Suppose that the reverse links contain no complete circuit, that is `y i = 0` for some `i`. Then
`|x + 1, y; t⟩` is the last ket of the chain of its sector, and only the terms of `T_B` that remove
circuits `0 → 1 → 2 → 0` contribute:

  `D T_B |x + 1, y; t⟩ = V(x + 1) (c |x, y; t + 1⟩ - V(x) |x - 1, y + 1; t + 1⟩)`,

where `D` (`denominator true x y t`) is the product of the leg factors of `|x + 1, y; t⟩`, and
`c = edgeNear x y t` is a positive integer. The formula gives the additional column needed to
represent the seventh Casimir operator on a whole sector, including its kernel.

## Main definitions

* `LGT.SU3Vertex.LoopChart.edgeNear`: the coefficient `c`.

## Main results

* `LGT.SU3Vertex.LoopChart.edge_descent`: the formula above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable (x y : Fin 3 → ℕ) (t : ℕ)

/-- The coefficient of `|x, y; t + 1⟩` in `D T_B |x + 1, y; t⟩`, divided by
`(x 0 + 1) (x 1 + 1) (x 2 + 1)`, where `D` is the product of the leg factors. -/
def edgeNear {R : Type*} [CommRing R] : R :=
  near (rates true x y t) (counts x + 1) (counts y)

theorem map_edgeNear {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f (edgeNear x y t) = edgeNear x y t := by
  rw [edgeNear, map_near, map_rates, map_counts_succ, map_counts, map_counts, edgeNear]

/-- The coefficient `edgeNear x y t` is positive. -/
theorem edgeNear_pos : (0 : ℝ) < edgeNear x y t := by
  have hp : (0 : Fin 3 → ℝ) ≤ counts x + 1 := add_nonneg (counts_nonneg x) zero_le_one
  have h : Controls (rates true x y t) (counts x + 1) (counts y) := by
    simp only [rates, ite_true, ← factors_left]
    exact controls_factors hp (counts_nonneg y) (Nat.cast_nonneg _)
  exact (denominator_pos true x y t).trans (h.lt_near hp (counts_nonneg y))

/-- The product of the derivatives along the reverse circuit annihilates the monomial `word x y` if
one of the numbers `y i` of reverse links vanishes. -/
theorem cut_vanish (hy : ∃ i, y i = 0) : cut true 0 1 2 (word x y) = 0 := by
  obtain ⟨i, hi⟩ := hy
  have h := (word_powers x y).flip.loop_cut
  simp only [Bool.not_false, volume_zero y hi, map_zero, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (loop_ne_zero true)

/-- The formula for `T_B |x + 1, y; t⟩` in the link variables, if some `y i` vanishes. -/
theorem edge_chart (hy : ∃ i, y i = 0) :
    C (denominator true x y t) *
      chart (tripleAnnihilate true (ket (triangle (x + 1) y) false t)) =
    C (volume (counts (x + 1))) * (C (edgeNear x y t) * word x y -
      C (volume (counts x)) * word (x - 1) (y + 1)) := by
  have h := passive_ket_leg (x + 1) y t
  have hz : descent true (rates true x y t) (counts y) (counts (x + 1))
      (word (x + 1) y) = 0 := by
    rw [descent, cut_vanish _ _ hy]
    simp [cut]
  simp only [counts_add_one, factors_left] at h hz
  change C (denominator true x y t) * _ = _ +
    descent true (rates true x y t) (counts y) (counts x + 1) (word (x + 1) y) at h
  rw [h, hz, add_zero, descent, word_add_left, (word_powers x y).cut_loop, cut_C,
    counts_add_one, ← word_shift, edgeNear]
  simp only [rates, ite_true, shift, Bool.not_false]
  ring

/-- **The action of `T_B` on the last ket of a chain**, where some `y i` vanishes, multiplied by the
product of the leg factors. If some `x i` vanishes as well, the second term on the right has the
coefficient zero. -/
theorem edge_descent (hy : ∃ i, y i = 0) :
    (denominator true x y t : ℂ) • tripleAnnihilate true (ket (triangle (x + 1) y) false t) =
      (volume (counts (x + 1)) : ℂ) •
        ((edgeNear x y t : ℂ) • ket (triangle x y) false (t + 1) -
        (volume (counts x) : ℂ) • ket (triangle (x - 1) (y + 1)) false (t + 1)) := by
  have hp : tripleAnnihilate true (ket (triangle (x + 1) y) false t) ∈
      pairFunctions false (t + 1) := by
    rw [tripleAnnihilate_eq _ (ket_mem_harmonic _ _ _)]
    exact tripleDeriv_mem_pairFunctions (s := false) (ket_pair _ _ _)
  apply chart_injective ((pairFunctions false _).smul_mem _ hp)
    ((pairFunctions false _).smul_mem _ (sub_mem
      ((pairFunctions false _).smul_mem _ (ket_pair _ _ _))
      ((pairFunctions false _).smul_mem _ (ket_pair _ _ _))))
    (harmonic.smul_mem _ (tripleAnnihilate_mem_harmonic _ (ket_mem_harmonic _ _ _)))
    (harmonic.smul_mem _ (sub_mem (harmonic.smul_mem _ (ket_mem_harmonic _ _ _))
      (harmonic.smul_mem _ (ket_mem_harmonic _ _ _))))
  simp only [chart_smul, map_sub, chart_word, edge_chart x y t hy]

end LGT.SU3Vertex.LoopChart

end
