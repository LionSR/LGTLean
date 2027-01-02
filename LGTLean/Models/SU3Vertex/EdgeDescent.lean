/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.IntegerGauge

/-!
# The additional column in the passive factor

At the last position the reverse triangle has at least one
vanishing count. Only the two terms from the forward triangle
survive. Their coefficients share a volume, leaving just one
new integer after the diagonal scaling.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable (x y : Fin 3 → ℕ) (t : ℕ)

/-- Nearest coefficient in the final column, after removing the volume. -/
def edgeNear {R : Type*} [CommRing R] : R :=
  near (rates true x y t) (counts x + 1) (counts y)

theorem map_edgeNear {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f (edgeNear x y t) = edgeNear x y t := by
  rw [edgeNear, map_near, map_rates, map_counts_succ, map_counts, map_counts, edgeNear]

theorem edgeNear_pos : (0 : ℝ) < edgeNear x y t := by
  have hp : (0 : Fin 3 → ℝ) ≤ counts x + 1 := add_nonneg (counts_nonneg x) zero_le_one
  have h : Controls (rates true x y t) (counts x + 1) (counts y) := by
    simp only [rates, ite_true, ← factors_left]
    exact controls_factors hp (counts_nonneg y) (Nat.cast_nonneg _)
  exact (denominator_pos true x y t).trans (h.lt_near hp (counts_nonneg y))

theorem cut_vanish (hy : ∃ i, y i = 0) : cut true 0 1 2 (word x y) = 0 := by
  obtain ⟨i, hi⟩ := hy
  have h := (word_powers x y).flip.loop_cut
  simp only [Bool.not_false, volume_zero y hi, map_zero, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (loop_ne_zero true)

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

/-- Cleared action on the rightmost state, including the short-chain case. -/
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
