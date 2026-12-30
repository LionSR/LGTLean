/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirBand
import LGTLean.Models.SU3Vertex.CasimirRational

/-!
# Rational nine-diagonal action on the original kets

Column `i` is supported between `i - 4` and `i + 4`, inclusive. It reaches both
extremes whenever available. There is no change of basis and no Gram matrix
in the statement.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- Column number `i` needs at most nine coefficients. -/
def casimirWindow {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun l ↦ i.val ≤ l.val + 4 ∧ l.val ≤ i.val + 4

theorem mem_casimirWindow {n : ℕ} {i l : Fin n} :
    l ∈ casimirWindow i ↔ i.val ≤ l.val + 4 ∧ l.val ≤ i.val + 4 := by
  simp [casimirWindow]

theorem card_casimirWindow_le {n : ℕ} (i : Fin n) : (casimirWindow i).card ≤ 9 := by
  refine le_trans (Finset.card_le_card_of_injOn (fun l ↦ l.val + 4 - i.val)
    (t := Finset.range 9) ?_ ?_) (Finset.card_range _).le
  · intro l hl
    rw [Finset.mem_coe, mem_casimirWindow] at hl
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only
    omega
  · intro l hl r hr he
    rw [Finset.mem_coe, mem_casimirWindow] at hl hr
    dsimp only at he
    omega

/-- Rational coordinates of all columns and exact support at distance four. -/
def IsCasimirBand (s : Bool) (t a b c d e f : ℕ)
    (A : Matrix (Fin (chainLength d e f + 1)) (Fin (chainLength d e f + 1)) ℚ) : Prop :=
  ∀ i : Fin (chainLength d e f + 1), seventhCasimir (chainKet s t a b c d e f i) =
      ∑ l, (A l i : ℂ) • chainKet s t a b c d e f l ∧
    ∀ l, (A l i ≠ 0 → l ∈ casimirWindow i) ∧
      (l.val = i.val + 4 ∨ i.val = l.val + 4 → A l i ≠ 0)

/-- **A nine-diagonal rational matrix in every sector**, with both outer
diagonals nonvanishing for the operator of arXiv:2407.19181v2, Eq. (67). -/
theorem exists_casimirBand (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ)
    (h0 : a * b * c = 0) : ∃ A, IsCasimirBand s t a b c d e f A := by
  have hm (i : Fin (chainLength d e f + 1)) :=
    seventhCasimir_mem_sector (chainKet_mem_sector s t a b c d e f (Nat.le_of_lt_succ i.isLt))
  simp only [sector_eq_span_chain s t d e f h0] at hm
  have hr (i : Fin (chainLength d e f + 1)) : chainKet s t a b c d e f i ∈ ratPoly :=
    ket_mem_ratPoly _ _ _
  choose A hA using fun i ↦ exists_rat_coordinates (linearIndependent_chainKet s t a b c d e f)
    hr (seventhCasimir_mem_ratPoly (hr i)) (hm i)
  refine ⟨Matrix.of fun l i ↦ A i l, fun i ↦ ⟨hA i, fun l ↦ ?_⟩⟩
  obtain ⟨hl, hl'⟩ := casimir_column_left (hA i) l
  obtain ⟨hr, hr'⟩ := casimir_column_right (hA i) l
  norm_cast at hl hl' hr hr'
  exact ⟨fun hn ↦ mem_casimirWindow.mpr ⟨hl hn, hr hn⟩, Or.rec hr' hl'⟩

theorem IsCasimirBand.apply {s : Bool} {t a b c d e f : ℕ} {A}
    (hA : IsCasimirBand s t a b c d e f A) (i : Fin (chainLength d e f + 1)) :
    seventhCasimir (chainKet s t a b c d e f i) =
      ∑ l ∈ casimirWindow i, (A l i : ℂ) • chainKet s t a b c d e f l := by
  rw [(hA i).1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
  have he : A l i = 0 := Classical.byContradiction fun hn ↦ hl (((hA i).2 l).1 hn)
  simp [he]

end LGT.SU3Vertex

end
