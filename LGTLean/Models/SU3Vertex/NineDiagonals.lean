/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirBand
import LGTLean.Models.SU3Vertex.CasimirRational

/-!
# The rational matrix of the seventh Casimir operator in the naive kets

## Setting

The seventh Casimir operator of arXiv:2407.19181v2, Eq. (67), is `C_T = (T_A T_B)† T_A T_B`
(`seventhCasimir`). The chain of naive kets `k_i` (`chainKet`), `0 ≤ i ≤ N = min(d, e, f)`, of a
sector of the trivalent `SU(3)` vertex has `a + i, b + i, c + i` quanta on the links `01, 12, 20`,
`d - i, e - i, f - i` on `10, 21, 02`, and `t` factors `T_A†` or `T_B†`.

## Main definitions

* `LGT.SU3Vertex.IsCasimirBand`: the rational matrix `A` represents `C_T` in the kets, that is
  `C_T k_i = Σ_l A_{li} k_l`, and `A_{li} = 0` for `|l - i| > 4`, `A_{li} ≠ 0` for `|l - i| = 4`.

## Main results

* `LGT.SU3Vertex.exists_casimirBand`: if `a b c = 0`, such a matrix exists. Every nonzero sector
  has a chain with `a b c = 0` (`exists_chain`).

The entries are rational because the kets and their images under `C_T` are polynomials with
rational coefficients, whose inner products are rational. The diagonals at distance four are
treated in `CasimirBand.lean`. The matrix is not symmetric, as the kets are not orthogonal.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The indices `l` with `|l - i| ≤ 4`. -/
def casimirWindow {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun l ↦ i.val ≤ l.val + 4 ∧ l.val ≤ i.val + 4

/-- `l` belongs to `casimirWindow i` if and only if `i ≤ l + 4` and `l ≤ i + 4`. -/
theorem mem_casimirWindow {n : ℕ} {i l : Fin n} :
    l ∈ casimirWindow i ↔ i.val ≤ l.val + 4 ∧ l.val ≤ i.val + 4 := by
  simp [casimirWindow]

/-- At most nine indices `l` satisfy `|l - i| ≤ 4`. -/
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

/-- The rational matrix `A` is the matrix of `C_T` in the naive kets of the chain, its entries
vanish at distance more than four from the diagonal, and they do not vanish at distance four. -/
def IsCasimirBand (s : Bool) (t a b c d e f : ℕ)
    (A : Matrix (Fin (chainLength d e f + 1)) (Fin (chainLength d e f + 1)) ℚ) : Prop :=
  ∀ i : Fin (chainLength d e f + 1), seventhCasimir (chainKet s t a b c d e f i) =
      ∑ l, (A l i : ℂ) • chainKet s t a b c d e f l ∧
    ∀ l, (A l i ≠ 0 → l ∈ casimirWindow i) ∧
      (l.val = i.val + 4 ∨ i.val = l.val + 4 → A l i ≠ 0)

/-- **A rational matrix with nine diagonals.** If `a b c = 0`, the operator of arXiv:2407.19181v2,
Eq. (67), has in the naive kets of the chain a rational matrix whose entries vanish at distance
more than four from the diagonal and do not vanish at distance four. -/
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

/-- `C_T k_i = Σ_l A_{li} k_l`, summed over the at most nine indices with `|l - i| ≤ 4`. -/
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
