/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LongBounds
import LGTLean.Models.SU3Vertex.MixedEntries

/-!
# A polynomial inequality for three consecutive steps along a chain of kets

For triples `x, y` of natural numbers and `t ∈ ℕ` consider the functions `adjacent s x y t` and
`center s x y t`, `s ∈ {false, true}`, of `CasimirFactors.lean`. They are polynomials in `x, y, t`
that give the entries of the operators `T_s T_s†` on the chain of naive kets of a trivalent
`SU(3)` vertex: `T_s` is the determinant of the annihilation operators of the species `s`, a ket
is described by the numbers `x`, `y` of links of the two cyclic orientations and by `t` unpaired
determinants, `center` is the diagonal entry, and `adjacent`, times the product of the `x_i`, is
the entry to the next ket, all multiplied by a common denominator.

Put `a_j^s = adjacent s (x + j) (y + 3 - j) t` and `c_j^s = center s (x + j) (y + 3 - j) t`, and
write `s'` for the other species. The result is

  `c_0^{s'} (a_3^{s'} + a_1^s) < (a_2^s a_3^{s'} - c_1^s) a_1^{s'}`.

The same holds if `x` and `y` are exchanged in both factors `c` (`rev = true`), which is the case
of steps in the opposite direction. The inequality implies a statement on four consecutive sites
(`LongPath.lean`) from which the third positive eigenvalue of the seventh Casimir operator is
obtained.

It follows from four shorter ones, `7 c < 2 a a` in three cases and `2 a_1^s < 3 a_2^s`, whose
coefficients are checked by the Lean kernel (`LongBounds.lean`, `MixedBounds.lean`).

## Main results

* `LGT.SU3Vertex.LoopChart.three_edge` — the inequality.
* `LGT.SU3Vertex.LoopChart.long_margin`, `LGT.SU3Vertex.LoopChart.slope_margin` — two of the
  shorter ones.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- With `a_j = adjacent s (x + j) (y + 3 - j) t` one has `7 c < 2 a_1 a_3`, where `c` is
`center s x (y + 3) t`, or `center s (y + 3) x t` for `rev = true`. -/
theorem long_margin (s rev : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    (0 : ℝ) < 2 * (adjacent s (x + 1) (y + 1 + 1) t * adjacent s (x + 1 + 1 + 1) y t) -
      7 * center s (if rev then y + 1 + 1 + 1 else x) (if rev then x else y + 1 + 1 + 1) t := by
  have h := packedMargin_pos s rev true (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  cases rev <;> simpa only [longMargin, Bool.false_eq_true, ite_true, ite_false,
    ← counts_add_one, edgeValue_counts, siteValue_counts,
    show (2 + 2 + 2 + 1 : ℝ) = 7 by norm_num] using h

/-- With `a_j = adjacent s (x + j) (y + 3 - j) t` one has `2 a_1 < 3 a_2`. -/
theorem slope_margin (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    (0 : ℝ) < 3 * adjacent s (x + 1 + 1) (y + 1) t - 2 * adjacent s (x + 1) (y + 1 + 1) t := by
  have h := packedMargin_pos s false false (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  simpa only [slopeMargin, Bool.false_eq_true, ite_false, ← counts_add_one, edgeValue_counts,
    show (2 + 1 : ℝ) = 3 by norm_num] using h

private theorem three_edge_ineq {a b r s d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hs : 0 < s) (h₁ : 0 < 2 * (r * s) - 7 * d) (h₂ : 0 < 2 * (b * r) - 7 * e)
    (h₃ : 0 < 2 * (b * s) - 7 * e) (h₄ : 0 < 3 * r - 2 * a) :
    e * (s + a) < (r * s - d) * b := by
  rcases le_total e 0 with he | he
  · exact (mul_nonpos_of_nonpos_of_nonneg he (add_pos hs ha).le).trans_lt
      (mul_pos (by linarith only [h₁, mul_pos hr hs]) hb)
  linarith only [mul_pos h₁ hb, mul_pos h₂ hs, mul_pos h₃ hr, mul_nonneg h₄.le he]

/-- The inequality `c_0^{s'} (a_3^{s'} + a_1^s) < (a_2^s a_3^{s'} - c_1^s) a_1^{s'}`, where `s'`
is the other species, `a_j^s = adjacent s (x + j) (y + 3 - j) t` and
`c_j^s = center s (x + j) (y + 3 - j) t`. For `rev = true` the two triples are exchanged in the
factors `c`. -/
theorem three_edge (s rev : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    (center (!s) (if rev then y + 1 + 1 + 1 else x) (if rev then x else y + 1 + 1 + 1) t : ℝ) *
        (adjacent (!s) (x + 1 + 1 + 1) y t + adjacent s (x + 1) (y + 1 + 1) t) <
      (adjacent s (x + 1 + 1) (y + 1) t * adjacent (!s) (x + 1 + 1 + 1) y t -
        center s (if rev then y + 1 + 1 else x + 1) (if rev then x + 1 else y + 1 + 1) t) *
          adjacent (!s) (x + 1) (y + 1 + 1) t := by
  have h₁ := margin_pos s rev (counts_nonneg (x + 1)) (counts_nonneg y) (Nat.cast_nonneg t)
  have h₂ := margin_pos (!s) rev (counts_nonneg x) (counts_nonneg (y + 1)) (Nat.cast_nonneg t)
  rw [margin_eq] at h₁
  rw [margin_eq, Bool.not_not] at h₂
  exact three_edge_ineq (adjacent_pos _ _ _ _ (fun _ ↦ Nat.succ_pos _))
    (adjacent_pos _ _ _ _ (fun _ ↦ Nat.succ_pos _)) (adjacent_pos _ _ _ _ (fun _ ↦ Nat.succ_pos _))
    (adjacent_pos _ _ _ _ (fun _ ↦ Nat.succ_pos _)) h₁ h₂ (long_margin (!s) rev x y t)
    (slope_margin s x y t)

end LGT.SU3Vertex.LoopChart

end
