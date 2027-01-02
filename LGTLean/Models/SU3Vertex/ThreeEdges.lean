/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LongBounds
import LGTLean.Models.SU3Vertex.MixedEntries

/-!
# Factoring a three-edge polynomial test into short comparisons

In a path through two successive blocks the two-edge coefficient
bound is used twice. A third application across the skipped edge
pays for the term arising from the change of normalization.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

theorem long_margin (s rev : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    (0 : ℝ) < 2 * (adjacent s (x + 1) (y + 1 + 1) t * adjacent s (x + 1 + 1 + 1) y t) -
      7 * center s (if rev then y + 1 + 1 + 1 else x) (if rev then x else y + 1 + 1 + 1) t := by
  have h := packedMargin_pos s rev true (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  cases rev <;> simpa only [longMargin, Bool.false_eq_true, ite_true, ite_false,
    ← counts_add_one, edgeValue_counts, siteValue_counts,
    show (2 + 2 + 2 + 1 : ℝ) = 7 by norm_num] using h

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
