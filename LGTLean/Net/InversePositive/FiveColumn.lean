/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.LocalSigns
import LGTLean.Net.InversePositive.FiveBand

/-!
# Absolute column sums of a five-diagonal matrix

A boundary entry is allowed to vanish. Only a bound on the column is
needed, so the same proof applies without any endpoint hypotheses.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ}

theorem sum_if_unique (f : Fin n → Prop) [DecidablePred f] (u : ℝ) (hu : 0 ≤ u)
    (hs : ∀ i k, f i → f k → i = k) :
    ∑ i, (if f i then u else 0) ≤ u := by
  by_cases h : ∃ i, f i
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i, ite_eq_left hi]
    · intro k _ hk
      exact ite_eq_right fun h' ↦ hk (hs k i h' hi)
    · simp
  · push Not at h
    simpa [h] using hu

theorem abs_column_le (j : Fin (n + 1)) {d b c a e : ℝ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : 0 ≤ a) (he : 0 ≤ e) :
    ∑ i : Fin (n + 1), |fiveBand d b c a e i.val j.val| ≤ d + (b + c) + (a + e) := by
  calc
    _ ≤ ∑ i : Fin (n + 1), ((if i.val = j.val then d else 0) +
        ((if i.val + 1 = j.val then b else 0) + (if i.val + 2 = j.val then c else 0)) +
        ((if j.val + 1 = i.val then a else 0) + (if j.val + 2 = i.val then e else 0))) := by
      refine sum_le_sum fun i _ ↦ ?_
      have aux {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
          |x - y - z| ≤ x + y + z := by rw [abs_le]; constructor <;> linarith
      exact aux (ite_nonneg hd le_rfl) (add_nonneg (ite_nonneg hb le_rfl) (ite_nonneg hc le_rfl))
        (add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg he le_rfl))
    _ ≤ _ := by
      simp only [sum_add_distrib]
      refine add_le_add (add_le_add ?_ (add_le_add ?_ ?_)) (add_le_add ?_ ?_)
      all_goals apply sum_if_unique _ _ (by assumption); intros; omega

end ManyBody.InversePositive

end
