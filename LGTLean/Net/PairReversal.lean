/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticPairModes

/-!
# Extra degeneracies from reversal of just one edge

Changing the direction of the second edge interchanges the two
coincidence counts. A plus or minus sign for distinct underlying
pairs forces one of the two parity blocks to be scalar.
This file belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*} [LinearOrder I] {A : Matrix (ArrowPair I) (ArrowPair I) ℂ}

namespace ArrowPair

theorem same_reverse (p q : ArrowPair I) : same p (reverse q) = opposite p q := by
  simp [same, opposite]

theorem opposite_reverse (p q : ArrowPair I) : opposite p (reverse q) = same p q := by
  simp [same, opposite]

theorem distinct_of_counts {p q : ArrowPair I} (h : same p q + opposite p q ≤ 1) : p.1 ≠ q.1 := by
  obtain ⟨p, s⟩ := p
  obtain ⟨q, t⟩ := q
  change p ≠ q
  rintro rfl
  cases s <;> cases t <;> simp [same, opposite, src, dst, p.property.ne, p.property.ne'] at h

theorem sample_reverse {e : ℝ} (ha : ∀ p q, A p q = (sample A (same p q) (opposite p q) : ℂ))
    (h : ∀ p q : ArrowPair I, p.1 ≠ q.1 → A p (reverse q) = (e : ℂ) * A p q)
    {a b : ℕ} (hab : a + b ≤ 1) : sample A b a = e * sample A a b := by
  classical
  by_cases hx : ∃ x : ArrowPair I × ArrowPair I, same x.1 x.2 = a ∧ opposite x.1 x.2 = b
  · obtain ⟨⟨p, q⟩, rfl, rfl⟩ := hx
    have he := h p q (distinct_of_counts hab)
    rw [ha, ha, same_reverse, opposite_reverse] at he
    exact_mod_cast he
  · have hy : ¬ ∃ x : ArrowPair I × ArrowPair I, same x.1 x.2 = b ∧ opposite x.1 x.2 = a := by
      rintro ⟨⟨p, q⟩, h1, h2⟩
      exact hx ⟨(p, reverse q), (same_reverse p q).trans h2, (opposite_reverse p q).trans h1⟩
    simp [sample, hx, hy]

end ArrowPair

end ManyBody

end
