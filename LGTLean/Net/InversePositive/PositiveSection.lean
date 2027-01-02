/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Transmission

/-!
# Positive solutions on a truncated interval at zero coupling

Strictly positive column sums let us test against the set of positive
coordinates. In particular, a solution with a fixed sign at one end
must have that sign at the other end.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}

/-- Boundary value and support restriction for one component. -/
structure Section (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin (n + 1))
    (σ a : ℝ) (x y : Fin (n + 1) → ℝ) : Prop where
  initial : x 0 = a
  after : ∀ j, k < j → x j = 0
  equation : ∀ i, i < k → (A *ᵥ x) i + σ * y i = 0

/-- A strictly positive column excess and the five-diagonal sign pattern. -/
structure ColumnZ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop extends FiveZ A where
  excess : ∀ j, 0 < ∑ i, A i j

variable {s : Finset (Fin (n + 1))}

theorem ColumnZ.partial (h : ColumnZ A) {j : Fin (n + 1)} (hj : j ∈ s) :
    0 < ∑ i ∈ s, A i j := by
  have hs : ∑ i ∈ sᶜ, A i j ≤ 0 := by
    apply sum_nonpos
    intro i hi
    exact h.off _ _ fun he ↦ mem_compl.mp hi (he.symm ▸ hj)
  have ht := h.excess j
  rw [← sum_add_sum_compl s] at ht
  linarith only [ht, hs]

private theorem sign_term (h : ColumnZ A)
    (hs : ∀ i, i ∈ s ↔ 0 < x i) (j : Fin (n + 1)) :
    0 ≤ (∑ i ∈ s, A i j) * x j := by
  by_cases hj : j ∈ s
  · exact (mul_pos (h.partial hj) ((hs _).mp hj)).le
  refine mul_nonneg_of_nonpos_of_nonpos (sum_nonpos ?_) (le_of_not_gt (mt (hs j).mpr hj))
  intro i hi
  exact h.off _ _ fun he ↦ hj (he ▸ hi)

theorem ColumnZ.positive_somewhere (h : ColumnZ A)
    (hx : ∃ j, 0 < x j) : ∃ i, 0 < x i ∧ 0 < (A *ᵥ x) i := by
  obtain ⟨j, hj⟩ := hx
  let s := univ.filter fun i ↦ 0 < x i
  have hs (i) : i ∈ s ↔ 0 < x i := by simp [s]
  have hp : 0 < ∑ i ∈ s, (A *ᵥ x) i := by
    simp only [mulVec, dotProduct]
    rw [sum_comm]
    simp_rw [← sum_mul]
    exact sum_pos' (fun i _ ↦ sign_term h hs i)
      ⟨j, mem_univ _, mul_pos (h.partial ((hs _).mpr hj)) hj⟩
  by_contra! hn
  exact hp.not_ge (sum_nonpos fun i hi ↦ hn i ((hs _).mp hi))

variable {a : ℝ}

theorem ColumnZ.last_pos (h : ColumnZ A) (hs : Section A k 0 a x y) (ha : 0 < a) : 0 < x k := by
  obtain ⟨i, hi, hp⟩ := h.positive_somewhere (x := x) ⟨0, hs.initial ▸ ha⟩
  rcases lt_trichotomy i k with hl | rfl | hr
  · exact False.elim (hp.ne' (by simpa using hs.equation i hl))
  · exact hi
  · exact False.elim (hi.ne' (hs.after _ hr))

theorem ColumnZ.nonneg (h : ColumnZ A) (hs : Section A k 0 a x y) (ha : 0 < a) : 0 ≤ x := by
  intro j
  change 0 ≤ x j
  by_contra! hj
  obtain ⟨i, hi, hp⟩ := h.positive_somewhere (x := -x) ⟨j, neg_pos.mpr hj⟩
  rw [Pi.neg_apply, neg_pos] at hi
  rw [mulVec_neg, Pi.neg_apply, neg_pos] at hp
  rcases lt_trichotomy i k with hl | rfl | hr
  · exact hp.ne (by simpa using hs.equation i hl)
  · exact hi.not_ge (h.last_pos hs ha).le
  · exact hi.ne (hs.after _ hr)

theorem ColumnZ.strict (h : ColumnZ A) (hs : Section A k 0 a x y) (ha : 0 < a)
    (i : Fin (n + 1)) (hi : i ≤ k) : 0 < x i := by
  induction i using Fin.induction with
  | zero => rw [hs.initial]; exact ha
  | succ i ih =>
    rcases hi.eq_or_lt with he | hely
    · rw [he]
      exact h.last_pos hs ha
    have hu := ih (Fin.castSucc_lt_succ.trans hely).le
    refine lt_of_le_of_ne (h.nonneg hs ha _) fun he ↦ ?_
    have hp : (A *ᵥ x) i.succ < 0 := sum_neg'
      (fun j _ ↦ h.connected.term_nonpos (h.nonneg hs ha) he.symm j)
      ⟨i.castSucc, mem_univ _, mul_neg_of_neg_of_pos (h.edge _ _ (Or.inr rfl)) hu⟩
    exact hp.ne (by simpa using hs.equation _ hely)

end ManyBody.InversePositive

end
