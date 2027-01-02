/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingBands
import LGTLean.Models.SU3Vertex.FullColumns
import LGTLean.Net.InversePositive.Endpoint

/-!
# Windows of an oriented loop chain

Choose the end at which the sum of the three residual counts
is smaller. The first step after this choice uses the original
unrestricted labels. An interior window always has one of the
three chamber representations.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open Shooting

/-- The origin of the chain is at the end with fewer residual loops. -/
structure Arranged : Prop where
  first : InOrder (counts Q.x)
  second : InOrder (counts Q.y)
  towards : ∑ i, Q.x i ≤ ∑ i, Q.y i

private theorem first_zero (x : Fin 3 → ℕ) (hx : ∃ i, x i = 0)
    (ho : InOrder (counts x)) : x 0 = 0 := by
  obtain ⟨i, hi⟩ := hx
  have h₀ : x 0 ≤ x 1 := by exact_mod_cast (show (x 0 : ℝ) ≤ x 1 from ho.1)
  have h₁ : x 1 ≤ x 2 := by exact_mod_cast (show (x 1 : ℝ) ≤ x 2 from ho.2)
  have hl : x 0 ≤ x i := by
    fin_cases i
    · exact le_rfl
    · exact h₀
    · exact h₀.trans h₁
  exact Nat.eq_zero_of_le_zero (hl.trans_eq hi)

private theorem order_add (x : Fin 3 → ℕ) (ho : InOrder (counts x)) (m : ℕ) :
    InOrder (counts (rise x m)) := by
  simpa [InOrder, counts, rise] using ho

theorem ordered_left (hq : Q.Arranged) (i : Fin (n + 1)) :
    InOrder (Q.leftCounts n i) := order_add _ hq.first _

theorem ordered_right (hq : Q.Arranged) (i : Fin (n + 1)) :
    InOrder (Q.rightCounts n i) := order_add _ hq.second _

theorem rate_margin (hq : Q.Arranged) (i : Fin (n + 1)) :
    7 * Q.stepScale n t < 4 * Q.rateAt s n t i := by
  rw [Q.scale_at n t i, rateAt]
  linarith only [edge_margin s (x := Q.leftCounts n i) (y := Q.rightCounts n i)
    (counts_nonneg _) (counts_nonneg _)
    (Nat.cast_nonneg t) (Q.ordered_left n hq i) (Q.ordered_right n hq i)]

/-- One chamber represents the column bounds at every site. -/
structure Represents (c : Chamber) (z : Fin 7 → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ z k
  excess : z 6 = (t : ℝ)
  asc : ∀ i : Fin (n + 1), wholeLeft c z i.val = Q.leftCounts n i
  desc : ∀ i : Fin (n + 1), wholeRight c z ((n - i.val : ℕ) : ℝ) = Q.rightCounts n i

theorem represent (hq : Q.Arranged) (i j : ℕ) :
    ∃ c : Chamber, ∃ z : Fin 7 → ℝ, Q.Represents n t c z ∧ z 4 = (i : ℝ) ∧ z 5 = (j : ℝ) := by
  have hx := first_zero Q.x Q.hx hq.first
  have hy := first_zero Q.y Q.hy hq.second
  have h₁ : (Q.x 1 : ℝ) ≤ Q.x 2 := hq.first.2
  have h₂ : (Q.y 1 : ℝ) ≤ Q.y 2 := hq.second.2
  have h₃ : (Q.x 1 : ℝ) + Q.x 2 ≤ Q.y 1 + Q.y 2 := by
    have h₄ := hq.towards
    simp only [Fin.sum_univ_three, hx, hy, zero_add] at h₄
    exact_mod_cast h₄
  obtain ⟨c, z, hz, ha, hb, hc, hd, hu, hv, hw⟩ := chamber (Nat.cast_nonneg (Q.x 1))
    (sub_nonneg.mpr h₁) (Nat.cast_nonneg (Q.y 1)) (sub_nonneg.mpr h₂)
    (by linarith only [h₃]) (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_nonneg t)
  refine ⟨c, z, ⟨hz, hw, ?_, ?_⟩, hu, hv⟩
  · intro u
    funext k
    fin_cases k <;> simp [wholeLeft, ha, hb, leftCounts, counts, rise, hx] <;> ring
  · intro u
    funext k
    fin_cases k <;> simp [wholeRight, hc, hd, rightCounts, counts, rise, hy] <;> ring

variable {Q n t} {c : Chamber} {z : Fin 7 → ℝ}

theorem Represents.columns (h : Q.Represents n t c z) (pf : PerronFor (Fin (n + 1)))
    (i : Fin (n + 1)) :
    ∑ j, |Q.mat s n t j i| ≤ wholeValue c s z n := by
  have hh := whole_column c s h.nonneg (Nat.cast_nonneg i.val) (Nat.cast_nonneg (n - i.val))
  rw [wholeMass, h.asc, h.desc i, h.excess, ← Nat.cast_add, Nat.add_sub_of_le (by omega)] at hh
  exact (Q.abs_col s n t pf i).trans hh

theorem Represents.limit (h : Q.Represents n t c z) (pf : PerronFor (Fin (n + 1)))
    {r : ℝ} (hl : ColumnLimit (Q.mat false n t) (Q.mat true n t) r) :
    r ≤ wholeValue c false z n * wholeValue c true z n :=
  hl _ _ (h.columns false pf) (h.columns true pf)

variable (Q n t)

theorem chamber_at (hq : Q.Arranged) (i : Fin (n + 1)) (hi : 1 ≤ i.val) (hj : i.val + 2 ≤ n) :
    ∃ c : Chamber, ∃ z : Fin 7 → ℝ, Q.Represents n t c z ∧
      left c z = Q.leftCounts n i ∧ right c z = Q.rightCounts n i ∧
      z 4 + 1 = (i.val : ℝ) ∧ z 5 + 2 = ((n - i.val : ℕ) : ℝ) := by
  obtain ⟨c, z, h, hu, hv⟩ := Q.represent n t hq (i.val - 1) (n - i.val - 2)
  rw [Nat.cast_sub hi, Nat.cast_one] at hu
  rw [Nat.cast_sub (show 2 ≤ n - i.val by omega), Nat.cast_ofNat] at hv
  have hl : z 4 + 1 = (i.val : ℝ) := by rw [hu, sub_add_cancel]
  have hr : z 5 + 2 = ((n - i.val : ℕ) : ℝ) := by rw [hv, sub_add_cancel]
  refine ⟨c, z, h, ?_, ?_, hl, hr⟩
  · change wholeLeft c z (z 4 + 1) = _
    rw [hl, h.asc]
  · change wholeRight c z (z 5 + 2) = _
    rw [hr, h.desc i]

end LGT.SU3Vertex.LoopChart.LoopChain

end
