/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioContinuants

/-!
# Exact solution on a contiguous segment

Discard all rows outside an interval. At each of the two
new ends discard the outer term crossing the cut. The normalized
weights are identical at all the remaining interior sites.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

variable {n l m k i : ℕ} (D : RatioData n)

/-- Take rows `l,...,l+m`, with m+2 unknowns. -/
def segment (l m : ℕ) (h : l + m ≤ n) : RatioData m where
  x i := if i = 0 then 0 else D.x (l + i)
  y i := if i = m + 1 then 0 else D.y (l + i)
  p i := D.p (l + i)
  q i := D.q (l + i)
  left := ite_eq_left rfl
  right := ite_eq_left rfl
  xp i hi := by rw [ite_eq_right (Nat.succ_ne_zero _), ← Nat.add_assoc]; exact D.xp _ (by omega)
  yp i hi := by rw [ite_eq_right (by omega : i ≠ m + 1)]; exact D.yp _ (by omega)
  pp _ _ := D.pp _ (by omega)
  qp _ _ := D.qp _ (by omega)
  smallX i hi := by
    rw [ite_eq_right (Nat.succ_ne_zero _), ← Nat.add_assoc]
    exact D.smallX _ (by omega)
  smallY i hi := by
    rw [ite_eq_right (by omega : i + 1 ≠ m + 1), ← Nat.add_assoc]
    exact D.smallY _ (by omega)

/-- Each new endpoint is at distance at least k, unless already
a true endpoint of the full system. -/
structure Inside (n l m k i : ℕ) : Prop where
  lo : l ≤ i
  hi : i ≤ l + m
  left : l = 0 ∨ l + k ≤ i
  right : l + m = n ∨ i + k ≤ l + m

theorem segment_left (hs : l + m ≤ n) (i : ℕ) (hi : l = 0 ∨ i ≠ 0) :
    (D.segment l m hs).weights.a i = D.weights.a (l + i) := by
  by_cases hz : i = 0
  · rw [hz, Interaction.left, hi.resolve_right (by simp [hz]), Nat.zero_add, Interaction.left]
  simp only [segment, weights, ite_eq_right hz, show l + i - 1 = l + (i - 1) by omega]

theorem segment_right (hs : l + m ≤ n) {i : ℕ} (hi : i ≤ m) (hr : l + m = n ∨ i ≠ m) :
    (D.segment l m hs).weights.b i = D.weights.b (l + i) := by
  rcases hi.eq_or_lt with rfl | ht
  · rw [Interaction.right, hr.resolve_right (by simp), Interaction.right]
  simp only [segment, weights, ite_eq_right (show i + 1 ≠ m + 1 by omega),
    min_eq_left (show i + 1 ≤ m from ht),
    min_eq_left (show l + i + 1 ≤ n by omega), ← Nat.add_assoc]

theorem agree (hs : l + m ≤ n) (hi : Inside n l m k i) :
    D.weights.Agree (D.segment l m hs).weights i (i - l) k := by
  rcases hi with ⟨_, _, _, _⟩
  intro u _ v hv huv h₁ h₂
  rw [D.segment_left hs v (by omega), D.segment_right hs hv (by omega),
    show u = l + v by omega]
  exact ⟨rfl, rfl⟩

end RatioData

end ManyBody.FourTerm

end
