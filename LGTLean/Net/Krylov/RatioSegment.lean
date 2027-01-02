/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioContinuants

/-!
# Restriction of a four-term system to an interval of rows

Let `D : RatioData n` be the coefficients `X, Y, p, q` of the four-term equations

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`

in the rows `0, …, n`, where `X 0 = Y (n+1) = 0`. For `l + m ≤ n`, the system `D.segment l m`
consists of the rows `l, …, l + m`, in which the term of row `l` with `z (l-1)` and the term of row
`l + m` with `z (l+m+2)` are omitted; it has `m + 2` unknowns. This is done by setting `X` and `Y`
to zero at the new ends.

The normalized coefficients `weights` are not changed except at the new ends. Hence, if row `i` lies
in the interval and is at distance at least `k` from every end that is not an end of the full system
(`Inside n l m k i`), the coefficients of the two systems agree around `i` at all distances less
than `k`.

## Main definitions

* `ManyBody.FourTerm.RatioData.segment`: the restricted system.
* `ManyBody.FourTerm.RatioData.Inside`: rows at distance at least `k` from the new ends.

## Main results

* `ManyBody.FourTerm.RatioData.agree`: agreement of the normalized coefficients.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

variable {n l m k i : ℕ} (D : RatioData n)

/-- The system consisting of the rows `l, …, l + m`, without the terms leading out of the
interval. -/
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

/-- Row `i` lies in `l, …, l + m`, at distance at least `k` from each end that is not an end of
`0, …, n`. -/
structure Inside (n l m k i : ℕ) : Prop where
  /-- The row is not before the interval. -/
  lo : l ≤ i
  /-- The row is not after the interval. -/
  hi : i ≤ l + m
  /-- The left end is that of the full system or has distance at least `k`. -/
  left : l = 0 ∨ l + k ≤ i
  /-- The right end is that of the full system or has distance at least `k`. -/
  right : l + m = n ∨ i + k ≤ l + m

/-- The normalized coefficients `a` of the segment are those of the full system, except at a new
left end. -/
theorem segment_left (hs : l + m ≤ n) (i : ℕ) (hi : l = 0 ∨ i ≠ 0) :
    (D.segment l m hs).weights.a i = D.weights.a (l + i) := by
  by_cases hz : i = 0
  · rw [hz, Interaction.left, hi.resolve_right (by simp [hz]), Nat.zero_add, Interaction.left]
  simp only [segment, weights, ite_eq_right hz, show l + i - 1 = l + (i - 1) by omega]

/-- The normalized coefficients `b` of the segment are those of the full system, except at a new
right end. -/
theorem segment_right (hs : l + m ≤ n) {i : ℕ} (hi : i ≤ m) (hr : l + m = n ∨ i ≠ m) :
    (D.segment l m hs).weights.b i = D.weights.b (l + i) := by
  rcases hi.eq_or_lt with rfl | ht
  · rw [Interaction.right, hr.resolve_right (by simp), Interaction.right]
  simp only [segment, weights, ite_eq_right (show i + 1 ≠ m + 1 by omega),
    min_eq_left (show i + 1 ≤ m from ht),
    min_eq_left (show l + i + 1 ≤ n by omega), ← Nat.add_assoc]

/-- If row `i` is at distance at least `k` from the new ends, the normalized coefficients of the
full system and of the segment agree around `i` at distances less than `k`. -/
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
