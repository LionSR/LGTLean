/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Rounding
import LGTLean.Net.LogConcavity.Window

/-!
# Lower bounds of ratios in two directions from a centre

To approximate a positive sequence `x 0, …, x N` by natural numbers one starts at an index `j`,
multiplies by approximate ratios of `x` and rounds down, once to the right and once to the left. The
approximate ratios are a family `R : Rates`: `R.get false i` stands for `x (i+1) / x i` and
`R.get true i` for `x i / x (i+1)`. Positions on one side are numbered by their distance from `j`;
the side is a `Bool`, with `true` for the left.

To keep all numbers at most `S`, the starting value is `S / M`, where `M` is the largest of `1` and
the two ratios of the first steps (`divisor`). The integer parts of the results are
`R.digits N j S i`.

The hypotheses for the error estimates are collected in `Valid R N j e x`: the numbers in `R` are
lower bounds of the ratios with relative error at most `2e`, and `x` decreases away from `j` on both
sides after the first step. The second condition holds if `x` is log-concave and `j` has distance at
most one from a maximum (`valid_of_near`).

## Main definitions

* `ManyBody.LogConcavity.Rates`, `ManyBody.LogConcavity.Rates.digits`,
  `ManyBody.LogConcavity.Rates.Valid`.

## Main results

* `ManyBody.LogConcavity.Rates.valid_of_near`.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- Approximate ratios of a sequence across each edge: `get false i` from `i` to `i + 1`, and
`get true i` from `i + 1` to `i`. -/
structure Rates where
  /-- The ratio across the edge from `i` to `i + 1`, to the right for `false` and to the left for
  `true`. -/
  get : Bool → ℕ → ℝ

namespace Rates

/-- The number of steps from `j` to the end of `0, …, N` on the left (`true`) or on the right
(`false`). -/
def length (N j : ℕ) (b : Bool) := if b then j else N - j

/-- The index at distance `k` from `j` on the side `b`. -/
def site (j : ℕ) (b : Bool) (k : ℕ) := if b then j - k else j + k

/-- The ratio for the step from distance `k` to distance `k + 1` of `j` on the side `b`. -/
def next (R : Rates) (j : ℕ) (b : Bool) (k : ℕ) :=
  R.get b (if b then j - (k + 1) else j + k)

/-- The ratio for the first step on the side `b`, or zero if there is no index on this side. -/
def initial (R : Rates) (N j : ℕ) (b : Bool) :=
  if 0 < length N j b then R.next j b 0 else 0

/-- The largest of `1` and the ratios of the first steps to the right and to the left. -/
def divisor (R : Rates) (N j : ℕ) :=
  max 1 (max (R.initial N j false) (R.initial N j true))

/-- The natural number computed at `i`: starting from `S / divisor` at `j`, multiply by the ratios
on the side of `i`, rounding down after each step, and take the integer part. -/
def digits (R : Rates) (N j S i : ℕ) :=
  let b := decide (i < j)
  ⌊carry (S / R.divisor N j) (R.next j b) (if b then j - i else i - j)⌋₊

variable {N j : ℕ} {c e : ℝ} {x : ℕ → ℝ} {R : Rates}

/-- The ratios `R` are lower bounds of those of the positive sequence `x`, with relative error at
most `2e`, and `x` decreases away from `j` on each side after the first step. -/
structure Valid (R : Rates) (N j : ℕ) (e : ℝ) (x : ℕ → ℝ) : Prop where
  /-- The centre lies in `0, …, N`. -/
  center : j ≤ N
  /-- The sequence is positive. -/
  pos : ∀ i, i ≤ N → 0 < x i
  /-- The number `e` is nonnegative. -/
  nn : 0 ≤ e
  /-- The ratios to the right are lower bounds with relative error at most `2e`. -/
  forward : ∀ i, i < N → Lower e (x i) (x (i + 1)) (R.get false i)
  /-- The ratios to the left are lower bounds with relative error at most `2e`. -/
  backward : ∀ i, i < N → Lower e (x (i + 1)) (x i) (R.get true i)
  /-- The sequence decreases to the right of `j + 1`. -/
  right : ∀ i, j < i → i < N → x (i + 1) ≤ x i
  /-- The sequence decreases to the left of `j - 1`. -/
  left : ∀ i, i + 1 < j → x i ≤ x (i + 1)

private theorem falling (h : Curvature N c x) {m i : ℕ} (hm : Mode N x m)
    (hl : m ≤ i) (hi : i < N) : x (i + 1) ≤ x i := by
  have hs := h.step (m := m) (k := i - m) (fun h ↦ hm.max _ h) (by omega)
  rw [Nat.add_sub_of_le hl] at hs
  exact hs.trans (mul_le_of_le_one_left (h.pos _ hi.le).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h.nonneg) (Nat.cast_nonneg _))))

/-- If `x` is log-concave with a mode `m` and `|j - m| ≤ 1`, and the numbers in `R` are lower
bounds of its ratios with relative error at most `2e`, then `Valid R N j e x` holds. -/
theorem valid_of_near {m : ℕ} (h : Curvature N c x) (hm : Mode N x m)
    (hj : j ≤ N) (hl : j ≤ m + 1) (hr : m ≤ j + 1) (he : 0 ≤ e)
    (hf : ∀ i, i < N → Lower e (x i) (x (i + 1)) (R.get false i))
    (hb : ∀ i, i < N → Lower e (x (i + 1)) (x i) (R.get true i)) :
    R.Valid N j e x := by
  refine ⟨hj, h.pos, he, hf, hb, fun i hi hi' ↦ falling h hm (by omega) hi', ?_⟩
  intro i hi
  have hh := falling h.reflect hm.reflect (i := N - (i + 1)) (by omega) (by omega)
  rwa [show N - (N - (i + 1) + 1) = i by omega, show N - (N - (i + 1)) = i + 1 by omega] at hh

theorem divisor_ge (R : Rates) (N j : ℕ) : 1 ≤ R.divisor N j := le_max_left _ _

theorem divisor_pos (R : Rates) (N j : ℕ) : 0 < R.divisor N j :=
  one_pos.trans_le (divisor_ge _ _ _)

/-- The ratio of the first step on each side is at most the divisor. -/
theorem next_le (R : Rates) (N j : ℕ) (b : Bool) (hb : 0 < length N j b) :
    R.next j b 0 ≤ R.divisor N j := by
  rw [← show R.initial N j b = R.next j b 0 from ite_eq_left hb]
  refine le_trans ?_ (le_max_right _ _)
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

namespace Valid

variable (h : R.Valid N j e x) {b : Bool} {k : ℕ}

include h

/-- Indices at distance at most `length N j b` lie in `0, …, N`. -/
theorem site_le (hk : k ≤ length N j b) : site j b k ≤ N := by
  have := h.center
  cases b <;> simp only [site, length, Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- The ratio of each step on either side is a lower bound of the corresponding ratio of `x`. -/
theorem move (hk : k < length N j b) :
    Lower e (x (site j b k)) (x (site j b (k + 1))) (R.next j b k) := by
  have := h.center
  cases b
  · exact h.forward (j + k) (by simp [length] at hk; omega)
  · simp only [length, site, next, ↓reduceIte] at hk ⊢
    have hx := h.backward (j - (k + 1)) (by omega)
    rwa [show j - (k + 1) + 1 = j - k by omega] at hx

/-- After the first step, `x` decreases along each side. -/
theorem falls (hp : 0 < k) (hk : k < length N j b) :
    x (site j b (k + 1)) ≤ x (site j b k) := by
  have := h.center
  cases b
  · exact h.right (j + k) (by omega) (by simp [length] at hk; omega)
  · simp only [length, site, ↓reduceIte] at hk ⊢
    have hx := h.left (j - (k + 1)) (by omega)
    rwa [show j - (k + 1) + 1 = j - k by omega] at hx

end Valid

end Rates

end ManyBody.LogConcavity

end
