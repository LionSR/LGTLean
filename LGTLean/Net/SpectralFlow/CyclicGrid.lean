/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.ShiftedCover
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Cutting a cycle into intervals of nearly equal length

Let `L` and `w > 0` be natural numbers with `k = ⌊L / (2 w)⌋ ≥ 2`. The cycle `ℤ_L` is cut into `k`
intervals with lengths between `2 w` and `3 w`, by cut points `0 = c_0 < c_1 < ⋯ < c_k = L`
(`Grid L w k`). Translate the intervals by `a` and remove `r` sites at each end. The remaining
pieces `inside r a i` have diameter less than `3 w - 2 r`, and different pieces have distance more
than `2 r`. No divisibility of `L` is assumed.

A ball of radius `t` may fail to be contained in a piece when its centre is near a translated cut.
Such centres form a union of windows: `window a b` is the set of the `x` whose representative in
`[0, L)` lies in some `[c_i + a, c_i + a + 2 b)`. If `r > 0` and `x` is not in `window a (r + t)`,
where `a + 2 (r + t) ≤ 2 w`, then the ball of radius `t` about `x` is contained in a piece of the
grid translated by `a + r + t`. Windows with disjoint ranges of offsets in `[0, 2 w)` are disjoint,
so that a point lies in the window of at most one of several suitably chosen translations.

## Main definitions

* `ManyBody.SpectralFlow.Regional.Grid`: the cut points.
* `ManyBody.SpectralFlow.Regional.Grid.balanced`: the grid with `⌊L / (2 w)⌋` intervals.
* `ManyBody.SpectralFlow.Regional.Grid.inside`: the translated and shortened intervals.
* `ManyBody.SpectralFlow.Regional.Grid.window`: the exceptional centres.

## Main results

* `ManyBody.SpectralFlow.Regional.Grid.diameter`, `ManyBody.SpectralFlow.Regional.Grid.separated`:
  the diameter and the distance of the pieces.
* `ManyBody.SpectralFlow.Regional.Grid.window_disjoint`: windows do not overlap.
* `ManyBody.SpectralFlow.Regional.Grid.covers`: balls whose centre is outside the window.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

/-- Cut points `0 = cut 0 < cut 1 < ⋯ < cut k = L` whose consecutive distances lie between `2 w` and
`3 w`. For convenience the sequence is continued beyond `k` with the same bounds. -/
structure Grid (L w k : ℕ) where
  /-- The sequence of the cut points. -/
  cut : ℕ → ℕ
  /-- The first cut point is zero. -/
  zero : cut 0 = 0
  /-- The cut point with index `k` is the length `L`. -/
  last : cut k = L
  /-- Consecutive cut points have distance at least `2 w`. -/
  lower : ∀ i, cut i + 2 * w ≤ cut (i + 1)
  /-- Consecutive cut points have distance at most `3 w`. -/
  upper : ∀ i, cut (i + 1) ≤ cut i + 3 * w

namespace Grid

variable {L w k r t a : ℕ}

/-- The grid with `⌊L / (2 w)⌋ ≥ 2` intervals of nearly equal length. -/
def balanced (hw : 0 < w) (hk : 2 ≤ L / (2 * w)) : Grid L w (L / (2 * w)) := by
  let n := L / (2 * w)
  have hn : 2 ≤ n := hk
  have hp : 0 < n := by omega
  have hlo : 2 * w ≤ L / n := (Nat.le_div_iff_mul_le hp).2
    ((Nat.mul_comm ..).trans_le (Nat.div_mul_le_self ..))
  have hhi : L / n < 3 * w := by
    rw [Nat.div_lt_iff_lt_mul hp]
    have h1 : L < 2 * w * (n + 1) := Nat.lt_mul_div_succ _ (by omega)
    nlinarith
  refine ⟨fun i ↦ i * (L / n) + min i (L % n), by simp, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · change n * (L / n) + min n (L % n) = L
    rw [min_eq_right (Nat.mod_lt _ hp).le, Nat.div_add_mod]
  · rw [Nat.succ_mul i]
    omega
  · rw [Nat.succ_mul i]
    omega

variable (G : Grid L w k)

theorem mono : Monotone G.cut := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  have := G.lower i
  omega

/-- For `i < j` the cut points satisfy `cut i + 2 w ≤ cut j`. -/
theorem gap {i j : ℕ} (hij : i < j) : G.cut i + 2 * w ≤ G.cut j :=
  (G.lower i).trans (G.mono hij)

theorem end_le (i : Fin k) : G.cut (i.val + 1) ≤ L :=
  (G.mono i.isLt).trans_eq G.last

/-- Every natural number below `L` lies in one of the intervals `[cut i, cut (i + 1))`, `i < k`. -/
theorem locate {x : ℕ} (hx : x < L) :
    ∃ i : Fin k, G.cut i.val ≤ x ∧ x < G.cut (i.val + 1) := by
  have h : ∃ j, x < G.cut j := ⟨k, G.last.symm ▸ hx⟩
  have h1 := Nat.find_spec h
  have h2 : Nat.find h ≤ k := Nat.find_min' h (by rw [G.last]; exact hx)
  have h3 : 0 < Nat.find h := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, G.zero] at h1
    omega
  refine ⟨⟨Nat.find h - 1, by omega⟩, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))
  · simpa only [Nat.sub_add_cancel h3] using h1

variable [NeZero L]

/-- The point `x` of the cycle lies in the interval `i` translated by `a`, at distance at least `r`
from its ends: the representative `v` of `x - a` in `[0, L)` satisfies `cut i + r ≤ v` and
`v + r < cut (i + 1)`. -/
def inside (r a : ℕ) (i : Fin k) (x : ZMod L) : Prop :=
  G.cut i.val + r ≤ (x - a).val ∧ (x - a).val + r < G.cut (i.val + 1)

private theorem dist_val (x y : ZMod L) :
    (x - y).valMinAbs.natAbs =
      min (x.val - y.val + (y.val - x.val)) (L - (x.val - y.val + (y.val - x.val))) := by
  rcases le_total y.val x.val with h | h
  · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h]
    omega
  · rw [← neg_sub, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h]
    omega

omit [NeZero L] in
private theorem shifted_dist (x y : ZMod L) (a : ℕ) :
    (x - y).valMinAbs.natAbs = ((x - a) - (y - a)).valMinAbs.natAbs := by
  rw [sub_sub_sub_cancel_right]

/-- Two points of the same shortened interval have a distance on the cycle less than `3 w - 2 r`. -/
theorem diameter {i : Fin k} {x y : ZMod L} (hx : G.inside r a i x) (hy : G.inside r a i y) :
    (x - y).valMinAbs.natAbs + 2 * r < 3 * w := by
  rw [shifted_dist x y a, dist_val]
  unfold inside at hx hy
  have := G.upper i.val
  omega

/-- Points of two different shortened intervals have a distance on the cycle larger than `2 r`. -/
theorem separated {i j : Fin k} {x y : ZMod L} (hij : i ≠ j)
    (hx : G.inside r a i x) (hy : G.inside r a j y) :
    2 * r < (x - y).valMinAbs.natAbs := by
  rw [shifted_dist x y a, dist_val]
  unfold inside at hx hy
  have := G.end_le i
  have := G.end_le j
  rcases lt_or_gt_of_ne hij with h | h
  · have := G.mono (show i.val + 1 ≤ j.val from h)
    omega
  · have := G.mono (show j.val + 1 ≤ i.val from h)
    omega

/-- If `x` lies in the interval `i` shortened by `r + t` sites at each end, then every `y` at
distance at most `t` from `x` lies in the same interval shortened by `r` sites. -/
theorem inside_of_dist {i : Fin k} {x y : ZMod L} (hx : G.inside (r + t) a i x)
    (hy : (x - y).valMinAbs.natAbs ≤ t) : G.inside r a i y := by
  rw [shifted_dist x y a, dist_val] at hy
  have := G.end_le i
  have := (y - a).val_lt
  unfold inside at hx ⊢
  omega

/-- The representative of `x` in `[0, L)` lies in `[cut i + a, cut i + a + 2 b)` for some
`i < k`. -/
def window (a b : ℕ) (x : ZMod L) : Prop :=
  ∃ i : Fin k, G.cut i.val + a ≤ x.val ∧ x.val < G.cut i.val + a + 2 * b

omit [NeZero L] in
/-- If `a + 2 b ≤ a'` and `a' + 2 b' ≤ 2 w`, no point lies in both `window a b` and
`window a' b'`. -/
theorem window_disjoint {a' b b' : ℕ} {x : ZMod L}
    (h : a + 2 * b ≤ a') (h' : a' + 2 * b' ≤ 2 * w)
    (hx : G.window a b x) (hx' : G.window a' b' x) : False := by
  obtain ⟨i, hi, hi'⟩ := hx
  obtain ⟨j, hj, hj'⟩ := hx'
  by_cases hij : i.val ≤ j.val
  · have := G.mono hij
    omega
  · have := G.gap (lt_of_not_ge hij)
    omega

private theorem val_add_back (x : ZMod L) {v : ℕ} (hv : v < L) :
    x.val = (x - v).val + v ∨ x.val + L = (x - v).val + v := by
  have he : x.val = ((x - v).val + v) % L := by
    have h := ZMod.val_add (x - (v : ZMod L)) (v : ZMod L)
    rwa [sub_add_cancel, ZMod.val_natCast_of_lt hv] at h
  have := (x - v).val_lt
  by_cases h : (x - v).val + v < L
  · exact Or.inl (he.trans (Nat.mod_eq_of_lt h))
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (by omega)] at he
    omega

/-- Let `b > 0` and `a + 2 b ≤ 2 w`. A point outside `window a b` lies in some interval of the grid
translated by `a + b`, at distance at least `b` from its ends. -/
theorem locate_of_not_window {b : ℕ} {x : ZMod L} (hb : 0 < b) (hw : a + 2 * b ≤ 2 * w)
    (hx : ¬G.window a b x) : ∃ i, G.inside b (a + b) i x := by
  obtain ⟨i, hi, hi'⟩ := G.locate (x - (↑(a + b) : ZMod L)).val_lt
  have hlo := G.lower i.val
  have hhi := G.end_le i
  have hv := val_add_back x (show a + b < L by omega)
  have hx' := x.val_lt
  refine ⟨i, ?_, ?_⟩
  · by_contra hn
    apply hx
    exact ⟨i, by omega, by omega⟩
  · by_contra hn
    apply hx
    by_cases hj : i.val + 1 < k
    · have h1 := G.lower (i.val + 1)
      have h2 := G.end_le ⟨i.val + 1, hj⟩
      change G.cut (i.val + 1 + 1) ≤ L at h2
      exact ⟨⟨i.val + 1, hj⟩, by dsimp only; omega, by dsimp only; omega⟩
    · have hj' : i.val + 1 = k := by omega
      have he : G.cut (i.val + 1) = L := by rw [hj', G.last]
      exact ⟨⟨0, by omega⟩, by simp only [G.zero]; omega, by simp only [G.zero]; omega⟩

/-- Let `r > 0` and `a + 2 (r + t) ≤ 2 w`, and let `x` be outside `window a (r + t)`. Then the ball
of radius `t` about `x` is contained in one of the intervals of the grid translated by `a + r + t`
and shortened by `r` sites at each end. -/
theorem covers {x : ZMod L} (hr : 0 < r) (hw : a + 2 * (r + t) ≤ 2 * w)
    (hx : ¬G.window a (r + t) x) :
    ∃ i, ∀ y : ZMod L, (x - y).valMinAbs.natAbs ≤ t → G.inside r (a + (r + t)) i y := by
  obtain ⟨i, hi⟩ := G.locate_of_not_window (by omega) hw hx
  exact ⟨i, fun y hy ↦ G.inside_of_dist hi hy⟩

end Grid

end ManyBody.SpectralFlow.Regional

end
