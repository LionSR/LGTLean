/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.RelativeRatios
import Mathlib.Data.Nat.Log

/-!
# Finding the maximum of a log-concave sequence from approximate ratios

Let `x 0, …, x N` be positive with `exp (2c) x i x (i+2) ≤ x (i+1)²` (`Curvature N c x`) and
maximal at `m`. Suppose that for each edge `i < N` a sequence `Y i` is given whose ratio at `i`
agrees with that of `x` up to a factor in `[exp (-e), exp e]`, where `e < 2c`. The sign of
`Y i (i+1) - Y i i` can differ from that of `x (i+1) - x i` only at the edges next to `m`. Thus a
rising comparison shows `i ≤ m`, and a falling one shows `m ≤ i + 1`.

The bisection `locate` keeps an interval containing `m`, halves it with one comparison, and stops
when at most three indices are left. With `⌈log₂ N⌉` comparisons it returns an index `j` with
`|j - m| ≤ 1`.

## Main definitions

* `ManyBody.LogConcavity.locate`: the bisection for a given test `up : ℕ → Bool`.

## Main results

* `ManyBody.LogConcavity.locate_spec`: correctness for a test that may err next to `m`.
* `ManyBody.LogConcavity.locate_near`: the result for approximate ratios.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

variable {N i m : ℕ} {c e : ℝ} {x y : ℕ → ℝ}

/-- If the ratio of `y` at `i` agrees with that of `x` up to `exp (±e)`, `e < 2c`, and
`y i ≤ y (i+1)`, then every mode `m` of `x` satisfies `i ≤ m`. -/
theorem Edge.rising (h : Edge e x y i) (hc : Curvature N c x) (hm : Mode N x m)
    (hi : i < N) (he : e < 2 * c) (hu : y i ≤ y (i + 1)) : i ≤ m := by
  by_contra! hn
  have hd := hc.step (m := m) (k := i - m) (fun h ↦ hm.max _ h) (by omega)
  rw [Nat.add_sub_of_le hn.le] at hd
  have h₁ : (1 : ℝ) ≤ (i - m : ℕ) := by exact_mod_cast (show 1 ≤ i - m by omega)
  have ht : Real.exp e * Real.exp (-2 * c * ↑(i - m)) < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    linarith only [he, mul_le_mul_of_nonneg_left h₁ hc.nonneg]
  have hh : Real.exp e * x (i + 1) < x i := by
    calc
      _ ≤ Real.exp e * (Real.exp (-2 * c * ↑(i - m)) * x i) :=
        mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
      _ < _ := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left (hc.pos _ hi.le) ht
  have h' := h.upper
  rw [← mul_assoc] at h'
  exact (mul_lt_mul_of_pos_right hh h.left).not_ge
    (by rw [mul_comm (x i)]; exact (mul_le_mul_of_nonneg_right hu (hc.pos _ hi.le).le).trans h')

/-- If the ratio of `y` at `i` agrees with that of `x` up to `exp (±e)`, `e < 2c`, and
`y (i+1) ≤ y i`, then every mode `m` of `x` satisfies `m ≤ i + 1`. -/
theorem Edge.falling (h : Edge e x y i) (hc : Curvature N c x) (hm : Mode N x m)
    (hi : i < N) (he : e < 2 * c) (hu : y (i + 1) ≤ y i) : m ≤ i + 1 := by
  let j := N - (i + 1)
  have ha : N - j = i + 1 := by unfold j; omega
  have hb : N - (j + 1) = i := by unfold j; omega
  have hh : Edge e (fun k ↦ x (N - k)) (fun k ↦ y (N - k)) j := by
    constructor <;> simp only [ha, hb]
    · exact h.right
    · exact h.left
    · rw [mul_comm (y i), mul_comm (x i)]
      exact h.lower
    · rw [mul_comm (x i), mul_comm (y i)]
      exact h.upper
  have hm' := hm.le
  have hj := hh.rising hc.reflect hm.reflect (by omega) he (by rwa [hb, ha])
  omega

/-- Bisection of the interval from `a` to `b` with at most `k` tests. If the test at the middle
edge `i` is true the search continues from `i` to `b`, otherwise from `a` to `i + 1`. It stops when
`b ≤ a + 2` and returns the midpoint. -/
def locate (up : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => (a + b) / 2
  | k + 1, a, b =>
    if b ≤ a + 2 then (a + b) / 2
    else
      let i := (a + b - 1) / 2
      if up i then locate up k i b else locate up k a (i + 1)

/-- Suppose a true test at `i` implies `i ≤ m` and a false one `m ≤ i + 1`. If `a ≤ m ≤ b ≤ N` and
`b ≤ a + 2^k + 1`, the bisection with `k` tests returns an index in `[a, b]` within distance one of
`m`. -/
theorem locate_spec (up : ℕ → Bool)
    (ht : ∀ i, i < N → if up i then i ≤ m else m ≤ i + 1)
    {a b k : ℕ} (ha : a ≤ m) (hb : m ≤ b) (hn : b ≤ N) (hk : b ≤ a + 2 ^ k + 1) :
    a ≤ locate up k a b ∧ locate up k a b ≤ b ∧
      locate up k a b ≤ m + 1 ∧ m ≤ locate up k a b + 1 := by
  induction k generalizing a b with
  | zero => simp only [pow_zero] at hk; simp only [locate]; omega
  | succ k ih =>
    simp only [locate]
    split
    · omega
    let i := (a + b - 1) / 2
    have hi : a < i ∧ i + 1 < b := by dsimp [i]; omega
    have hh := ht i (by omega)
    rw [pow_succ] at hk
    split
    next he =>
      rw [ite_eq_left he] at hh
      have := ih hh hb hn (by dsimp [i]; omega)
      dsimp only [i] at *
      omega
    next he =>
      rw [ite_eq_right he] at hh
      have := ih ha hh (by omega) (by dsimp [i]; omega)
      dsimp only [i] at *
      omega

/-- For a sequence `x` with curvature `c` and approximations `Y i` of its ratios with error
`e < 2c`, the bisection with `⌈log₂ N⌉` comparisons returns an index within distance one of every
mode of `x`. -/
theorem locate_near (hc : Curvature N c x) (hm : Mode N x m) (he : e < 2 * c)
    (Y : ℕ → ℕ → ℝ) (h : ∀ i, i < N → Edge e x (Y i) i) :
    let j := locate (fun i ↦ decide (Y i i ≤ Y i (i + 1))) (Nat.clog 2 N) 0 N
    j ≤ N ∧ j ≤ m + 1 ∧ m ≤ j + 1 := by
  refine (locate_spec (m := m) (fun i ↦ decide (Y i i ≤ Y i (i + 1))) ?_
    (Nat.zero_le _) hm.le le_rfl (k := Nat.clog 2 N) ?_).2
  · intro i hi
    simp only [decide_eq_true_eq]
    split
    next hu => exact (h i hi).rising hc hm hi he hu
    next hu => exact (h i hi).falling hc hm hi he (le_of_not_ge hu)
  · have := Nat.le_pow_clog (by decide : 1 < 2) N
    omega

end ManyBody.LogConcavity

end
