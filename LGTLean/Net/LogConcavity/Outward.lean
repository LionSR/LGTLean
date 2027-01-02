/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Rounding
import LGTLean.Net.LogConcavity.Window

/-!
# Two outward passes from an inexact center

An upper bound on the output integers need only accommodate
the desired rounding error. It need not depend on any ratio of
the original sequence.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- Estimates for going right (false) and left (true) across edge i. -/
structure Rates where
  get : Bool → ℕ → ℝ

namespace Rates

/-- Limit of travel measured from j, in either direction. -/
def length (N j : ℕ) (b : Bool) := if b then j else N - j

/-- Site at distance k from j, on side b. -/
def site (j : ℕ) (b : Bool) (k : ℕ) := if b then j - k else j + k

/-- Multiplier crossing from distance k to k+1. -/
def next (R : Rates) (j : ℕ) (b : Bool) (k : ℕ) :=
  R.get b (if b then j - (k + 1) else j + k)

def initial (R : Rates) (N j : ℕ) (b : Bool) :=
  if 0 < length N j b then R.next j b 0 else 0

def divisor (R : Rates) (N j : ℕ) :=
  max 1 (max (R.initial N j false) (R.initial N j true))

/-- Output integers with ceiling S. Only required at the requested sites. -/
def digits (R : Rates) (N j S i : ℕ) :=
  let b := decide (i < j)
  ⌊carry (S / R.divisor N j) (R.next j b) (if b then j - i else i - j)⌋₊

variable {N j : ℕ} {c e : ℝ} {x : ℕ → ℝ} {R : Rates}

/-- Consistency with a positive target, falling after the first
step on each side. -/
structure Valid (R : Rates) (N j : ℕ) (e : ℝ) (x : ℕ → ℝ) : Prop where
  center : j ≤ N
  pos : ∀ i, i ≤ N → 0 < x i
  nn : 0 ≤ e
  forward : ∀ i, i < N → Lower e (x i) (x (i + 1)) (R.get false i)
  backward : ∀ i, i < N → Lower e (x (i + 1)) (x i) (R.get true i)
  right : ∀ i, j < i → i < N → x (i + 1) ≤ x i
  left : ∀ i, i + 1 < j → x i ≤ x (i + 1)

private theorem falling (h : Curvature N c x) {m i : ℕ} (hm : Mode N x m)
    (hl : m ≤ i) (hi : i < N) : x (i + 1) ≤ x i := by
  have hs := h.step (m := m) (k := i - m) (fun h ↦ hm.max _ h) (by omega)
  rw [Nat.add_sub_of_le hl] at hs
  exact hs.trans (mul_le_of_le_one_left (h.pos _ hi.le).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h.nonneg) (Nat.cast_nonneg _))))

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

theorem site_le (hk : k ≤ length N j b) : site j b k ≤ N := by
  have := h.center
  cases b <;> simp only [site, length, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem move (hk : k < length N j b) :
    Lower e (x (site j b k)) (x (site j b (k + 1))) (R.next j b k) := by
  have := h.center
  cases b
  · exact h.forward (j + k) (by simp [length] at hk; omega)
  · simp only [length, site, next, ↓reduceIte] at hk ⊢
    have hx := h.backward (j - (k + 1)) (by omega)
    rwa [show j - (k + 1) + 1 = j - k by omega] at hx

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
