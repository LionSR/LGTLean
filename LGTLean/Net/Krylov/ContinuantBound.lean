/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.FourTerms
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Sizes of intermediate continuants

If every entry has absolute value at most M, a sweep of j rows
has all three entries at most (2M)^j in absolute value. At any
cut the exponents of the two sweeps add to the number of rows.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Entrywise bound at a row. -/
structure Row.Bound (u : Row R) (M : R) : Prop where
  a : |u.a| ≤ M
  b : |u.b| ≤ M
  c : |u.c| ≤ M
  d : |u.d| ≤ M

/-- Entrywise bound at a cut. -/
structure Front.Bound (v : Front R) (M : R) : Prop where
  p : |v.p| ≤ M
  q : |v.q| ≤ M
  r : |v.r| ≤ M

variable {u : Row R} {x y : Front R} {M A B : R}

omit [IsStrictOrderedRing R] in
theorem Row.Bound.flip (hu : u.Bound M) : u.flip.Bound M :=
  ⟨hu.d, hu.c, hu.b, hu.a⟩

private theorem product {a b : R} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem Row.Bound.step (hu : u.Bound M) (hx : x.Bound A) :
    (u.step x).Bound (A * (2 * M)) := by
  rw [show A * (2 * M) = M * A + M * A by ring]
  have hh := product hu.d hx.p
  exact ⟨(abs_add_le _ _).trans (add_le_add (product hu.b hx.p) (product hu.a hx.q)),
    (abs_sub _ _).trans (add_le_add (product hu.c hx.p) (product hu.a hx.r)),
    hh.trans (le_add_of_nonneg_left ((abs_nonneg _).trans hh))⟩

theorem Front.Bound.cut (hx : x.Bound A) (hy : y.Bound B) :
    |cut x y| ≤ 2 * (A * B) := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (product hx.p hy.p) (product hx.r hy.r))

variable {w : ℕ → Row R} {N i : ℕ} (h : ∀ j, j < N → (w j).Bound M)

include h

theorem bound_left (hi : i ≤ N) : (left w i).Bound ((2 * M) ^ i) := by
  induction i with
  | zero => constructor <;> simp [left]
  | succ i ih =>
    rw [left, pow_succ]
    exact (h i hi).step (ih (by omega))

theorem bound_right (i : ℕ) : (right w N i).Bound ((2 * M) ^ (N - i)) :=
  bound_left (w := reverse w N) (N := N)
    (fun j hj ↦ (h (N - 1 - j) (by omega)).flip) (Nat.sub_le N i)

theorem bound_coefficient (hi : i ≤ N) :
    |coefficient w N i| ≤ 2 * (2 * M) ^ N := by
  have hh := (bound_left h hi).cut (bound_right h i)
  rwa [← pow_add, Nat.add_sub_of_le hi] at hh

end ManyBody.FourTerm

end
