/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A division-free kernel for a rectangular four-term equation

For N equations on N+1 variables with rows of the form
`a z[i - 1] + b z[i] - c z[i + 1] - d z[i + 2]`, two passes suffice.
They carry three elements of the ground ring each. No pivot
hypothesis or division is needed, even over rings with zero
divisors. Strict positivity is a separate question.

Move this recurrence to QICLean once the interface for the
rectangular calculation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

/-- Coefficients on the four consecutive positions. -/
structure Row (R : Type*) where
  a : R
  b : R
  c : R
  d : R

/-- Three continuants carried across a cut. -/
structure Front (R : Type*) where
  p : R
  q : R
  r : R

variable {R : Type*} [CommRing R] (w : ℕ → Row R) (N : ℕ)

def Row.flip (u : Row R) : Row R := ⟨u.d, u.c, u.b, u.a⟩

def Row.step (u : Row R) (x : Front R) : Front R :=
  ⟨u.b * x.p + u.a * x.q, u.c * x.p - u.a * x.r, u.d * x.p⟩

def left : ℕ → Front R
  | 0 => ⟨1, 0, 0⟩
  | i + 1 => (w i).step (left i)

def reverse (i : ℕ) := (w (N - 1 - i)).flip

def right (i : ℕ) := left (reverse w N) (N - i)

theorem right_last : right w N N = ⟨1, 0, 0⟩ := by rw [right, Nat.sub_self, left]

theorem right_step {i : ℕ} (hi : i < N) :
    right w N i = (w i).flip.step (right w N (i + 1)) := by
  rw [right, right, show N - i = N - (i + 1) + 1 by omega, left, reverse,
    show N - 1 - (N - (i + 1)) = i by omega]

/-- Difference of two products at a cut. -/
def cut (x y : Front R) := x.p * y.p - x.r * y.r

/-- Coefficient at position `i`, including the two endpoints. -/
def coefficient (i : ℕ) := cut (left w i) (right w N i)

theorem before {i : ℕ} (hi : i < N) : coefficient w N i =
    (left w (i + 1)).q * (right w N (i + 1)).p + (left w (i + 1)).r * (right w N (i + 1)).q := by
  rw [coefficient, right_step w N hi, left]
  simp only [cut, Row.step, Row.flip]
  ring

theorem after {i : ℕ} (hi : i < N) : coefficient w N (i + 1) =
    (left w i).p * (right w N i).q + (left w i).q * (right w N i).r := by
  rw [coefficient, right_step w N hi, left]
  simp only [cut, Row.step, Row.flip]
  ring

private theorem transfer (u : Row R) (x y : Front R) :
    let l := u.step x
    let r := u.flip.step y
    u.a * (x.q * r.p + x.r * r.q) + u.b * cut x r =
      u.c * cut l y + u.d * (l.p * y.q + l.q * y.r) := by
  simp only [Row.step, Row.flip, cut]
  ring

/-- The local conservation identity. No nonsingularity assumption. -/
theorem equation (ha : (w 0).a = 0) (hd : (w (N - 1)).d = 0) {i : ℕ} (hi : i < N) :
    (w i).a * coefficient w N (i - 1) + (w i).b * coefficient w N i =
      (w i).c * coefficient w N (i + 1) + (w i).d * coefficient w N (i + 2) := by
  have h₀ : (w i).a * coefficient w N (i - 1) =
      (w i).a * ((left w i).q * (right w N i).p + (left w i).r * (right w N i).q) := by
    cases i with
    | zero => rw [ha, zero_mul, zero_mul]
    | succ i => rw [Nat.add_sub_cancel, before w N (by omega : i < N)]
  have h₁ : (w i).d * coefficient w N (i + 2) = (w i).d *
      ((left w (i + 1)).p * (right w N (i + 1)).q +
        (left w (i + 1)).q * (right w N (i + 1)).r) := by
    by_cases h : i + 1 < N
    · rw [after w N h]
    · have hz : (w i).d = 0 := by rwa [show i = N - 1 by omega]
      rw [hz, zero_mul, zero_mul]
  rw [h₀, h₁, coefficient, coefficient, right_step w N hi,
    show left w (i + 1) = (w i).step (left w i) from rfl]
  exact transfer _ _ _

/-- Entry with the out-of-range columns suppressed. -/
def entry (i j : ℕ) : R :=
  (if j + 1 = i then (w i).a else 0) + (if j = i then (w i).b else 0) -
    ((if j = i + 1 then (w i).c else 0) + (if j = i + 2 then (w i).d else 0))

private theorem one_slot (x : ℕ → R) (a : R) (k l : ℕ)
    (h : k < l ∨ N + l < k → a = 0) :
    ∑ j : Fin (N + 1), (if j.val + l = k then a else 0) * x j.val = a * x (k - l) := by
  by_cases he : k < l ∨ N + l < k
  · simp [h he]
  let i : Fin (N + 1) := ⟨k - l, by omega⟩
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [ite_eq_left (show i.val + l = k by dsimp [i]; omega)]
  · intro j _ hj
    rw [ite_eq_right (show j.val + l ≠ k by intro he; exact hj (Fin.ext (by dsimp [i]; omega))),
      zero_mul]

theorem kernel (ha : (w 0).a = 0) (hd : (w (N - 1)).d = 0) {i : ℕ} (hi : i < N) :
    ∑ j : Fin (N + 1), entry w i j.val * coefficient w N j.val = 0 := by
  let z := coefficient w N
  have h₀ := one_slot N z (w i).a i 1 (by intro h; rwa [show i = 0 by omega])
  have h₁ := one_slot N z (w i).b i 0 (by omega)
  have h₂ := one_slot N z (w i).c (i + 1) 0 (by omega)
  have h₃ := one_slot N z (w i).d (i + 2) 0 (by intro h; rwa [show i = N - 1 by omega])
  simp only [z, Nat.add_zero, Nat.sub_zero] at h₀ h₁ h₂ h₃
  simp only [entry, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, h₀, h₁, h₂, h₃,
    equation w N ha hd hi, sub_self]

end ManyBody.FourTerm

end
