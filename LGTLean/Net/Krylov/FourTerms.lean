/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A kernel vector of a rectangular four-term system

Over a commutative ring consider `N` linear equations for `N + 1` unknowns `z 0, …, z N`,

  `a i * z (i-1) + b i * z i = c i * z (i+1) + d i * z (i+2)`,  `0 ≤ i < N`,

where `a 0 = 0` and `d (N-1) = 0`, so that only existing unknowns occur. A solution is given by the
signed maximal minors. This file computes it in two passes, without division and without any
assumption of nonsingularity. The coefficients of row `i` are a `Row`, written `w i`.

The pass from the left carries three numbers `(p, q, r)`, a `Front`, starting from `(1, 0, 0)`:

  `p' = b p + a q`,  `q' = c p - a r`,  `r' = d p`.

Here `left w i` is the result after the rows `0, …, i - 1`, and `right w N i` is the result of the
same pass from the other end after the rows `i, …, N - 1`. The kernel vector is

  `coefficient w N i = p * p̃ - r * r̃`,

with `(p, q, r) = left w i` and `(p̃, q̃, r̃) = right w N i`. Whether it is nonzero or positive is
a separate question.

## Main definitions

* `ManyBody.FourTerm.left`, `ManyBody.FourTerm.right`: the two passes.
* `ManyBody.FourTerm.coefficient`: the kernel vector.

## Main results

* `ManyBody.FourTerm.equation`: the vector solves the equations.
* `ManyBody.FourTerm.kernel`: the same statement as a matrix product equal to zero.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

/-- The coefficients of an equation `a z (i-1) + b z i = c z (i+1) + d z (i+2)`. -/
structure Row (R : Type*) where
  /-- The coefficient of `z (i-1)`. -/
  a : R
  /-- The coefficient of `z i`. -/
  b : R
  /-- The coefficient of `z (i+1)`, on the right-hand side. -/
  c : R
  /-- The coefficient of `z (i+2)`, on the right-hand side. -/
  d : R

/-- The three numbers carried along a pass over the rows. -/
structure Front (R : Type*) where
  /-- The determinant of the rows passed so far, in the columns before the current position. -/
  p : R
  /-- The minor in which the last of these columns is replaced by the next one, up to sign. -/
  q : R
  /-- The minor in which the last of these columns is replaced by the one after the next, up to
  sign. -/
  r : R

variable {R : Type*} [CommRing R] (w : ℕ → Row R) (N : ℕ)

/-- The coefficients in the opposite order, as they occur when the positions are numbered from the
other end. -/
def Row.flip (u : Row R) : Row R := ⟨u.d, u.c, u.b, u.a⟩

/-- The effect of one row on the numbers `(p, q, r)`: `(b p + a q, c p - a r, d p)`. -/
def Row.step (u : Row R) (x : Front R) : Front R :=
  ⟨u.b * x.p + u.a * x.q, u.c * x.p - u.a * x.r, u.d * x.p⟩

/-- The result of the pass over the rows `0, …, i - 1`, starting from `(1, 0, 0)`. -/
def left : ℕ → Front R
  | 0 => ⟨1, 0, 0⟩
  | i + 1 => (w i).step (left i)

/-- The system read from the other end: row `i` is row `N - 1 - i` with its coefficients in
opposite order. -/
def reverse (i : ℕ) := (w (N - 1 - i)).flip

/-- The result of the pass from the other end over the rows `N - 1, …, i`. -/
def right (i : ℕ) := left (reverse w N) (N - i)

theorem right_last : right w N N = ⟨1, 0, 0⟩ := by rw [right, Nat.sub_self, left]

/-- The pass from the right, extended by row `i`. -/
theorem right_step {i : ℕ} (hi : i < N) :
    right w N i = (w i).flip.step (right w N (i + 1)) := by
  rw [right, right, show N - i = N - (i + 1) + 1 by omega, left, reverse,
    show N - 1 - (N - (i + 1)) = i by omega]

/-- The combination `p p' - r r'` of the results of the two passes at a common position. -/
def cut (x y : Front R) := x.p * y.p - x.r * y.r

/-- The `i`th coordinate of the kernel vector, for `0 ≤ i ≤ N`. -/
def coefficient (i : ℕ) := cut (left w i) (right w N i)

/-- The coordinate at `i`, expressed through the two passes at position `i + 1`. -/
theorem before {i : ℕ} (hi : i < N) : coefficient w N i =
    (left w (i + 1)).q * (right w N (i + 1)).p + (left w (i + 1)).r * (right w N (i + 1)).q := by
  rw [coefficient, right_step w N hi, left]
  simp only [cut, Row.step, Row.flip]
  ring

/-- The coordinate at `i + 1`, expressed through the two passes at position `i`. -/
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

/-- The vector `coefficient w N` satisfies the `N` four-term equations, if `a 0 = 0` and
`d (N-1) = 0`. Nothing else is assumed about the coefficients. -/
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

/-- The `(i, j)` entry of the matrix of the system, with the terms of the right-hand side moved to
the left. -/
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

/-- The `N × (N + 1)` matrix of the system annihilates the vector `coefficient w N`, if `a 0 = 0`
and `d (N-1) = 0`. -/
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
