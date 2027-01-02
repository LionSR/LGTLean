/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Dirichlet

/-!
# The entries of the Dirichlet Laplacian in a three-dimensional box

The matrix `precision a l m n` is defined by `f·(precision a l m n) g = a · energy f g`, where
`energy f g` is the sum of products of differences of `f` and `g` over the nearest-neighbour bonds
of the box `Fin l × Fin m × Fin n`, both functions being zero outside. We compute its entries. In
one dimension they are `2` on the diagonal, `-1` between neighbours and `0` otherwise, and the
matrix of the box is `a` times the sum of the one-dimensional matrices over the three directions.
The diagonal entries are the same at the boundary as in the interior, so that the matrix of a box
is the principal submatrix of that of any larger box. For `a ≥ 0` the off-diagonal entries are
nonpositive, which is the ferromagnetic condition of the correlation inequalities for the
associated height field.

## Main results

* `ManyBody.IntegerGaussian.Box.precision_entry`: the entries.
* `ManyBody.IntegerGaussian.Box.precision_off_diag`: the sign of the off-diagonal entries.
-/

open Finset Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}

theorem pad_single (i : Fin n) (k : ℕ) :
    pad (Pi.single i (1 : ℝ)) k = if k = i.val + 1 then 1 else 0 := by
  cases k with
  | zero => simp [pad]
  | succ k =>
    by_cases h : k < n
    · simp [pad, h, Pi.single_apply, Fin.ext_iff]
    simp [pad, h, show k ≠ i.val by omega]

theorem line_single_left (i : Fin n) (g : Fin n → ℝ) :
    line (Pi.single i 1) g = 2 * g i - pad g (i.val + 2) - pad g i.val := by
  simp only [line, pad_single, Nat.add_right_cancel_iff, sub_mul, ite_mul, one_mul, zero_mul,
    sum_sub_distrib, sum_ite_eq', mem_range, Nat.lt_succ_of_lt i.isLt,
    Nat.succ_lt_succ i.isLt, ite_true, pad_val]
  ring

/-- The entry `(i, j)` of the one-dimensional Dirichlet Laplacian: `2` if `i = j`, `-1` if `i` and
`j` are neighbours, and `0` otherwise. -/
def entry (i j : Fin n) : ℝ :=
  (if i = j then 2 else 0) - (if i.val + 1 = j.val then 1 else 0) -
    (if j.val + 1 = i.val then 1 else 0)

/-- The bilinear form of the line, evaluated on two unit vectors, is the matrix entry `entry i j`.
-/
theorem line_single (i j : Fin n) :
    line (Pi.single i 1) (Pi.single j 1) = entry i j := by
  rw [line_single_left, Pi.single_apply, pad_single, pad_single, entry]
  simp only [show i.val + 2 = i.val + 1 + 1 by rfl, Nat.add_right_cancel_iff, mul_ite, mul_one,
    mul_zero, eq_comm (a := i.val) (b := j.val + 1)]

private theorem line_zero (g : Fin n → ℝ) : line (fun _ ↦ 0) g = 0 := by
  simpa using line_mul 0 g g

private theorem single_lines {S : Type} [DecidableEq S]
    (f : Fin l → Fin m → Fin n → S) (x : S → Fin l) (y : S → Fin m) (z : S → Fin n)
    (hf : ∀ a b c p, f a b c = p ↔ a = x p ∧ b = y p ∧ c = z p) (i j : S) :
    (∑ b, ∑ c, line (fun a ↦ (Pi.single i 1 : S → ℝ) (f a b c))
      (fun a ↦ (Pi.single j 1 : S → ℝ) (f a b c))) =
      if y i = y j ∧ z i = z j then entry (x i) (x j) else 0 := by
  simp only [Pi.single_apply, hf]
  rw [sum_eq_single (y i), sum_eq_single (z i)]
  · by_cases h : y i = y j ∧ z i = z j
    · simp only [h.1, h.2, and_self, and_true, ite_true]
      rw [← line_single]
      congr 1 <;> funext a <;> rw [Pi.single_apply]
    simp only [h, and_false, ite_false, line_comm _ (fun _ ↦ 0), line_zero]
  · intro c _ hc
    simp only [hc, and_false, ite_false, line_zero]
  · simp
  · intro b _ hb
    simp only [hb, false_and, and_false, ite_false, line_zero, sum_const_zero]
  simp

/-- The entry of `precision a l m n` at two sites is `a` times the sum over the three directions
of the one-dimensional entries, each present when the other two coordinates agree. -/
theorem precision_entry (a : ℝ) (i j : Sites l m n) :
    precision a l m n i j =
      a * ((if i.2.1 = j.2.1 ∧ i.2.2 = j.2.2 then entry i.1 j.1 else 0) +
        (if i.1 = j.1 ∧ i.2.2 = j.2.2 then entry i.2.1 j.2.1 else 0) +
        (if i.1 = j.1 ∧ i.2.1 = j.2.1 then entry i.2.2 j.2.2 else 0)) := by
  simp only [precision, Matrix.smul_apply, smul_eq_mul, LinearMap.BilinForm.toMatrix'_apply,
    form, LinearMap.mk₂_apply, energy]
  rw [single_lines (fun x y z ↦ (x, y, z)) Prod.fst (·.2.1) (·.2.2)
        (by intros; simp [Prod.ext_iff]) i j,
      single_lines (fun y x z ↦ (x, y, z)) (·.2.1) Prod.fst (·.2.2)
        (by intros; simp [Prod.ext_iff, and_left_comm]) i j,
      single_lines (fun z x y ↦ (x, y, z)) (·.2.2) Prod.fst (·.2.1)
        (by intros; simp [Prod.ext_iff, and_comm, and_assoc]) i j]

theorem entry_nonpos {i j : Fin n} (h : i ≠ j) : entry i j ≤ 0 := by
  rw [entry, ite_eq_right h]
  split_ifs <;> norm_num

/-- For `a ≥ 0` the off-diagonal entries of `precision a l m n` are nonpositive. -/
theorem precision_off_diag {a : ℝ} (ha : 0 ≤ a) (i j : Sites l m n) (h : i ≠ j) :
    precision a l m n i j ≤ 0 := by
  rw [precision_entry]
  refine mul_nonpos_of_nonneg_of_nonpos ha (add_nonpos (add_nonpos ?_ ?_) ?_)
  all_goals
    split
    · apply entry_nonpos
      intro h'
      apply h
      ext <;> grind
    exact le_rfl

end ManyBody.IntegerGaussian.Box
