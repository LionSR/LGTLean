/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Forward substitution for lower triangular band matrices

Let `R` be a commutative ring and `B` an `m × m` lower triangular matrix over `R` with at most `b`
nonzero diagonals below the main one, whose diagonal entries are units with given inverses `d i`.
The equation `B X = Y`, with `w` right-hand sides, is solved row by row:

  `X i j = d i * (Y i j - ∑ l, B i l * X l j)`,

where `l` runs over the at most `b` rows preceding `i` (`previous b i`). Since the inverses of the
diagonal entries are data, no division takes place, and the recursion applies for instance over a
polynomial ring when the diagonal entries are nonzero constants.

The same solution gives a determinant formula for block matrices. If `B X = -A`, then
`det (B, A; D, C) = det B * det (D X + C)`, for any square block `B`, invertible or not.

## Main definitions

* `ManyBody.Band.forward`: the matrix `X` produced by the recursion.
* `ManyBody.Band.IsLowerBand`: lower triangular band matrices with prescribed inverse diagonal.

## Main results

* `ManyBody.Band.IsLowerBand.mul_forward`: `B * forward b B d Y = Y`.
* `ManyBody.Band.det_of_solve`: the block determinant formula.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {m n w b : ℕ}

/-- The rows `l < i` with `i ≤ l + b`: the at most `b` rows immediately before row `i`. -/
def previous (b : ℕ) (i : Fin m) : Finset (Fin m) :=
  univ.filter fun l ↦ l < i ∧ i.val ≤ l.val + b

theorem mem_previous {i l : Fin m} : l ∈ previous b i ↔ l < i ∧ i.val ≤ l.val + b := by
  simp [previous]

/-- At most `b` rows precede row `i` within distance `b`. -/
theorem card_previous_le (b : ℕ) (i : Fin m) : (previous b i).card ≤ b := by
  refine le_trans (card_le_card_of_injOn (fun l ↦ i.val - 1 - l.val)
    (t := range b) ?_ ?_) (card_range _).le
  · intro l hl
    rw [mem_coe, mem_previous] at hl
    rw [mem_coe, mem_range]
    dsimp only
    omega
  · intro l hl k hk he
    rw [mem_coe, mem_previous] at hl hk
    dsimp only at he
    omega

/-- The entry `(i, j)` of the solution of `B X = Y` by forward substitution, with `d` the inverse
diagonal of `B`: `X i j = d i * (Y i j - ∑ l, B i l * X l j)`, the sum being over the `b` rows
before `i`. -/
def forwardEntry (b : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (d : Fin m → R) (Y : Matrix (Fin m) (Fin w) R) (i : Fin m) (j : Fin w) : R :=
  d i * (Y i j - ∑ l ∈ (previous b i).attach, B i l.val * forwardEntry b B d Y l.val j)
termination_by i.val
decreasing_by exact (mem_previous.mp l.property).1

/-- The matrix computed by forward substitution from a band matrix `B` with lower bandwidth `b`,
the inverses `d` of its diagonal entries and the right-hand sides `Y`. -/
def forward (b : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (d : Fin m → R) (Y : Matrix (Fin m) (Fin w) R) : Matrix (Fin m) (Fin w) R :=
  Matrix.of (forwardEntry b B d Y)

/-- The recursion defining `forward`, as an identity between matrix entries. -/
theorem forward_step (b : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (d : Fin m → R) (Y : Matrix (Fin m) (Fin w) R) (i : Fin m) (j : Fin w) :
    forward b B d Y i j =
      d i * (Y i j - ∑ l ∈ previous b i, B i l * forward b B d Y l j) := by
  simp only [forward, Matrix.of_apply]
  rw [forwardEntry, Finset.sum_attach (previous b i) (fun l ↦ B i l * forwardEntry b B d Y l j)]

/-- `B` is lower triangular, vanishes more than `b` places below the diagonal, and has diagonal
entries invertible with inverses `d`. -/
structure IsLowerBand (b : ℕ) (B : Matrix (Fin m) (Fin m) R) (d : Fin m → R) : Prop where
  /-- Entries above the diagonal vanish. -/
  upper : ∀ i l, i < l → B i l = 0
  /-- Entries more than `b` places below the diagonal vanish. -/
  lower : ∀ i l : Fin m, l.val + b < i.val → B i l = 0
  /-- `d i` is the inverse of the diagonal entry `B i i`. -/
  pivot : ∀ i, B i i * d i = 1

namespace IsLowerBand

variable {B : Matrix (Fin m) (Fin m) R} {d : Fin m → R}
    (h : IsLowerBand b B d)

include h

/-- The determinant of a lower triangular band matrix is the product of its diagonal entries. -/
theorem det : B.det = ∏ i, B i i :=
  Matrix.det_of_isLowerTriangular B (fun i l hi ↦ h.upper i l hi)

/-- A row of `B * X` involves only the diagonal entry and the `b` preceding rows of `X`. -/
theorem mul_apply (X : Matrix (Fin m) (Fin w) R) (i : Fin m) (j : Fin w) :
    (B * X) i j = B i i * X i j + ∑ l ∈ previous b i, B i l * X l j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (mem_univ i)]
  congr 1
  refine (sum_subset ?_ ?_).symm
  · exact fun l hl ↦ mem_erase.mpr ⟨(mem_previous.mp hl).1.ne, mem_univ _⟩
  · intro l hl hn
    have hne := (mem_erase.mp hl).1
    rw [mem_previous] at hn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [h.lower i l (by omega), zero_mul]
    · rw [h.upper i l hgt, zero_mul]

/-- Forward substitution solves the matrix equation `B * X = Y`. -/
theorem mul_forward (Y : Matrix (Fin m) (Fin w) R) : B * forward b B d Y = Y := by
  ext i j
  rw [h.mul_apply, forward_step, ← mul_assoc, h.pivot, one_mul, sub_add_cancel]

end IsLowerBand

/-- If `B * X = -A`, the block matrix with rows `(B, A)` and `(D, C)` has determinant
`det B * det (D * X + C)`. No invertibility of `B` is needed. -/
theorem det_of_solve (B : Matrix (Fin m) (Fin m) R) (A X : Matrix (Fin m) (Fin w) R)
    (D : Matrix (Fin w) (Fin m) R) (C : Matrix (Fin w) (Fin w) R) (hs : B * X = -A) :
    (Matrix.fromBlocks B A D C).det = B.det * (D * X + C).det := by
  have hm := Matrix.det_mul (Matrix.fromBlocks B A D C) (Matrix.fromBlocks 1 X 0 1)
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul, mul_one,
    Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, hs, Matrix.mul_one,
    neg_add_cancel, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_one,
    Matrix.det_fromBlocks_zero₁₂] at hm
  exact hm.symm

end ManyBody.Band

end
