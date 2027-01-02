/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.TableSize
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Band matrices whose outermost upper diagonal is constant

`ConstantBand w a M` says that the `n × n` matrix `M` over a commutative ring vanishes at distance
greater than `w` from the diagonal and has all entries on the outermost upper diagonal `j = i + w`
equal to `a`. This class is stable under ring homomorphisms, under `M ↦ z - M` (for `w > 0`, with
`-a`), and under products: bandwidths add and constants multiply.

If `a * a = 1`, the outer entries are units and the determinant recurrence for band matrices
applies without division. For `n = m + w`, with `w > 0`, and `w` even or `m = 0`,

  `det A = a ^ m * det (shoot h A a)`,

where `shoot` is the `w × w` matrix of residuals of the last `w` equations after solving the first
`m`. For `a = 1`, applied to `z - A`, this computes the characteristic polynomial over any
commutative ring, for instance over the integers.

A matrix of order `n < w` is covered by replacing `w` with `min n w` (`splitLength`,
`ConstantBand.clip`).

## Main results

* `ManyBody.Band.ConstantBand.mul`: products of matrices with constant outer diagonals.
* `ManyBody.Band.ConstantBand.det`: the determinant formula for `a * a = 1`.
* `ManyBody.Band.ConstantBand.eval`, `ManyBody.Band.ConstantBand.charpoly`: the characteristic
  polynomial.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.Band

variable {R S : Type*} [CommRing R] [CommRing S] {m n w b : ℕ}

/-- `M` vanishes at distance greater than `w` from the diagonal, and all its entries on the
outermost upper diagonal `j = i + w` are equal to `a`. -/
structure ConstantBand (w : ℕ) (a : R) (M : Matrix (Fin n) (Fin n) R) : Prop where
  /-- Entries more than `w` places to the right of the diagonal vanish. -/
  right : ∀ i j : Fin n, i.val + w < j.val → M i j = 0
  /-- Entries more than `w` places to the left of the diagonal vanish. -/
  left : ∀ i j : Fin n, j.val + w < i.val → M i j = 0
  /-- Entries on the outermost upper diagonal equal `a`. -/
  pivot : ∀ i j : Fin n, i.val + w = j.val → M i j = a

/-- The decomposition of `n` into `n - w` rows solved by the recurrence and `min n w` boundary
values. For `n ≤ w` all rows are boundary rows. -/
theorem splitLength (n w : ℕ) : n = (n - w) + min n w := by omega

/-- If the whole index set is moved, the order of the columns does not change. -/
theorem rotationSign_empty (h : n = 0 + w) : rotationSign h = 1 := by
  have hcol : columns h = rows h := by
    ext i
    cases i with
    | inl i => exact Fin.elim0 i
    | inr j => rw [columns_inr, rows_inr, Nat.zero_add]
  simp [rotationSign, hcol]

namespace ConstantBand

variable {a c : R} {A B : Matrix (Fin n) (Fin n) R} (hA : ConstantBand w a A)

include hA

/-- The bandwidth of an `n × n` matrix may be replaced by `min n w`. -/
theorem clip : ConstantBand (min n w) a A := by
  rcases le_total w n with hw | hw
  · rwa [min_eq_right hw]
  rw [min_eq_left hw]
  constructor <;> intro i j h <;> omega

/-- A ring homomorphism maps a constant outer diagonal `a` to the constant outer diagonal `f a`. -/
theorem map (f : R →+* S) : ConstantBand w (f a) (A.map f) where
  right i j h := by rw [Matrix.map_apply, hA.right i j h, map_zero]
  left i j h := by rw [Matrix.map_apply, hA.left i j h, map_zero]
  pivot i j h := by rw [Matrix.map_apply, hA.pivot i j h]

/-- The product of matrices with constant outer diagonals `a` at distance `w` and `c` at distance
`b` has constant outer diagonal `a * c` at distance `w + b`. -/
theorem mul (hB : ConstantBand b c B) : ConstantBand (w + b) (a * c) (A * B) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun l _ ↦ ?_
    by_cases h : i.val + w < l.val
    · rw [hA.right _ _ h, zero_mul]
    rw [hB.right l j (by omega), mul_zero]
  · intro i j hij
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun l _ ↦ ?_
    by_cases h : l.val + w < i.val
    · rw [hA.left _ _ h, zero_mul]
    rw [hB.left l j (by omega), mul_zero]
  · intro i j hij
    let l : Fin n := ⟨i.val + w, by omega⟩
    rw [Matrix.mul_apply, sum_eq_single_of_mem l (mem_univ _),
      hA.pivot i l rfl, hB.pivot l j (by dsimp [l]; omega)]
    intro k _ hk
    have : k.val ≠ i.val + w := fun h ↦ hk (Fin.ext h)
    by_cases h : i.val + w < k.val
    · rw [hA.right _ _ h, zero_mul]
    rw [hB.right k j (by omega), mul_zero]

/-- For `w > 0`, the matrix `z - A` has constant outer diagonal `-a`. -/
theorem shift (hw : 0 < w) (z : R) :
    ConstantBand w (-a) (Matrix.scalar (Fin n) z - A) := by
  have hn (i j : Fin n) (h : i ≠ j) :
      (Matrix.scalar (Fin n) z - A) i j = -A i j := by
    rw [Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply_ne _ h, zero_sub]
  constructor
  · intro i j h
    rw [hn i j (by omega), hA.right _ _ h, neg_zero]
  · intro i j h
    rw [hn i j (by omega), hA.left _ _ h, neg_zero]
  · intro i j h
    rw [hn i j (by omega), hA.pivot _ _ h]

/-- If `a * a = 1`, the outer entries are units with inverse `a`. -/
theorem band (ha : a * a = 1) : IsBand w A (fun _ _ ↦ a) where
  right := hA.right
  left := hA.left
  pivot i j h := by rw [hA.pivot i j h, ha]

/-- The determinant of a matrix with constant outer diagonal `a`, `a * a = 1`, for `w > 0` and
either `w` even or `m = 0`. -/
theorem det (h : n = m + w) (hw : 0 < w) (he : Even w ∨ m = 0) (ha : a * a = 1) :
    A.det = a ^ m * (shoot h A (fun _ _ ↦ a)).det := by
  have hsign : rotationSign h = 1 := by
    rcases he with he | rfl
    · exact rotationSign_even h hw he
    · exact rotationSign_empty h
  have hd := (hA.band ha).det_shoot h
  rw [hsign, Units.val_one, Int.cast_one, one_mul] at hd
  rw [hd]
  congr 1
  rw [← show ∏ _ : Fin m, a = a ^ m by simp]
  exact prod_congr rfl fun i _ ↦ hA.pivot _ _ (by rw [rows_inl, columns_inl, Nat.add_comm])

end ConstantBand

/-- For a matrix `A` with outer diagonal one, the `w × w` residual matrix of `z - A`. -/
def residual (h : n = m + w) (A : Matrix (Fin n) (Fin n) R) (z : R) :=
  shoot h (Matrix.scalar (Fin n) z - A) (fun _ _ ↦ -1)

/-- The value at `z` of the characteristic polynomial of a matrix with outer diagonal one is
`(-1) ^ m * det (residual h A z)`, for `w > 0` and either `w` even or `m = 0`. -/
theorem ConstantBand.eval {A : Matrix (Fin n) (Fin n) R} (hA : ConstantBand w 1 A)
    (h : n = m + w) (hw : 0 < w) (he : Even w ∨ m = 0) (z : R) :
    Polynomial.eval z A.charpoly = (-1) ^ m * (residual h A z).det := by
  rw [Matrix.eval_charpoly]
  exact (hA.shift hw z).det h hw he (by simp)

/-- The characteristic polynomial of a matrix with outer diagonal one, by the same recurrence over
`R[X]`. -/
theorem ConstantBand.charpoly {A : Matrix (Fin n) (Fin n) R} (hA : ConstantBand w 1 A)
    (h : n = m + w) (hw : 0 < w) (he : Even w ∨ m = 0) :
    A.charpoly = (-1) ^ m * (residual h (A.map Polynomial.C) Polynomial.X).det := by
  have hc := hA.map (Polynomial.C (R := R))
  rw [map_one] at hc
  exact (hc.shift hw _).det h hw he (by simp)

/-- The parity condition of `ConstantBand.det` holds for the splitting `n = (n - w) + min n w` when
`w` is even. -/
theorem clipped_even (n : ℕ) (he : Even w) : Even (min n w) ∨ n - w = 0 := by
  rcases le_total w n with h | h
  · exact Or.inl (by rwa [min_eq_right h])
  · exact Or.inr (Nat.sub_eq_zero_of_le h)

end ManyBody.Band

end
