/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Forward

/-!
# A fixed-order determinant from a band matrix

For an order `n = m + w` matrix with bandwidth `w`, move the first `w` columns
to the right. The first `m` equations become a triangular band of width `2w`.
One forward table with `w` right-hand sides leaves a determinant of order `w`.

The argument works over any commutative ring with unit outer pivots. It belongs
in QICLean together with the forward substitution routine after the interface
for the seventh Casimir has settled.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {m n w b : ℕ}

/-- A band with explicitly invertible outer upper entries. -/
structure IsBand (w : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (d : Fin n → Fin n → R) : Prop where
  right : ∀ i j : Fin n, i.val + w < j.val → M i j = 0
  left : ∀ i j : Fin n, j.val + w < i.val → M i j = 0
  pivot : ∀ i j : Fin n, i.val + w = j.val → M i j * d i j = 1

def rows (h : n = m + w) : (Fin m ⊕ Fin w) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h.symm)

def columns (h : n = m + w) : (Fin m ⊕ Fin w) ≃ Fin n :=
  (Equiv.sumComm (Fin m) (Fin w)).trans
    (finSumFinEquiv.trans (finCongr ((Nat.add_comm w m).trans h.symm)))

theorem rows_inl (h : n = m + w) (i : Fin m) : (rows h (.inl i)).val = i.val := rfl

theorem columns_inl (h : n = m + w) (i : Fin m) :
    (columns h (.inl i)).val = w + i.val := rfl

def rotated (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) :=
  M.submatrix (rows h) (columns h)

/-- Sign from moving the first `w` columns to the end. -/
def rotationSign (h : n = m + w) : ℤˣ := Equiv.Perm.sign ((columns h).trans (rows h).symm)

theorem det_rotated (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) :
    (rotated h M).det = ((rotationSign h : ℤ) : R) * M.det := by
  let σ := (columns h).trans (rows h).symm
  have he : ((M.submatrix (rows h) (rows h)).submatrix id σ) = rotated h M := by
    ext i j
    simp [rotated, σ]
  rw [← he, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rfl

def inversePivots (h : n = m + w) (d : Fin n → Fin n → R) (i : Fin m) : R :=
  d (rows h (.inl i)) (columns h (.inl i))

/-- The forward table has exactly `m * w` entries. -/
def table (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Fin n → R) :=
  forward (2 * w) (rotated h M).toBlocks₁₁ (inversePivots h d) (-(rotated h M).toBlocks₁₂)

/-- Residual of the last `w` equations. -/
def shoot (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Fin n → R) :
    Matrix (Fin w) (Fin w) R :=
  (rotated h M).toBlocks₂₁ * table h M d + (rotated h M).toBlocks₂₂

theorem IsBand.lowerBand {M : Matrix (Fin n) (Fin n) R} {d : Fin n → Fin n → R}
    (hM : IsBand w M d) (h : n = m + w) :
    IsLowerBand (2 * w) (rotated h M).toBlocks₁₁ (inversePivots h d) := by
  constructor
  · intro i j hj
    apply hM.right (rows h (.inl i)) (columns h (.inl j))
    rw [rows_inl, columns_inl]
    omega
  · intro i j hj
    apply hM.left (rows h (.inl i)) (columns h (.inl j))
    rw [rows_inl, columns_inl]
    omega
  · intro i
    apply hM.pivot (rows h (.inl i)) (columns h (.inl i))
    rw [rows_inl, columns_inl, Nat.add_comm]

/-- **Linear-length determinant recurrence at fixed bandwidth.**
After a single pass with `w` columns the determinant has order `w`. Each
table entry depends on at most `2w` earlier entries of the same column. -/
theorem IsBand.det_shoot {M : Matrix (Fin n) (Fin n) R} {d : Fin n → Fin n → R}
    (hM : IsBand w M d) (h : n = m + w) :
    ((rotationSign h : ℤ) : R) * M.det =
      (∏ i : Fin m, M (rows h (.inl i)) (columns h (.inl i))) * (shoot h M d).det := by
  let Z := rotated h M
  have he : Z.toBlocks₁₁ * table h M d = -Z.toBlocks₁₂ :=
    (hM.lowerBand h).mul_forward _
  have hs := det_of_solve _ _ _ Z.toBlocks₂₁ Z.toBlocks₂₂ he
  rw [Matrix.fromBlocks_toBlocks, (hM.lowerBand h).det] at hs
  rw [← det_rotated]
  exact hs

end ManyBody.Band

end
