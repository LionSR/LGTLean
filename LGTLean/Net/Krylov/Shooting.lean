/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Forward

/-!
# The determinant of a band matrix as a determinant of the size of the bandwidth

Let `M` be an `n × n` matrix over a commutative ring, `n = m + w`, with `M i j = 0` for
`|i - j| > w` and with units on the outermost upper diagonal `j = i + w`; the inverses `d i j` of
these units are given (`IsBand w M d`). Move the first `w` columns of `M` to the right (`rotated`).
In block form, with blocks of sizes `m` and `w`, the result is `(B, A; D, C)` with `B` lower
triangular of lower bandwidth `2w` and with the outer diagonal of `M` on its diagonal.

Forward substitution (`forward`) solves `B X = -A` with `w` right-hand sides; its solution is
`table`. The `w × w` matrix `shoot = D X + C` is the residual in the last `w` equations when the
first `m` equations are solved with arbitrary values for the first `w` unknowns. Then

  `± det M = (∏ i < m, M i (i + w)) * det (shoot h M d)`,

where the sign is that of the cyclic permutation of the columns. For fixed `w` the table has
`m * w` entries, each computed from at most `2w` earlier ones.

## Main definitions

* `ManyBody.Band.IsBand`: band matrices with invertible outermost upper diagonal.
* `ManyBody.Band.table`, `ManyBody.Band.shoot`: the forward table and the `w × w` residual matrix.

## Main results

* `ManyBody.Band.IsBand.det_shoot`: the determinant formula above.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {m n w b : ℕ}

/-- `M` vanishes at distance greater than `w` from the diagonal, and its entries on the outermost
upper diagonal `j = i + w` are units, with inverses `d i j`. -/
structure IsBand (w : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (d : Fin n → Fin n → R) : Prop where
  /-- Entries more than `w` places to the right of the diagonal vanish. -/
  right : ∀ i j : Fin n, i.val + w < j.val → M i j = 0
  /-- Entries more than `w` places to the left of the diagonal vanish. -/
  left : ∀ i j : Fin n, j.val + w < i.val → M i j = 0
  /-- `d i j` is the inverse of the entry `M i j` on the outermost upper diagonal. -/
  pivot : ∀ i j : Fin n, i.val + w = j.val → M i j * d i j = 1

/-- The splitting of the `n = m + w` row indices into the first `m` and the last `w`. -/
def rows (h : n = m + w) : (Fin m ⊕ Fin w) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h.symm)

/-- The splitting of the `n = m + w` column indices into the last `m`, listed first, and the first
`w`. -/
def columns (h : n = m + w) : (Fin m ⊕ Fin w) ≃ Fin n :=
  (Equiv.sumComm (Fin m) (Fin w)).trans
    (finSumFinEquiv.trans (finCongr ((Nat.add_comm w m).trans h.symm)))

theorem rows_inl (h : n = m + w) (i : Fin m) : (rows h (.inl i)).val = i.val := rfl

theorem columns_inl (h : n = m + w) (i : Fin m) :
    (columns h (.inl i)).val = w + i.val := rfl

/-- The matrix `M` with its first `w` columns moved to the right, indexed by blocks of sizes `m`
and `w`. -/
def rotated (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) :=
  M.submatrix (rows h) (columns h)

/-- The sign of the permutation that moves the first `w` of `n = m + w` columns to the end. -/
def rotationSign (h : n = m + w) : ℤˣ := Equiv.Perm.sign ((columns h).trans (rows h).symm)

/-- Moving the first `w` columns to the end multiplies the determinant by the sign of the
permutation. -/
theorem det_rotated (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) :
    (rotated h M).det = ((rotationSign h : ℤ) : R) * M.det := by
  let σ := (columns h).trans (rows h).symm
  have he : ((M.submatrix (rows h) (rows h)).submatrix id σ) = rotated h M := by
    ext i j
    simp [rotated, σ]
  rw [← he, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rfl

/-- The inverses `d i (i + w)` of the entries on the outermost upper diagonal, in the rows
`i < m`. -/
def inversePivots (h : n = m + w) (d : Fin n → Fin n → R) (i : Fin m) : R :=
  d (rows h (.inl i)) (columns h (.inl i))

/-- The `m × w` matrix `X` solving `B X = -A`, where `(B, A)` are the first `m` rows of the matrix
with rotated columns. Column `j` holds the coordinates `w, …, n - 1` of the vector that satisfies
the first `m` equations and whose first `w` coordinates are the `j`th unit vector. -/
def table (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Fin n → R) :=
  forward (2 * w) (rotated h M).toBlocks₁₁ (inversePivots h d) (-(rotated h M).toBlocks₁₂)

/-- The `w × w` matrix `D X + C` of residuals of the last `w` equations, where `X = table h M d`
solves the first `m` equations. -/
def shoot (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Fin n → R) :
    Matrix (Fin w) (Fin w) R :=
  (rotated h M).toBlocks₂₁ * table h M d + (rotated h M).toBlocks₂₂

/-- After the rotation of the columns, the leading `m × m` block is lower triangular with lower
bandwidth `2w`, and the outermost upper diagonal of `M` is its diagonal. -/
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

/-- **The determinant of a band matrix.** If `M` has bandwidth `w` and units on the outermost upper
diagonal, then up to the sign of the column rotation `det M` is the product of these units times
the determinant of the `w × w` matrix `shoot h M d`. -/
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
