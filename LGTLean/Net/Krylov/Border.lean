/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.ConstantBand

/-!
# Bordering a band matrix by a column and a zero row

For an `n × n` matrix `A` and a vector `b` let `border A b` be the matrix `(A, b; 0, 0)` of order
`n + 1`. Its characteristic polynomial is `X * charpoly A`, so one eigenvalue zero has been added.

If `A` has bandwidth `w > 0` and constant outermost upper diagonal `a` (`ConstantBand w a A`), and
`b` vanishes except in its last `w` entries, the first of which is `a`, then `border A b` has the
same bandwidth and the same outer diagonal. For products,
`border A b * border B c = border (A * B) (A c)`: the new column of the product depends only on the
column added to the second factor.

## Main results

* `ManyBody.Band.border_charpoly`: the characteristic polynomial.
* `ManyBody.Band.border_mul`: products of bordered matrices.
* `ManyBody.Band.ConstantBand.border`: stability of the constant outer diagonal.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.Band

variable {R S : Type*} [CommRing R] [CommRing S] {n w : ℕ}
  (A B : Matrix (Fin n) (Fin n) R) (b c : Fin n → R)

/-- The matrix `(A, b; 0, 0)` of order `n + 1`, with the column `b` appended on the right and a
zero row at the bottom. -/
def border : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ Fin.lastCases (motive := fun _ ↦ R) 0
    (fun k ↦ Fin.lastCases (motive := fun _ ↦ R) (b k) (A k) j) i

@[simp] theorem border_last (j : Fin (n + 1)) : border A b (Fin.last n) j = 0 := by
  simp [border]

@[simp] theorem border_column (i : Fin n) : border A b i.castSucc (Fin.last n) = b i := by
  simp [border]

@[simp] theorem border_apply (i j : Fin n) : border A b i.castSucc j.castSucc = A i j := by
  simp [border]

theorem border_map (f : R →+* S) :
    (border A b).map f = border (A.map f) (f ∘ b) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

/-- The product of bordered matrices is the bordered product, with appended column `A c`. -/
theorem border_mul : border A b * border B c = border (A * B) (A *ᵥ c) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.mul_apply, mulVec, dotProduct]

variable (v : Fin (n + 1) → R)

theorem border_mulVec_last : (border A b *ᵥ v) (Fin.last n) = 0 := by
  simp [mulVec, dotProduct]

/-- The first `n` coordinates of `border A b *ᵥ v` are `A v' + v_n • b`, with `v'` the first `n`
coordinates of `v`. -/
theorem border_mulVec_init :
    (border A b *ᵥ v) ∘ Fin.castSucc = A *ᵥ (v ∘ Fin.castSucc) + v (Fin.last n) • b := by
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  simp [mul_comm]

/-- Bordering multiplies the characteristic polynomial by `X`. -/
theorem border_charpoly : (border A b).charpoly = Polynomial.X * A.charpoly := by
  have hm : ((border A b).charmatrix).submatrix Fin.castSucc Fin.castSucc = A.charmatrix := by
    ext i j
    simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [Matrix.charpoly, Matrix.det_succ_row _ (Fin.last n),
    Finset.sum_eq_single_of_mem (Fin.last n) (mem_univ _), Fin.succAbove_last, hm]
  · simp [Matrix.charpoly, Matrix.charmatrix, Matrix.scalar_apply, pow_add, ← mul_pow]
  intro j _ hj
  simp [Matrix.charmatrix, Matrix.scalar_apply, Ne.symm hj]

/-- If `b i = 0` for `i + w < n` and `b i = a` for `i + w = n`, bordering by `b` preserves the
bandwidth `w > 0` and the constant outermost upper diagonal `a`. -/
theorem ConstantBand.border {A : Matrix (Fin n) (Fin n) R} {a : R} (hA : ConstantBand w a A)
    (hw : 0 < w) (hz : ∀ i : Fin n, i.val + w < n → b i = 0)
    (hb : ∀ i : Fin n, i.val + w = n → b i = a) : ConstantBand w a (Band.border A b) := by
  constructor <;> intro i j h <;> cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [Fin.val_castSucc, Fin.val_last] at h <;>
    simp only [border_last, border_column, border_apply] <;>
    first | omega | exact hz _ h | exact hb _ h | exact hA.right _ _ h | exact hA.left _ _ h |
      exact hA.pivot _ _ h

end ManyBody.Band

end
