/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.LeadingMatrix
import LGTLean.Net.Krylov.Hessenberg

/-!
# A cyclic vector for the seventh Casimir matrix for all but finitely many numbers of determinants

The kets `chainKet s t a b c d e f i`, `0 ≤ i ≤ min d (min e f)`, of a sector of a trivalent
`SU(3)` vertex have the powers `a + i, b + i, c + i` of the links `L†₀₁, L†₁₂, L†₂₀`, the powers
`d - i, e - i, f - i` of `L†₁₀, L†₂₁, L†₀₂`, and `t` unpaired determinants of the species `s`
(`false` for `T_A†`, `true` for `T_B†`), where `a b c = 0`. We write `u_i` (`columnPowers`) for
these seven numbers. The sector has dimension `n = min d (min e f) + 1`.

The seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) acts by a rational
matrix `A`, `C_T ket_i = ∑ l, A_{li} ket_l`, with `A_{li} = 0` for `|l - i| > 4`
(`IsCasimirBand`).

Let `m_I(u)` be the number of bosons on leg `I`, and `D(u) = ∏ I, m_I (m_I + 1)` (`ketDenom`). The
`m_I` and `D` are the same for all kets of a sector.

For fixed `a, …, f` the matrix `D A` is a polynomial function of `t` of degree at most nine
(`clearedMatrix`). Its coefficient `L` at `t⁹` (`leadingMatrix`) is tridiagonal with
`L_{i-1,i} = α_i`, `L_{i,i} = α_i + β_i`, `L_{i+1,i} = β_i`, where `α_i = (a + i) (b + i) (c + i)`
and `β_i = (d - i) (e - i) (f - i)`.

Let `ε_0` be the first coordinate vector. For a square matrix `M` of order `n` let
`powerTable M 0` be the matrix with the columns `ε_0, M ε_0, …, M^(n-1) ε_0`.

Since `L` is tridiagonal and `α_i ≠ 0` for `i ≥ 1`, the determinant of `powerTable Lᵀ 0` is not
zero. The determinant of `powerTable (D A)ᵀ 0` is a polynomial in `t`, and it is not the zero
polynomial, because its coefficient at the degree `9 (0 + 1 + … + (n - 1))` is that of `L`. Hence
it vanishes for at most `9 n (n - 1) / 2` values of `t`. This bound depends only on the dimension
`n`, not on `a, …, f`.

If the determinant does not vanish, every eigenvector of `A` has nonzero first coordinate. This is
used in `GenericSimplicity.lean`.

## Main results

* `LGT.SU3Vertex.det_powerTable_leading` — the determinant for `L`.
* `LGT.SU3Vertex.cyclic_casimir_except` — the bound for the number of exceptional `t`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

open Matrix

/-- The matrix `L` is tridiagonal. -/
theorem leadingMatrix_zero (a b c d e f : ℕ) {i j : Fin (chainLength d e f + 1)}
    (hij : j.val + 1 < i.val ∨ i.val + 1 < j.val) :
    leadingMatrix a b c d e f j i = 0 := by
  rw [leadingMatrix, Matrix.of_apply]
  split
  next h =>
    have h1 := bandOffset_add h
    have h3 : bandOffset i j ≠ 3 := by omega
    have h4 : bandOffset i j ≠ 4 := by omega
    have h5 : bandOffset i j ≠ 5 := by omega
    simp [leadingOffset, h3, h4, h5]
  · rfl

/-- The entry of `L` in row `i - 1` and column `i` is `α_i = (a + i) (b + i) (c + i)`. -/
theorem leadingMatrix_upper (a b c d e f : ℕ) {i j : Fin (chainLength d e f + 1)}
    (hij : j.val + 1 = i.val) :
    leadingMatrix a b c d e f j i = forwardWeight a b c i := by
  have h : j ∈ casimirWindow i := mem_casimirWindow.mpr (by omega)
  have ho : bandOffset i j = 3 := by have := bandOffset_add h; omega
  simp [leadingMatrix, h, ho, leadingOffset]

/-- The entry of `L` in row `i + 1` and column `i` is `β_i = (d - i) (e - i) (f - i)`. -/
theorem leadingMatrix_lower (a b c d e f : ℕ) {i j : Fin (chainLength d e f + 1)}
    (hij : i.val + 1 = j.val) :
    leadingMatrix a b c d e f j i = reverseWeight d e f i := by
  have h : j ∈ casimirWindow i := mem_casimirWindow.mpr (by omega)
  have ho : bandOffset i j = 5 := by have := bandOffset_add h; omega
  simp [leadingMatrix, h, ho, leadingOffset]

/-- The first coordinate vector is cyclic for the transpose of `L`: its images under the powers of
`Lᵀ` have nonzero determinant. -/
theorem det_powerTable_leading (a b c d e f : ℕ) :
    (powerTable (leadingMatrix a b c d e f)ᵀ 0).det ≠ 0 := by
  apply det_powerTable_ne_zero
  · exact fun i j hj ↦ leadingMatrix_zero a b c d e f (Or.inl hj)
  · intro i j hj
    rw [Matrix.transpose_apply, leadingMatrix_upper a b c d e f hj, forwardWeight]
    have hi : 0 < i.val := by omega
    simp only [ne_eq, mul_eq_zero, Nat.cast_eq_zero]
    omega

/-- **The number of exceptions.** Let `P_j` be polynomials with the property `IsSample` at the nine
points `samplePoint j`, and `D A = clearedMatrix (bandPolynomials P)` the matrix computed from them.
In sectors of dimension `n ≥ 2` with fixed `a, …, f`, the first coordinate vector is cyclic for the
transpose of `D A` for all but at most `9 * n.choose 2` numbers `t` of determinants. -/
theorem cyclic_casimir_except {s : Bool} {P : Fin 9 → KetPolynomial}
    (hP : ∀ j, IsSample s (samplePoint j) (P j))
    (a b c : ℕ) {d e f : ℕ} (hd : 0 < chainLength d e f) :
    ∃ S : Finset ℕ, S.card ≤ 9 * (chainLength d e f + 1).choose 2 ∧
      ∀ t ∉ S, (powerTable (clearedMatrix (bandPolynomials P) a b c d e f t)ᵀ 0).det ≠ 0 := by
  apply cyclic_except _ _ (det_powerTable_leading a b c d e f)
  exact fun i j ↦ top_clearedMatrix hP a b c hd j i

end LGT.SU3Vertex

end
