/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.PowerSample
import LGTLean.Models.SU3Vertex.UniversalBand

/-!
# The seventh Casimir matrix is tridiagonal to leading order in the number of determinants

The kets `chainKet s t a b c d e f i`, `0 ≤ i ≤ min d (min e f)`, of a sector of a trivalent `SU(3)`
vertex have the powers `a + i, b + i, c + i` of the links `L†₀₁, L†₁₂, L†₂₀`, the powers
`d - i, e - i, f - i` of `L†₁₀, L†₂₁, L†₀₂`, and `t` unpaired determinants of the species `s`
(`false` for `T_A†`, `true` for `T_B†`), where `a b c = 0`. We write `u_i` (`columnPowers`) for
these seven numbers. The sector has dimension `n = min d (min e f) + 1`.

The seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) acts by a rational matrix
`A`, `C_T ket_i = ∑ l, A_{li} ket_l`, with `A_{li} = 0` for `|l - i| > 4` and `A_{li} ≠ 0` for
`|l - i| = 4` (`IsCasimirBand`).

Let `m_I(u)` be the number of bosons on leg `I`, and `D(u) = ∏ I, m_I (m_I + 1)` (`ketDenom`). The
`m_I` and `D` are the same for all kets of a sector.

For fixed `a, …, f` the matrix `D A` is a polynomial function of `t` of degree at most nine
(`clearedMatrix`). Its coefficient `L` at `t⁹` (`leadingMatrix`) is tridiagonal with
`L_{i-1,i} = α_i`, `L_{i,i} = α_i + β_i`, `L_{i+1,i} = β_i`, where `α_i = (a + i) (b + i) (c + i)`
and `β_i = (d - i) (e - i) (f - i)`.

Every `α_i` with `i ≥ 1` and every `β_i` with `i < n - 1` is positive. So the limit of `A`,
suitably scaled, for a large number of unpaired determinants is a tridiagonal matrix without zeros
next to the diagonal, although `A` itself has four diagonals on each side.
`GenericSimplicity.lean` deduces that the spectrum is simple for all but finitely many `t`.

The proof uses the polynomials of `InterpolateBand.lean` for the entries of `D A` and the top
coefficient of their values found in `PowerSample.lean`.

## Main definitions

* `LGT.SU3Vertex.leadingMatrix` — the matrix `L`.
* `LGT.SU3Vertex.clearedMatrix` — the matrix `D A` as a function of `t`.

## Main results

* `LGT.SU3Vertex.top_clearedMatrix` — each entry of `D A` is a polynomial in `t` of degree at most
  nine with the coefficient `L_{li}` at `t⁹`, in sectors of dimension at least two.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- The value `x` at position `3`, `x + y` at position `4`, `y` at position `5` of a window of
nine entries, and `0` elsewhere. -/
def leadingOffset (x y : ℂ) (k : Fin 9) : ℂ :=
  (if k = 3 then x else 0) + (if k = 4 then x + y else 0) + (if k = 5 then y else 0)

/-- The defining property of the inverse Vandermonde matrix of the points `1, …, 9`, over `ℂ`. -/
theorem inverseSamples_complex (k l : Fin 9) :
    ∑ j, (inverseSamples k j : ℂ) * (samplePoint j : ℂ) ^ l.val =
      if k = l then 1 else 0 := by
  have h := congrArg (fun z : ℚ ↦ (z : ℂ)) (inverseSamples_sum k l)
  by_cases he : k = l <;> simpa [he] using h

/-- Interpolation recovers the coefficients `x, x + y, y` of the polynomial
`x r³ + (x + y) r⁴ + y r⁵`. -/
theorem sum_sampleLeading (k : Fin 9) (x y : ℂ) :
    ∑ j, (inverseSamples k j : ℂ) * sampleLeading x y (samplePoint j) =
      leadingOffset x y k := by
  have h (l : Fin 9) (z : ℂ) :
      ∑ j, (inverseSamples k j : ℂ) * (z * (samplePoint j : ℂ) ^ l.val) =
        if k = l then z else 0 := by
    simp_rw [mul_left_comm _ z, ← Finset.mul_sum, inverseSamples_complex]
    simp [mul_ite]
  simp only [sampleLeading, mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h 3 x) (h 4 (x + y))) (h 5 y)

/-- The value of the interpolated polynomial `R_k` at ket `i` is a polynomial in `t` of degree at
most nine. Its coefficient at `t⁹` is `α_i`, `α_i + β_i`, `β_i` for `k = 3, 4, 5` and zero
otherwise. -/
theorem top_bandPolynomials {s : Bool} {P : Fin 9 → KetPolynomial}
    (hP : ∀ j, IsSample s (samplePoint j) (P j))
    (a b c d e f i : ℕ) (hu : ∀ t I, 0 < legSize (columnPowers t a b c d e f i) I)
    (k : Fin 9) :
    HasTopCoeff 9
      (fun t ↦ (atPowers (columnPowers t a b c d e f i) (bandPolynomials P k) : ℂ))
      (leadingOffset (forwardWeight a b c i) (reverseWeight d e f i) k) := by
  have he (j : Fin 9) := ((hP j).triplePower (samplePoint_ne_zero j) a b c d e f i hu).scale
    (inverseSamples k j : ℂ)
  have hC (u : KetPowers) (z : ℚ) : atPowers u (C z) = z := eval_C z
  rw [← sum_sampleLeading]
  simp only [bandPolynomials, map_sum, map_mul, hC, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    mul_assoc]
  exact HasTopCoeff.sum _ he

/-- The tridiagonal matrix `L` with `L_{i-1,i} = α_i`, `L_{i,i} = α_i + β_i`, `L_{i+1,i} = β_i`,
where `α_i = (a + i) (b + i) (c + i)` and `β_i = (d - i) (e - i) (f - i)`. It is the coefficient
of `t⁹` in `D A`. -/
def leadingMatrix (a b c d e f : ℕ) :
    Matrix (Fin (chainLength d e f + 1)) (Fin (chainLength d e f + 1)) ℂ :=
  Matrix.of fun l i ↦ if l ∈ casimirWindow i then
    leadingOffset (forwardWeight a b c i) (reverseWeight d e f i) (bandOffset i l) else 0

/-- The matrix `D A`, with `A` given by nine polynomials `Q`, as a function of the number `t` of
determinants. -/
def clearedMatrix (Q : Fin 9 → KetPolynomial) (a b c d e f t : ℕ) :=
  (ketDenom (columnPowers t a b c d e f 0) : ℂ) •
    (bandMatrix Q t a b c d e f).map (algebraMap ℚ ℂ)

/-- In a sector of dimension at least two every entry of `D A` is a polynomial in `t` of degree at
most nine whose coefficient at `t⁹` is the entry of `L`. -/
theorem top_clearedMatrix {s : Bool} {P : Fin 9 → KetPolynomial}
    (hP : ∀ j, IsSample s (samplePoint j) (P j))
    (a b c : ℕ) {d e f : ℕ} (hd : 0 < chainLength d e f)
    (l i : Fin (chainLength d e f + 1)) :
    HasTopCoeff 9 (fun t ↦ clearedMatrix (bandPolynomials P) a b c d e f t l i)
      (leadingMatrix a b c d e f l i) := by
  have hc (z : ℚ) : algebraMap ℚ ℂ z = (z : ℂ) := by simp
  by_cases h : l ∈ casimirWindow i
  · have hz (t : ℕ) : (ketDenom (columnPowers t a b c d e f 0) : ℂ) ≠ 0 := by
      have ht := ketDenom_pos (legSize_pos_of_chain t a b c hd i)
      rw [ketDenom_column] at ht
      exact_mod_cast ht.ne'
    simp only [clearedMatrix, Matrix.smul_apply, Matrix.map_apply, leadingMatrix, bandMatrix,
      Matrix.of_apply, h, ↓reduceIte, hc, smul_eq_mul, Rat.cast_div, Rat.cast_natCast,
      mul_div_cancel₀ _ (hz _)]
    exact top_bandPolynomials hP a b c d e f i (fun t ↦ legSize_pos_of_chain t a b c hd i) _
  · simp only [clearedMatrix, Matrix.smul_apply, Matrix.map_apply, leadingMatrix, bandMatrix,
      Matrix.of_apply, h, ↓reduceIte, map_zero, smul_zero]
    exact HasTopCoeff.zero _

end LGT.SU3Vertex

end
