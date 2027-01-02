/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.WindowSamples
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The entries of the seventh Casimir matrix by interpolation at nine points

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

For a number `r` let `ev_r` (`evalChain s r`) be the evaluation at a point where the species `s` is
the identity matrix and `a(I)·b(J)` is `0` for `I = J`, `r` for the link `L†₀₁`, and `1` for the
other five links. It maps a naive ket with the power `u 0` of `L†₀₁` to `r^(u 0)`. For rational
`r ≠ 0` there is a polynomial `P` in seven variables over `ℚ`, of total degree at most `12`, with
`D(u) ev_r(C_T ket_u) = r^(u 0) P(u)` for all kets with a boson on each leg (`IsSample s r P`).

Choose such polynomials `P_j` for the nine points `r = 1, …, 9`. The nine entries of a column of
`A`, times `D`, are the coefficients of a polynomial of degree at most eight in `r` with the values
`r⁴ P_j(u_i)` (`IsSample.window`). The inverse of the `9 × 9` Vandermonde matrix of the points
`1, …, 9` recovers them. So the nine combinations

  `R_k = ∑ j, (Vandermonde⁻¹)_{kj} r_j⁴ P_j`   (`bandPolynomials P`),   `k = 0, …, 8`,

are polynomials in seven variables of total degree at most `12`, which do not depend on the
sector, and `R_{l-i+4}(u_i) = D A_{li}` for `|l - i| ≤ 4`.

## Main definitions

* `LGT.SU3Vertex.samplePoint`, `LGT.SU3Vertex.inverseSamples` — the points and the inverse
  Vandermonde matrix.
* `LGT.SU3Vertex.bandPolynomials` — the polynomials `R_k`.

## Main results

* `LGT.SU3Vertex.bandPolynomials_entry` — the entries of `A`.
* `LGT.SU3Vertex.totalDegree_bandPolynomials` — the degree bound.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The interpolation points `1, 2, …, 9`. -/
def samplePoint (j : Fin 9) : ℚ := (j.val : ℚ) + 1

theorem samplePoint_ne_zero (j : Fin 9) : samplePoint j ≠ 0 := by
  unfold samplePoint
  positivity

/-- The inverse of the Vandermonde matrix of the points `1, …, 9`. -/
def inverseSamples : Matrix (Fin 9) (Fin 9) ℚ := (Matrix.vandermonde samplePoint)⁻¹

/-- The defining property of the inverse Vandermonde matrix. -/
theorem inverseSamples_sum (k l : Fin 9) :
    ∑ j, inverseSamples k j * samplePoint j ^ l.val = if k = l then 1 else 0 := by
  have hi : Function.Injective samplePoint := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val : ℚ) + 1 = j.val + 1 from h)
  have hm := Matrix.nonsing_inv_mul (Matrix.vandermonde samplePoint)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi))
  simpa only [inverseSamples, Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply]
    using congrArg (fun M ↦ M k l) hm

/-- The nine polynomials `R_k = ∑ j, (Vandermonde⁻¹)_{kj} r_j⁴ P_j` in the seven powers of a ket. -/
def bandPolynomials (P : Fin 9 → KetPolynomial) (k : Fin 9) : KetPolynomial :=
  ∑ j, C (inverseSamples k j * samplePoint j ^ 4) * P j

/-- If the `P_j` have total degree at most `12`, so have the `R_k`. -/
theorem totalDegree_bandPolynomials {P : Fin 9 → KetPolynomial}
    (hP : ∀ j, (P j).totalDegree ≤ 12) (k : Fin 9) :
    (bandPolynomials P k).totalDegree ≤ 12 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
    (totalDegree_mul _ _).trans ?_)
  simpa only [totalDegree_C, zero_add] using hP j

/-- The value of `R_k` at ket `i` is `D A_{li}` if `k = l - i + 4` for a row `l` of the chain, and
`0` if there is no such row. Every leg of the ket has to carry a boson. -/
theorem atPowers_bandPolynomials {s : Bool} {t a b c d e f : ℕ} {A}
    (hA : IsCasimirBand s t a b c d e f A)
    {P : Fin 9 → KetPolynomial} (hP : ∀ j, IsSample s (samplePoint j) (P j))
    (i : Fin (chainLength d e f + 1)) (hu : ∀ I, 0 < legSize (columnPowers t a b c d e f i) I)
    (k : Fin 9) :
    atPowers (columnPowers t a b c d e f i) (bandPolynomials P k) =
      ∑ l ∈ casimirWindow i, if k = bandOffset i l then
        (ketDenom (columnPowers t a b c d e f i) : ℚ) * A l i else 0 := by
  let u := columnPowers t a b c d e f i
  have hC (c : ℚ) : atPowers u (C c) = c := eval_C c
  change atPowers u _ = _
  simp only [bandPolynomials, map_sum, map_mul, hC]
  have he (j : Fin 9) : samplePoint j ^ 4 * atPowers u (P j) =
      ∑ l ∈ casimirWindow i, samplePoint j ^ (bandOffset i l).val *
        ((ketDenom u : ℚ) * A l i) := (hP j).window hA (samplePoint_ne_zero j) i hu
  simp only [mul_assoc, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, inverseSamples_sum]
  simp [ite_mul, u]

/-- For `|l - i| ≤ 4` the value of `R_{l-i+4}` at ket `i` is `D A_{li}`, if every leg of the ket
carries a boson. -/
theorem bandPolynomials_entry {s : Bool} {t a b c d e f : ℕ} {A}
    (hA : IsCasimirBand s t a b c d e f A)
    {P : Fin 9 → KetPolynomial} (hP : ∀ j, IsSample s (samplePoint j) (P j))
    (i : Fin (chainLength d e f + 1)) (hu : ∀ I, 0 < legSize (columnPowers t a b c d e f i) I)
    {l : Fin (chainLength d e f + 1)} (hl : l ∈ casimirWindow i) :
    atPowers (columnPowers t a b c d e f i) (bandPolynomials P (bandOffset i l)) =
      (ketDenom (columnPowers t a b c d e f i) : ℚ) * A l i := by
  rw [atPowers_bandPolynomials hA hP i hu, Finset.sum_eq_single_of_mem l hl]
  · exact ite_eq_left rfl
  · intro j hj hne
    exact ite_eq_right fun h ↦ hne (bandOffset_injOn i hj hl h.symm)

end LGT.SU3Vertex

end
