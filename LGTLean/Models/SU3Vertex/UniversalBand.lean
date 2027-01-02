/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.InterpolateBand

/-!
# One formula for the matrices of the seventh Casimir operator in all sectors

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

**Theorem.** For each species `s` there are nine polynomials `R_0, …, R_8` over `ℚ` in seven
variables, of total degree at most `12`, such that in every sector

  `A_{li} = R_{l-i+4}(u_i) / D`   for `|l - i| ≤ 4`.

The polynomials do not depend on the sector or its dimension. If some leg carries no boson, the
sector has dimension one, `D = 0` and `A = 0`, and the formula holds with the convention
`x / 0 = 0`.

The polynomials are constructed in `InterpolateBand.lean` from values at nine evaluation points.

## Main definitions

* `LGT.SU3Vertex.bandMatrix` — the matrix given by the formula.

## Main results

* `LGT.SU3Vertex.exists_universalBand` — the theorem.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The matrix with the entries `Q_{l-i+4}(u_i) / D` for `|l - i| ≤ 4` and `0` otherwise, for nine
polynomials `Q` in the powers of a ket. -/
def bandMatrix (Q : Fin 9 → KetPolynomial) (t a b c d e f : ℕ) :
    Matrix (Fin (chainLength d e f + 1)) (Fin (chainLength d e f + 1)) ℚ :=
  Matrix.of fun l i ↦ if l ∈ casimirWindow i then
    atPowers (columnPowers t a b c d e f i) (Q (bandOffset i l)) /
      (ketDenom (columnPowers t a b c d e f 0) : ℚ)
    else 0

/-- In a sector of dimension one the seventh Casimir operator is zero. -/
theorem IsCasimirBand.eq_zero {s : Bool} {t a b c d e f : ℕ} {A}
    (hA : IsCasimirBand s t a b c d e f A) (h0 : a * b * c = 0)
    (hd : chainLength d e f = 0) : A = 0 := by
  let W := sector (label (quanta a b c d e f) s t)
  have hn : Module.finrank ℂ W = 1 := by
    rw [finrank_sector s t d e f h0]
    exact congrArg (· + 1) hd
  have hw : W ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hn
    contradiction
  have hi : W ⊓ LinearMap.ker seventhCasimir = W :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left ((finrank_sector_inf_ker hw).trans hn.symm)
  ext l i
  have hv : chainKet s t a b c d e f i ∈ W :=
    chainKet_mem_sector _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ i.isLt)
  have he : seventhCasimir (chainKet s t a b c d e f i) = 0 :=
    LinearMap.mem_ker.mp (inf_eq_left.mp hi hv)
  rw [(hA i).1] at he
  have hc := Fintype.linearIndependent_iff.mp (linearIndependent_chainKet s t a b c d e f)
    (fun l ↦ (A l i : ℂ)) he l
  exact_mod_cast hc

/-- The matrix `A` of the seventh Casimir operator is the one given by the interpolated
polynomials, in every sector. -/
theorem IsCasimirBand.eq_bandMatrix {s : Bool} {t a b c d e f : ℕ} {A}
    (hA : IsCasimirBand s t a b c d e f A) (h0 : a * b * c = 0)
    {P : Fin 9 → KetPolynomial} (hP : ∀ j, IsSample s (samplePoint j) (P j)) :
    A = bandMatrix (bandPolynomials P) t a b c d e f := by
  ext l i
  rw [bandMatrix, Matrix.of_apply]
  split
  next hl =>
    rw [← ketDenom_column t a b c d e f i]
    by_cases hu : ∀ I, 0 < legSize (columnPowers t a b c d e f i) I
    · rw [bandPolynomials_entry hA hP i hu hl, mul_div_cancel_left₀]
      exact_mod_cast (ketDenom_pos hu).ne'
    · have hd : chainLength d e f = 0 := Nat.eq_zero_of_not_pos fun hh ↦
        hu (legSize_pos_of_chain t a b c hh i)
      push Not at hu
      obtain ⟨I, hI⟩ := hu
      have hz : ketDenom (columnPowers t a b c d e f i) = 0 := by
        rw [ketDenom, Finset.prod_eq_zero (Finset.mem_univ I) (Nat.eq_zero_of_le_zero hI), mul_zero]
      rw [hz, hA.eq_zero h0 hd, Matrix.zero_apply, Nat.cast_zero, div_zero]
  next hl => exact Classical.byContradiction fun hn ↦ hl (((hA i).2 l).1 hn)

/-- **One rational formula for all sectors.** For the seventh Casimir operator of
arXiv:2407.19181v2, Eq. (67), and each species `s` there are nine polynomials over `ℚ` in seven
variables, of total degree at most twelve, that give all entries of its matrix in every sector, as
`Q_{l-i+4}(u_i) / D`. The same denominator `D` works in every column. -/
theorem exists_universalBand (s : Bool) :
    ∃ Q : Fin 9 → KetPolynomial, (∀ k, (Q k).totalDegree ≤ 12) ∧
      ∀ (t a b c d e f : ℕ), a * b * c = 0 →
        IsCasimirBand s t a b c d e f (bandMatrix Q t a b c d e f) := by
  have hs (j : Fin 9) : ∃ P, IsSample s (samplePoint j) P := by
    exact exists_ratSample s (r := samplePoint j) (samplePoint_ne_zero j)
  choose P hP using hs
  refine ⟨bandPolynomials P, totalDegree_bandPolynomials (fun j ↦ (hP j).1),
    fun t a b c d e f h0 ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_casimirBand s t d e f h0
  rwa [← hA.eq_bandMatrix h0 hP]

end LGT.SU3Vertex

end
