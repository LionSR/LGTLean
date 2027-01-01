/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.InterpolateBand

/-!
# A bounded-degree formula for the entire family of seventh Casimirs

Fix the species of the unpaired triple. A table of nine polynomials over ℚ
in seven variables, each of total degree at most twelve, gives all entries
in all dimensions and all sectors. In each column only nine evaluations and
one common denominator are needed. The one-dimensional case with a vanishing
denominator is zero, as is division by zero in the definition below.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- A single polynomial evaluation per entry inside the band. -/
def bandMatrix (Q : Fin 9 → KetPolynomial) (t a b c d e f : ℕ) :
    Matrix (Fin (chainLength d e f + 1)) (Fin (chainLength d e f + 1)) ℚ :=
  Matrix.of fun l i ↦ if l ∈ casimirWindow i then
    atPowers (columnPowers t a b c d e f i) (Q (bandOffset i l)) /
      (ketDenom (columnPowers t a b c d e f 0) : ℚ)
    else 0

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

/-- **A single rational formula for all sector sizes.** For the seventh
Casimir of arXiv:2407.19181v2, Eq. (67), one table of nine degree-twelve
polynomials suffices for each species. The same denominator works in every
column. The bandwidth and degree bounds are independent of all irrep labels. -/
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
