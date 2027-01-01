/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.WindowSamples
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Nine universal rational polynomials

Use the points `1, …, 9` in every column of every sector. Inverting the
same Vandermonde matrix recovers the coefficients of the action on the
original kets. Since the inverse is constant, the degree in the seven
input powers stays at most twelve.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

def samplePoint (j : Fin 9) : ℚ := (j.val : ℚ) + 1

theorem samplePoint_ne_zero (j : Fin 9) : samplePoint j ≠ 0 := by
  unfold samplePoint
  positivity

/-- The same inverse is used along the chain and across sectors. -/
def inverseSamples : Matrix (Fin 9) (Fin 9) ℚ := (Matrix.vandermonde samplePoint)⁻¹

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

/-- Interpolation in the evaluation variable. -/
def bandPolynomials (P : Fin 9 → KetPolynomial) (k : Fin 9) : KetPolynomial :=
  ∑ j, C (inverseSamples k j * samplePoint j ^ 4) * P j

theorem totalDegree_bandPolynomials {P : Fin 9 → KetPolynomial}
    (hP : ∀ j, (P j).totalDegree ≤ 12) (k : Fin 9) :
    (bandPolynomials P k).totalDegree ≤ 12 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
    (totalDegree_mul _ _).trans ?_)
  simpa only [totalDegree_C, zero_add] using hP j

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
