/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.PowerSample
import LGTLean.Models.SU3Vertex.UniversalBand

/-!
# The leading matrix is tridiagonal

With the six starting link powers fixed, multiply the Casimir matrix by its
common denominator. This is a polynomial family in the triple power of degree
at most nine. Its coefficient at degree nine is tridiagonal. Every available
neighbour has a nonzero coefficient.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- Entries at offsets minus one, zero and one in a nine-entry window. -/
def leadingOffset (x y : ℂ) (k : Fin 9) : ℂ :=
  (if k = 3 then x else 0) + (if k = 4 then x + y else 0) + (if k = 5 then y else 0)

theorem inverseSamples_complex (k l : Fin 9) :
    ∑ j, (inverseSamples k j : ℂ) * (samplePoint j : ℂ) ^ l.val =
      if k = l then 1 else 0 := by
  have h := congrArg (fun z : ℚ ↦ (z : ℂ)) (inverseSamples_sum k l)
  by_cases he : k = l <;> simpa [he] using h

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

/-- The coefficient of degree nine after clearing the scalar denominator. -/
def leadingMatrix (a b c d e f : ℕ) :
    Matrix (Fin (chainLength d e f + 1)) (Fin (chainLength d e f + 1)) ℂ :=
  Matrix.of fun l i ↦ if l ∈ casimirWindow i then
    leadingOffset (forwardWeight a b c i) (reverseWeight d e f i) (bandOffset i l) else 0

/-- The cleared Casimir family. -/
def clearedMatrix (Q : Fin 9 → KetPolynomial) (a b c d e f t : ℕ) :=
  (ketDenom (columnPowers t a b c d e f 0) : ℂ) •
    (bandMatrix Q t a b c d e f).map (algebraMap ℚ ℂ)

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
