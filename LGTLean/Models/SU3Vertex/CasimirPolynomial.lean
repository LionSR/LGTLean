/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirReduction
import LGTLean.Net.Krylov.Charpoly

/-!
# Exact four by four spectral test for the seventh Casimir

A single array of at most `4n` rationals gives a determinant formula over ℚ
for the characteristic polynomial in a sector of dimension `n`. The kernel
of the evaluated matrix at any complex number gives the corresponding
eigenspace. The result concerns the operator of arXiv:2407.19181v2, Eq. (67).
-/

open ManyBody.Krylov Polynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- Coefficient matrix for the four starting overlaps. -/
def casimirPolynomial {n : ℕ} (A : Matrix (Fin 4) (Fin n) ℚ) : Matrix (Fin 4) (Fin 4) ℚ[X] :=
  transfer casimirChain (fun i ↦ i.val / 4) (casimirSteps n) A

/-- Restriction of the seventh Casimir to a sector. -/
def sectorCasimir (w : Bool × Fin 3 → ℕ) : Module.End ℂ (sector w) :=
  seventhCasimir.restrict fun _ hy ↦ seventhCasimir_mem_sector hy

theorem map_casimirPolynomial {n : ℕ} (A : Matrix (Fin 4) (Fin n) ℚ) :
    (casimirPolynomial A).map (Polynomial.map (algebraMap ℚ ℂ)) =
      reduced casimirChain (fun i : Fin n ↦ i.val / 4) (casimirSteps n)
        (fun r i ↦ (A r i : ℂ)) := by
  rw [casimirPolynomial, map_transfer, reduced_eq_transfer]
  congr 1

/-- **Exact four by four reduction, including all multiplicities.** In a chain
of dimension `n`, the determinant over ℚ recovers the entire characteristic
polynomial after inclusion in ℂ. At every shift the kernel determines the
actual sector eigenspace. No bound on the irrep labels is needed. -/
theorem exists_casimirPolynomial (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ)
    (h0 : a * b * c = 0) :
    ∃ A : Matrix (Fin 4) (Fin (chainLength d e f + 1)) ℚ,
      (casimirPolynomial A).det.map (algebraMap ℚ ℂ) =
        (sectorCasimir (label (quanta a b c d e f) s t)).charpoly ∧
      ∀ μ : ℂ, Nonempty ((sector (label (quanta a b c d e f) s t) ⊓
        Module.End.eigenspace seventhCasimir μ : Submodule ℂ Fock) ≃ₗ[ℂ]
          LinearMap.ker ((casimirPolynomial A).map (eval₂ (algebraMap ℚ ℂ) μ)).mulVecLin) := by
  obtain ⟨A, hA⟩ := exists_casimirShiftBasis s t d e f h0
  refine ⟨Matrix.of A, ?_, fun μ ↦ ?_⟩
  · have h := (Polynomial.mapRingHom (algebraMap ℚ ℂ)).map_det
      (casimirPolynomial (Matrix.of A))
    exact h.trans ((congrArg Matrix.det (map_casimirPolynomial (Matrix.of A))).trans
      hA.det_reduced)
  · have he : (casimirPolynomial (Matrix.of A)).map (eval₂ (algebraMap ℚ ℂ) μ) =
        ((casimirPolynomial (Matrix.of A)).map (Polynomial.map (algebraMap ℚ ℂ))).map
          (eval μ) := by
      ext r i : 1
      simp only [Matrix.map_apply, Polynomial.eval_map]
    rw [he, map_casimirPolynomial]
    exact ⟨hA.eigenEquiv μ⟩

end LGT.SU3Vertex

end
