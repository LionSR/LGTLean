/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirReduction
import LGTLean.Net.Krylov.Charpoly

/-!
# The spectrum of the seventh Casimir operator from a four by four polynomial matrix

The naive ket `ket k s t` is the harmonic polynomial that agrees modulo `traceIdeal` with
`∏_{I ≠ J} N_IJ ^ k_IJ * T_s ^ t`. It has `k_IJ` directed links `I → J` and `t` unpaired
determinants of species `s`. The sector `sector w` is the span of the kets with `w (false, I)`
bosons `a` and `w (true, I)` bosons `b` on each leg `I`. Let `C_T = (T_A T_B)† T_A T_B` be the
seventh Casimir operator of arXiv:2407.19181v2, Eq. (67), restricted to a sector of dimension `n`
(`sectorCasimir`).

The sector has a basis of iterates of `C_T` on the first four kets, in which `C_T` is a shift up to
four columns with rational entries `A r i`, `r < 4`, `i < n`. From this array one forms the `4 × 4`
matrix of rational polynomials

  `P r s = δ_{rs} X ^ (m s) - ∑ i with i % 4 = s, A r i X ^ (i / 4)`, `m s = (n + 3 - s) / 4`

(`casimirPolynomial A`), where the quotients are rounded down. The general theory of such bases
gives

* `det P` is the characteristic polynomial of `C_T` on the sector;
* for every complex `μ` the eigenspace of `C_T` at `μ` in the sector is isomorphic to the kernel of
  `P(μ)`.

The array `A` is proved to exist. It is not computed here.

## Main definitions

* `LGT.SU3Vertex.casimirPolynomial`, `LGT.SU3Vertex.sectorCasimir`.

## Main results

* `LGT.SU3Vertex.exists_casimirPolynomial`: the two statements above.
-/

open ManyBody.Krylov Polynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The `4 × 4` matrix of polynomials `δ_{rs} X ^ (m s) - ∑ i with i % 4 = s, A r i X ^ (i / 4)`
over the rational numbers, with `m s = (n + 3 - s) / 4`. -/
def casimirPolynomial {n : ℕ} (A : Matrix (Fin 4) (Fin n) ℚ) : Matrix (Fin 4) (Fin 4) ℚ[X] :=
  transfer casimirChain (fun i ↦ i.val / 4) (casimirSteps n) A

/-- The restriction of the seventh Casimir operator to a sector. -/
def sectorCasimir (w : Bool × Fin 3 → ℕ) : Module.End ℂ (sector w) :=
  seventhCasimir.restrict fun _ hy ↦ seventhCasimir_mem_sector hy

/-- After inclusion of the rational numbers in the complex numbers, `casimirPolynomial A` is the
polynomial matrix `reduced` of the general theory. -/
theorem map_casimirPolynomial {n : ℕ} (A : Matrix (Fin 4) (Fin n) ℚ) :
    (casimirPolynomial A).map (Polynomial.map (algebraMap ℚ ℂ)) =
      reduced casimirChain (fun i : Fin n ↦ i.val / 4) (casimirSteps n)
        (fun r i ↦ (A r i : ℂ)) := by
  rw [casimirPolynomial, map_transfer, reduced_eq_transfer]
  congr 1

/-- **Reduction to a four by four matrix.** In every sector there is a rational array `A` such that
the determinant of `casimirPolynomial A` is the characteristic polynomial of the seventh Casimir
operator on the sector, and for every complex `μ` its eigenspace at `μ` is isomorphic to the kernel
of the matrix evaluated at `μ`. The condition `a * b * c = 0` says that `a, b, c, d, e, f` are the
link numbers of the first ket of the chain of the sector. -/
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
