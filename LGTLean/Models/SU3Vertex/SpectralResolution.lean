/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralListing

/-!
# The spectral transform and its explicit inverse

Given the roots, compute each column of the forward transform
and each row of the inverse by two short recurrences. The inverse
also returns the physical projection amplitudes. No dense matrix
inversion is involved.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- Columns are the right eigenvectors. -/
def synthesis (r : Fin (n + 2) → ℂ) := Matrix.of fun i j ↦ Q.stateVector n t (r j) i

/-- Rows are the dual vectors. -/
def analysis (r : Fin (n + 2) → ℂ) := Matrix.of fun i j ↦ Q.dualState n t (r i) j

theorem analysis_apply (r : Fin (n + 2) → ℂ) (v : Fin (n + 2) → ℂ) (i : Fin (n + 2)) :
    (Q.analysis n t r *ᵥ v) i = Q.dualState n t (r i) ⬝ᵥ v := rfl

namespace IsListing

variable {Q n t} {r : Fin (n + 2) → ℂ} (h : Q.IsListing n t r)
include h

theorem left : Q.analysis n t r * Q.synthesis n t r = 1 := by
  ext i j
  change Q.dualState n t (r i) ⬝ᵥ Q.stateVector n t (r j) = _
  rw [Matrix.one_apply]
  split_ifs with he
  · subst j
    exact Q.dual_state n t (h.root i)
  · exact Q.dual_cross n t (h.root i) (h.root j) (h.injective.ne he)

theorem right : Q.synthesis n t r * Q.analysis n t r = 1 := mul_eq_one_comm.mp h.left

theorem det_ne_zero : (Q.synthesis n t r).det ≠ 0 := by
  have hi := congrArg Matrix.det h.right
  rw [Matrix.det_mul, Matrix.det_one] at hi
  exact (IsUnit.of_mul_eq_one _ hi).ne_zero

theorem diagonalize :
    (Q.completeMat n t).map (Int.castRingHom ℂ) * Q.synthesis n t r =
      Q.synthesis n t r * Matrix.diagonal r := by
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrFun (Q.state_eigen n t (h.root j)) i

/-- Integer polynomial with simple nonnegative roots after complexification. -/
theorem factor :
    (Q.levelPolynomial n t).map (Int.castRingHom ℂ) =
      ∏ j, (Polynomial.X - Polynomial.C (r j)) := by
  rw [← complete_charpoly, ← Matrix.charpoly_map,
    Matrix.charpoly_eq_of_mul_eq_mul h.det_ne_zero h.diagonalize, Matrix.charpoly_diagonal]

theorem exhaustive (z : ℂ) :
    Q.localDet n t (Int.castRingHom ℂ) z = 0 ↔ ∃ i, z = r i := by
  simp only [← eval_localDet, ← Polynomial.eval_map, h.factor, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero]

theorem separable : ((Q.levelPolynomial n t).map (Int.castRingHom ℂ)).Separable := by
  rw [h.factor]
  refine Polynomial.separable_prod ?_ (fun _ ↦ Polynomial.separable_X_sub_C)
  intro i j hij
  exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h.injective.ne hij)))

theorem expansion (v : Fin (n + 2) → ℂ) :
    ∑ i, (Q.dualState n t (r i) ⬝ᵥ v) • Q.stateVector n t (r i) = v := by
  have he : Q.synthesis n t r *ᵥ Q.analysis n t r *ᵥ v = v := by
    rw [mulVec_mulVec, h.right, one_mulVec]
  refine Eq.trans ?_ he
  funext j
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Reconstruction in the original Fock space from the computed amplitudes. -/
theorem physical (v : Fin (n + 2) → ℂ) :
    ∑ i, (Q.dualState n t (r i) ⬝ᵥ v) • Q.spectralState s n t (r i) = Q.decode s n t v := by
  simpa only [map_sum, map_smul, decode_state] using congrArg (Q.decode s n t) (h.expansion v)

end IsListing

end LGT.SU3Vertex.LoopChart.LoopChain

end
