/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralResolution

/-!
# Expectation values and transition strengths in loop coordinates

An adjoint pair of transitions may connect two different sectors.
The product of the two computed amplitudes cancels both endpoint
normalizations and yields the physical squared matrix element between
unit vectors. No ratio of Gram determinants is needed.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

variable {z : ℂ}

/-- An observable in the chosen basis needs only its action on the
particular eigenvector. -/
theorem expectation (h : Q.localDet n t (Int.castRingHom ℂ) z = 0) (A : Module.End ℂ Fock)
    (v : Fin (n + 2) → ℂ)
    (hv : Q.decode s n t v = A (Q.spectralState s n t z)) :
    Q.dualState n t z ⬝ᵥ v =
      ⟪Q.spectralState s n t z, A (Q.spectralState s n t z)⟫_ℂ /
        (‖Q.spectralState s n t z‖ : ℂ) ^ 2 := by
  rw [Q.dualState_spec s _ _ h, hv, inner_self_eq_norm_sq_to_K]
  rfl

variable (R : LoopChain) (b : Bool) (m u : ℕ) {w : ℂ}

/-- **Normalized transition strength**, allowing two different sectors.
Here `x` represents the image of the second state in the first sector,
and `y` the image in the other direction under the adjoint action. Only
the corresponding matrix-element identity is required. -/
theorem transition (hz : Q.localDet n t (Int.castRingHom ℂ) z = 0)
    (hw : R.localDet m u (Int.castRingHom ℂ) w = 0)
    (x : Fin (n + 2) → ℂ) (y : Fin (m + 2) → ℂ)
    (hadj : ⟪Q.spectralState s n t z, Q.decode s n t x⟫_ℂ =
      ⟪R.decode b m u y, R.spectralState b m u w⟫_ℂ) :
    (Q.dualState n t z ⬝ᵥ x) * (R.dualState m u w ⬝ᵥ y) =
      (‖⟪Q.spectralState s n t z, Q.decode s n t x⟫_ℂ‖ : ℂ) ^ 2 /
        ((‖Q.spectralState s n t z‖ : ℂ) ^ 2 * (‖R.spectralState b m u w‖ : ℂ) ^ 2) := by
  rw [Q.dualState_spec s _ _ hz, R.dualState_spec b _ _ hw, div_mul_div_comm,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    ← inner_conj_symm (R.spectralState b m u w) (R.decode b m u y), ← hadj, Complex.mul_conj']
  rfl

/-- The change of basis never needs its full inverse stored. To apply
a spectral multiplier one can sum a rank-one term per root. -/
def spectralSum (r : Fin (n + 2) → ℂ) (f : ℂ → ℂ) (v : Fin (n + 2) → ℂ) :=
  ∑ i, (f (r i) * (Q.dualState n t (r i) ⬝ᵥ v)) • Q.stateVector n t (r i)

namespace IsListing

variable {Q n t} {r : Fin (n + 2) → ℂ} (h : Q.IsListing n t r)
theorem spectralSum_apply (f : ℂ → ℂ) (v : Fin (n + 2) → ℂ) :
    Q.spectralSum n t r f v =
      Q.synthesis n t r *ᵥ Matrix.diagonal (f ∘ r) *ᵥ Q.analysis n t r *ᵥ v := by
  funext j
  rw [spectralSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  exact mul_comm _ _

include h

theorem spectralSum_one (v : Fin (n + 2) → ℂ) :
    Q.spectralSum n t r (fun _ ↦ 1) v = v := by
  simpa only [spectralSum, one_mul] using h.expansion v

theorem spectralSum_mul (f g : ℂ → ℂ) (v : Fin (n + 2) → ℂ) :
    Q.spectralSum n t r f (Q.spectralSum n t r g v) =
      Q.spectralSum n t r (f * g) v := by
  rw [spectralSum_apply, spectralSum_apply, spectralSum_apply,
    mulVec_mulVec _ (Q.analysis n t r) (Q.synthesis n t r), h.left, one_mulVec,
    mulVec_mulVec _ (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  rfl

end IsListing

end LGT.SU3Vertex.LoopChart.LoopChain

end
