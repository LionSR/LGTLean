/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.CouplingPhase
import LGTLean.Reduction.SectorPerturbation
import LGTLean.Reduction.SilentBand

/-!
# The gap of the ground state below an isolated band

The ground state below an isolated band (`LGT.PatternGap.IsIsolatedBand`) is a ground state of the
subspace with a gap (`LGT.FluxTail.IsSectorGroundState`): the distance to the lowest energy of the
band, or to the other energies if this is smaller.
-/

open LGT.FluxTail
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.PatternGap

variable {X I : Type*} [Fintype I] {m : ℕ} {F : Submodule ℂ ℓ²(X, ℂ)} [F.HasOrthogonalProjection]
  {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)} {E : Fin (m + 1) → ℝ}
  {Φ : I → ℓ²(X, ℂ)} {t : Matrix I I ℂ} {γ : ℝ}

/-- **The ground state below an isolated band has a gap** `g` on the subspace, if the energies of
the band and all energies above it are at least `E_0 + g`. -/
theorem IsIsolatedBand.isSectorGroundState (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (hT : IsSelfAdjoint T) {g : ℝ} (hγ : E 0 + g ≤ γ) (hE : ∀ k, k ≠ 0 → E 0 + g ≤ E k) :
    IsSectorGroundState F.starProjection d T (Ψ 0) (E 0) g where
  apply_eq := Submodule.starProjection_eq_self_iff.2 (h.mem 0)
  norm_eq_one := h.orthonormal.1 0
  eigen := h.eigen 0
  gap w z hw hw₀ hz := by
    refine le_inner_of_orthogonal_low hT h.mem h.orthonormal h.eigen
      (fun v hv z hz ho ↦ (mul_le_mul_of_nonneg_right hγ (sq_nonneg _)).trans (h.gap v hv ho z hz))
      (Submodule.starProjection_eq_self_iff.1 hw) (fun k hk ↦ ?_) hz
    by_cases hk₀ : k = 0
    · rw [hk₀]
      exact hw₀
    · exact absurd hk (hE k hk₀).not_gt

end LGT.PatternGap

end
