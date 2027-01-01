/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveOrder
import LGTLean.Examples.AbelianLocalOperators
import LGTLean.Net.SpectralFlow.MatrixElements
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Local matrices in the original configuration coordinates

The operation `AbelianPotts.localOperator` is the placement of a local matrix in the
link net. Its operator norm is controlled without writing the matrix in a basis of
products of characters and translations.
-/

open Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {R : Finset (TorusLink L L)} {g M η : ℝ} {k : ℕ}
  {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}

/-- The original action is exactly multiplication by the placed matrix. -/
theorem place_mulVec_eq_localOperator (A : Matrix (R → G) (R → G) ℂ)
    (f : (TorusLink L L → G) → ℂ) :
    place (X := fun _ ↦ G) R A *ᵥ f = localOperator R A f := by
  funext x
  rw [place_mulVec_apply]
  rfl

/-- **Almost exponential local order for arbitrary local matrices.** The norm on the
right is the spectral norm of the small input matrix. -/
theorem HasUniformCodeBounds.localOperator
    (h : HasUniformCodeBounds (Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (ψ i))) g M)
    (ho : ∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0)
    (hη : 0 < η) (hη' : η ≤ 1) (hL : 8 ≤ η * L) (v : ZMod L × ZMod L)
    (hk : (k : ℝ) + η * L ≤ L)
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    (A : Matrix (R → G) (R → G) ℂ) :
    ∃ m : ℂ, ∀ i j,
      ‖dot (ψ i) (AbelianPotts.localOperator R A (ψ j)) - if i = j then m else 0‖ ≤
        regionCost (g / 4) M η * Real.exp (-(regionRate (g / 4) M η * nearLinear L)) * ‖A‖ := by
  have h1 := h.macroscopic hη hη' hL v hk hR
    (place_mem_supportedOperators (X := fun _ ↦ G) (D := R) A)
  have h2 := h1.mono (mul_le_mul_of_nonneg_left (norm_place_le (X := fun _ ↦ G) (D := R) A)
    (mul_nonneg (regionCost_pos ..).le (Real.exp_pos _).le))
  obtain ⟨m, hm⟩ := h2.coordinates ho
  refine ⟨m, fun i j ↦ ?_⟩
  have h3 := hm i j
  rw [place_mulVec_eq_localOperator] at h3
  exact h3

end LGT.AbelianFields

end
