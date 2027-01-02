/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Inverse
import QICLean.Spectral.Radius.NonnegativeSpectralRadius

/-!
# Perron input for products of inverse-positive matrices

This is the only import of the fixed point theory in this argument.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

/-- The real form needed for inverse positivity. -/
theorem perronFor (ι : Type*) [Fintype ι] [Nonempty ι] : PerronFor ι := by
  classical
  intro M hM
  obtain ⟨v, hv, hv₀, hv'⟩ := exists_nonneg_mulVec_eq_spectralRadius_smul hM
  refine ⟨_, v, hv, hv₀, hv', ?_, fun h h' w hw ↦
    exists_eq_smul_of_pos_of_mulVec_eq h h' hv' hw⟩
  intro r w hw hw'
  obtain ⟨z, -, hz, he⟩ := exists_mem_spectrum_spectralRadius_eq (M.map ((↑) : ℝ → ℂ))
  rw [he, ENNReal.toReal_ofReal (norm_nonneg _)]
  have h := hz _ (ofReal_mem_spectrum_of_mulVec_eq hw hw')
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

end ManyBody.InversePositive

end
