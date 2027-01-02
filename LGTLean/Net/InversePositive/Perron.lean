/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Inverse
import QICLean.Spectral.Radius.NonnegativeSpectralRadius

/-!
# The Perron–Frobenius theorem for real matrices

This file proves the statement `PerronFor ι`, for a nonempty finite set `ι`, from the theorem on
nonnegative matrices in QICLean: every nonnegative real matrix `M` has an eigenvalue `ρ` with a
nonzero nonnegative eigenvector `v`, its real eigenvalues have absolute value at most `ρ`, and if
`M` and `v` are strictly positive the eigenspace at `ρ` is spanned by `v`. Results about
inverse-positive matrices take this statement as a hypothesis, so that only this file depends on
its proof.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

/-- The Perron–Frobenius theorem for nonnegative real matrices, in the form `PerronFor ι`. -/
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
