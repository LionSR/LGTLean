/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralResolution
import LGTLean.Net.Krylov.CyclicObservation

/-!
# One cyclic row over the integers

The first or last coordinate of the shorter chain, retained
in the full basis, generates a nonsingular observation table.
This is uniform in the determinant power and holds without
computing any roots or testing a determinant.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Krylov

/-- A single cyclic row, including the missing zero level of
arXiv:2407.19181v2, Eq. (67). The end depends only on the counts. -/
theorem cyclic_integer :
    (powerTable (Q.completeMat n t)ᵀ (Q.sampleEnd n).castSucc).det ≠ 0 := by
  obtain ⟨r, hr⟩ := Q.exists_listing n t
  exact cyclic_of_observed (Int.castRingHom ℂ) (v := fun i ↦ Q.stateVector n t (r i))
    hr.injective (fun i ↦ Q.state_eigen n t (hr.root i))
    (fun i ↦ (Q.stateVector_spec n t (hr.root i)).2)

/-- The determinant which generates the full spectrum is square-free
over the rationals. This statement concerns the polynomial after
clearing the two leg denominators. -/
theorem level_separable : ((Q.levelPolynomial n t).map (Int.castRingHom ℚ)).Separable := by
  obtain ⟨_, hr⟩ := Q.exists_listing n t
  rw [← Polynomial.separable_map (Rat.castHom ℂ), Polynomial.map_map]
  exact hr.separable

end LGT.SU3Vertex.LoopChart.LoopChain

end
