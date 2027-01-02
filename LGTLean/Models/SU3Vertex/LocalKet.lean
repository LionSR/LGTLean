/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GaugeVectors
import LGTLean.Models.SU3Vertex.SeventhSpectrum
import LGTLean.Models.SU3Vertex.CasimirGap
import LGTLean.Net.Krylov.NormalizedKernel

/-!
# Individual states from the boundary matrix

Use one normal system of order at most four, with a normalization
row fixed by the two sums of loop counts, at every positive root.
The eigenstate of arXiv:2407.19181v2, Eq. (67), is returned in
the signed loop expansion. Its overall scale is set by an endpoint,
so this procedure does not require inner products.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band
open scoped ComplexOrder

theorem pencil_zero {r : ℝ} (hr : 0 < r) (v : Fin (n + 1) → ℂ)
    (he : Q.pencil n t r *ᵥ v = 0) (hv : Q.observation n v = 0) : v = 0 := by
  rw [Q.pencil_restore] at he
  have h := Q.sample_zero n t (perronFor _) hr (v := Q.restore n v)
    (by rwa [Q.map_product]) (by rw [restore, show v (Q.sampleEnd n) = 0 from hv, zero_div])
  rw [← Q.encode_restore n v, h, map_zero]

/-- Signed short-chain coefficients in the integer gauge.
The endpoint of smaller residual sum has value one. -/
def boundaryVector (r : ℝ) : Fin (n + 1) → ℂ :=
  normalized (splitLength (n + 1) 4) (Q.pencil n t r) (fun _ _ ↦ -1) (Q.observation n)

theorem boundaryVector_spec {r : ℝ} (hr : 0 < r)
    (hr' : Q.localDet n t (Int.castRingHom ℂ) r = 0) :
    Q.pencil n t r *ᵥ Q.boundaryVector n t r = 0 ∧
      Q.boundaryVector n t r (Q.sampleEnd n) = 1 :=
  (Q.pencil_band n t r).normalized_spec (splitLength _ 4) (Q.pencil_zero n t hr)
    ((Q.pencil_singular n t (Complex.ofReal_ne_zero.mpr hr.ne')).mp hr')

/-- The eigenket obtained from a positive scaled root of the local determinant. -/
def localKet (r : ℝ) := Q.lift s n t (Q.restore n (Q.boundaryVector n t r))

/-- **Reconstruction of the entire level from a single root.** No
rank test, inner product or spectral data at other levels are needed. -/
theorem localKet_spec {r : ℝ} (hr : 0 < r)
    (hr' : Q.localDet n t (Int.castRingHom ℂ) r = 0) :
    Q.localKet s n t r ≠ 0 ∧
      sector (Q.weight (n + 1) t s) ⊓
        Module.End.eigenspace seventhCasimir ((r / Q.totalScale n t : ℝ) : ℂ) =
      Submodule.span ℂ {Q.localKet s n t r} := by
  obtain ⟨he, hh⟩ := Q.boundaryVector_spec n t hr hr'
  have hn : Q.localKet s n t r ≠ 0 := by
    intro hz
    have ha := Q.lift_injective s n t (hz.trans (map_zero _).symm)
    rw [← Q.encode_restore n (Q.boundaryVector n t r), ha, map_zero] at hh
    exact zero_ne_one hh
  refine ⟨hn, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨Q.lift_mem _ _ _ _, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [localKet, Q.scaled_eigen_iff, mul_div_cancel₀ _ (Q.totalScale_pos n t).ne', Q.map_product]
    exact (Q.pencil_restore n t _ _).mp he
  · rw [finrank_span_singleton hn]
    exact finrank_sector_inf_seventh_eigenspace_le_one _ _

end LGT.SU3Vertex.LoopChart.LoopChain

end
