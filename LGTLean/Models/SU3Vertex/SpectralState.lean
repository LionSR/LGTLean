/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.UniversalEndpoint
import LGTLean.Net.Krylov.NormalizedKernel

/-!
# A common algorithm for all seventh-Casimir states

The same small positive normal matrix can be used at every
spectral value, including zero. Its determinant is never zero,
even away from the roots. Only a final overall rescaling would
need a choice of Hilbert space normalization.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band
open scoped ComplexOrder

/-- Boundary system of order at most four with one observation. -/
def system (z : ℂ) :=
  augmented (splitLength (n + 2) 4) (Q.fullPencil n t z) (fun _ _ ↦ -1) (Q.probe n)

theorem system_unit (z : ℂ) : IsUnit ((Q.system n t z)ᴴ * Q.system n t z).det :=
  (Q.fullPencil_band n t z).normal_unit (splitLength _ 4) (Q.fullPencil_detect n t z)

/-- Integer-gauge coefficients obtained by fixing the sample to one. -/
def stateVector (z : ℂ) :=
  normalized (splitLength (n + 2) 4) (Q.fullPencil n t z) (fun _ _ ↦ -1) (Q.probe n)

variable {z : ℂ}

theorem stateVector_spec (h : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    Q.fullPencil n t z *ᵥ Q.stateVector n t z = 0 ∧
      Q.stateVector n t z (Q.sampleEnd n).castSucc = 1 :=
  (Q.fullPencil_band n t z).normalized_spec (splitLength _ 4) (Q.fullPencil_detect n t z)
    ((Q.fullPencil_singular n t z).mp h)

theorem stateVector_unique (v : Fin (n + 2) → ℂ) (hv : Q.fullPencil n t z *ᵥ v = 0) :
    v (Q.sampleEnd n).castSucc • Q.stateVector n t z = v :=
  (Q.fullPencil_band n t z).normalize (splitLength _ 4) (Q.fullPencil_detect n t z) hv

/-- Full state in Fock space, in the endpoint normalization. -/
def spectralState (z : ℂ) :=
  Q.assemble s n t (Q.restore (n + 1) (Q.stateVector n t z))

/-- **Any root yields the physical eigenspace**, including the zero level
of arXiv:2407.19181v2, Eq. (67). There is no simplicity or rank hypothesis. -/
theorem spectralState_spec (h : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    Q.spectralState s n t z ≠ 0 ∧
      sector (Q.weight (n + 1) t s) ⊓
        Module.End.eigenspace seventhCasimir (z / Q.totalScale n t) =
      Submodule.span ℂ {Q.spectralState s n t z} := by
  obtain ⟨he, hh⟩ := Q.stateVector_spec n t h
  have hn : Q.spectralState s n t z ≠ 0 := by
    intro hz
    have ha := Q.assemble_injective s n t (hz.trans (map_zero _).symm)
    rw [← Q.encode_restore (n + 1) (Q.stateVector n t z), ha, map_zero] at hh
    exact zero_ne_one hh
  refine ⟨hn, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨Q.assemble_mem _ _ _ _, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [spectralState, assemble_eigen_iff, ← fullPencil_encode, encode_restore]
    exact he
  · rw [finrank_span_singleton hn]
    exact finrank_sector_inf_seventh_eigenspace_le_one _ _

end LGT.SU3Vertex.LoopChart.LoopChain

end
