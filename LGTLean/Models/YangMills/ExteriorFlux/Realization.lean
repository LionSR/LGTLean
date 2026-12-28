/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.Exterior
import LGTLean.Models.YangMills.RepresentationLabels

/-!
# Realization on the full SU(N) link

The compact dual is the one in LGTLean. This theorem instantiates the
energy inequalities for the full, untruncated link, including the colour
basis, centre generator and all the minimizing representation spaces.
See arXiv:1409.3085v2, lines 76–112, for the convention and
arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59), for the Casimir.
The hypothesis of Casimir scaling for physical string tensions is
independent of this electric minimization problem.
-/

open Matrix MeasureTheory LGT.CompactGroup LGT.YangMills

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ}

local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "D₀" => specialUnitaryHom (Fin N)
local notation "R₀" => dualFamily G₀

/-- All the conclusions use one common Peter–Weyl basis and one common
assignment of characters. No choice of a representation cutoff, no prior
enumeration of the irreducibles and no spectral assumption are required. -/
theorem exists_complete_flux_spectrum (hN : 2 ≤ N) :
    ∃ (m : ℕ) (T : Fin m → lieAlgebra D₀)
      (b : Module.Basis (Σ J : Dual G₀, Fin J.out.1 × Fin J.out.1) ℂ (Space D₀))
      (C : Dual G₀ → ℝ) (z : G₀) (q : Dual G₀ → ZMod N) (A : ZMod N → Dual G₀),
      (∀ a, (T a).val.IsHermitian) ∧ IsColourBasis T ∧ IsIrrepBasis R₀ b ∧
      (∀ i, casimir T (b i) = (C i.1 : ℂ) • b i) ∧
      D₀ z = rootN N • 1 ∧ (∀ J, (R₀).rep J z = (fluxPhase (q J) : ℂ) • 1) ∧
      IsFluxMinimum C q A ∧
      ∀ x, (A x).out.1 = N.choose x.val ∧
        Nonempty ((mulVecRepresentation (exteriorHom N x.val)).Equiv
          (mulVecRepresentation ((R₀).rep (A x)))) := by
  let _ : MeasurableSpace G₀ := borel _
  have : BorelSpace G₀ := ⟨rfl⟩
  have : NeZero N := ⟨by omega⟩
  let μ : Measure G₀ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨m, T, hh, hT⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  have hb := isIrrepBasis_repBasis μ continuous_specialUnitaryHom R₀
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R₀ hT
  obtain ⟨z, hz, _⟩ := exists_centre_rootN (N := N)
  obtain ⟨q, A, ha, hq⟩ := exists_flux_minimum hz hb hT hC
  refine ⟨m, T, _, C, z, q, A, hh, hT, hb, hC, hz, hq, ha, fun x ↦ ?_⟩
  have h : (R₀).rep (A x) z = rootN N ^ x.val • 1 := by rw [hq, ha.right_inv x, fluxPhase_val]
  have hc := card_of_exterior_minimum x.val_lt hz hb hT hC h (ha.minimum x)
  exact ⟨by simpa only [Fintype.card_fin] using hc,
    exterior_equiv_of_minimum x.val_lt hz hb hT hC h (ha.minimum x)⟩

end LGT.RepFunctions

end
