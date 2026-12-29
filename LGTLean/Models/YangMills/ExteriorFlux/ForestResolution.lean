/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.ForestIndex
import LGTLean.Models.YangMills.ExteriorFlux.WeightedSpectrum
import LGTLean.Models.YangMills.SupportComponents
import LGTLean.Realization.SpecialUnitaryGap

/-!
# Forest decomposition of a physical electric band

The link energies resolve the low spectrum for arbitrary static
sources with fixed centre character. Each summand is determined by
a forest of central flux. Some summands may vanish when the sources
cannot couple to the prescribed representations.

This extends the electric flux lines of arXiv:1503.02312v2, lines
1127–1157. The result concerns the algebraic physical space of
`SU(N)` without a magnetic term.
-/

open MeasureTheory ManyBody LGT.CompactGroup
open Matrix LGT.QubitEmbedding LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [DecidableEq E]
  {Λ : Lattice V E} {Q : V → ZMod N} {w : E → ℝ} {I : Set ℝ}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ

variable [Fintype V] [Fintype E]

local notation "R₀" => dualFamily G₀

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type}
  {matter : ∀ v, Matter (specialUnitaryHom (Fin N)) (Module.End ℂ (MM v))}
  {z : specialUnitaryGroup (Fin N) ℂ}
  {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom (Fin N)))}

/-- The physical joint eigenspace with the link energies of a central flow. -/
def fluxSector (Λ : Lattice V E) (matter : ∀ v, Matter D₀ (Module.End ℂ (MM v)))
    (T : α → lieAlgebra D₀) (l : E → ZMod N) :=
  (system Λ matter).physical ⊓
    linkEigenspace Λ matter (casimir T) (fun e ↦ (fluxCost (l e) : ℂ))

variable (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
include bM

/-- Only links with nonzero flux enter the wave function. -/
theorem dependsOnLinks_fluxSector (hT : IsColourBasis T) {l : E → ZMod N}
    (hψ : ψ ∈ fluxSector Λ matter T l) :
    DependsOnLinks (Finset.univ.filter fun e ↦ l e ≠ 0) ψ := by
  let _ : MeasurableSpace G₀ := borel _
  have : BorelSpace G₀ := ⟨rfl⟩
  let μ : Measure G₀ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R₀ hT
  obtain ⟨c, _, hc⟩ := exists_hasLinkGap_specialUnitary hT
  rw [← support_fluxCost]
  exact dependsOnLinks_of_mem_linkEigenspace bM hc
    (ev := fun k : Σ J : Dual G₀, Fin J.out.1 × Fin J.out.1 ↦ C k.1) hC
    (ξ := fun e ↦ fluxCost (l e)) hψ.2

/-- At fixed sources the sum of the forest sectors is direct. -/
theorem iSupIndep_fluxSector (Λ : Lattice V E)
    (matter : ∀ v, Matter D₀ (Module.End ℂ (MM v))) (hT : IsColourBasis T)
    (w : E → ℝ) (Q : V → ZMod N) (I : Set ℝ) :
    iSupIndep (fun l : electricForests Λ w Q I ↦ fluxSector Λ matter T l.val) := by
  let _ : MeasurableSpace G₀ := borel _
  have : BorelSpace G₀ := ⟨rfl⟩
  let μ : Measure G₀ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R₀ hT
  exact iSupIndep_of_linkEigenspace bM
    (ev := fun k : Σ J : Dual G₀, Fin J.out.1 × Fin J.out.1 ↦ C k.1) hC
    electricForests_cost_injective (Λ := Λ) (matter := matter) (fun _ ↦ inf_le_right)

/-- Below the cost of deleting one link, all low electric levels,
including their multiplicities, are obtained by summing the joint
eigenspaces indexed by the forests in the specified window. -/
theorem electricBand_eq_iSup_fluxSector
    (hN : 2 ≤ N) (hT : IsColourBasis T) (hz : D₀ z = rootN N • 1)
    (hQ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m =
      (fluxPhase (-Q v) : ℂ) • m)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ e, δ ≤ w e)
    (hI : ∀ t ∈ I, t < centralMinimum Λ w Q + linkPrice N * δ) :
    electricBand Λ matter T w I =
      ⨆ l : electricForests Λ w Q I, fluxSector Λ matter T l.val := by
  refine le_antisymm ?_ ?_
  · let _ : MeasurableSpace G₀ := borel _
    have : BorelSpace G₀ := ⟨rfl⟩
    let μ : Measure G₀ := Measure.haarMeasure ⊤
    have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
    have hb := isIrrepBasis_repBasis μ continuous_specialUnitaryHom R₀
      specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective
    obtain ⟨C, hC⟩ := exists_casimir_repBasis μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R₀ hT
    obtain ⟨q, A, hmin, hq⟩ := exists_flux_minimum hz hb hT hC
    refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    intro ψ hψ
    have hE := Module.End.mem_eigenspace_iff.mp hψ.2
    refine mem_of_forall_linkEnergies bM hT
      (ev := fun k : Σ J : Dual G₀, Fin J.out.1 × Fin J.out.1 ↦ C k.1) hC hψ.1 ?_
    intro p hp φ hφ hL
    obtain ⟨hd, he⟩ := divergence_and_energy_of_eigenvalue (Q := Q) (bM := bM)
      hb hC (mem_center_of_eq_rootN hz) hq (fun v i ↦ hQ v (bM v i)) hψ.1 hE hp
    rw [Complex.ofReal_inj] at he
    obtain ⟨hA, hF⟩ := hmin.forest_of_weighted_lt hN hδ hw hd (he ▸ hI t ht)
    let l := fun e ↦ q (p.2 e).1
    have hc (e) : C (p.2 e).1 = fluxCost (l e) := by
      exact (congrArg C (hA e)).trans (hmin.minimum _)
    simp only [hc] at he hL
    have hs : (Finset.univ.filter fun e ↦ C (p.2 e).1 ≠ 0) =
        Finset.univ.filter fun e ↦ l e ≠ 0 := by
      rw [← support_fluxCost]
      exact Finset.filter_congr fun e _ ↦ by rw [hc]
    rw [hs] at hF
    exact Submodule.mem_iSup_of_mem (⟨l, hd, hF, he ▸ ht⟩ : electricForests Λ w Q I) ⟨hφ, hL⟩
  refine iSup_le fun l ↦ ?_
  intro ψ hψ
  refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem l.property.2.2
    ⟨hψ.1, Module.End.mem_eigenspace_iff.mpr ?_⟩)
  rw [electric_of_mem_linkEigenspace hψ.2]
  push_cast
  rfl

end LGT.YangMills
