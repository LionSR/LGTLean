/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Physical
import LGTLean.Models.YangMills.ExteriorFlux.Realization
import LGTLean.Models.YangMills.ElectricGap

/-!
# Static electric energy on the full SU(N) link

In the orientation of arXiv:1409.3085v2, lines 76–112, `Q` is the
negative of the central charge of the matter. At arbitrary nonnegative
link weights the minimum of the finite central problem is a lower bound
in the Haar inner product. For opposite charges the first possible
energy is isolated from above by a distance independent of the graph.

These results concern the electric Hamiltonian on the algebraic physical
space. They refine the fundamental string estimate of arXiv:1503.02312v2,
lines 1127–1157. They give no estimate of the magnetic contribution.
-/

open Matrix MeasureTheory ManyBody LGT.CompactGroup
open scoped TensorProduct

noncomputable section

namespace LGT.RepFunctions

open YangMills LGT.Lattice

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
  {Λ : Lattice V E}

local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "D₀" => specialUnitaryHom (Fin N)
local notation "R₀" => dualFamily G₀

variable {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type}
  {matter : ∀ v, Matter (specialUnitaryHom (Fin N)) (Module.End ℂ (MM v))}
  {z : specialUnitaryGroup (Fin N) ℂ}
  {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom (Fin N)))}

theorem mem_center_of_eq_rootN (hz : D₀ z = rootN N • 1) : z ∈ Subgroup.center G₀ := by
  obtain ⟨z', hz', hcomm⟩ := exists_centre_rootN (N := N)
  rw [specialUnitaryHom_injective (hz.trans hz'.symm)]
  exact Subgroup.mem_center_iff.mpr fun g ↦ (hcomm g).symm

/-- The energy of any physical state is at least the minimum central
transport cost times the squared norm, on any finite lattice and for
any nonnegative electric couplings on the links. -/
theorem centralMinimum_mul_latticeInner_le_electric
    [MeasurableSpace G₀] [BorelSpace G₀] (μ : Measure G₀) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {Q : V → ZMod N}
    (hT : IsColourBasis T) (hz : D₀ z = rootN N • 1)
    (hQ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m =
      (fluxPhase (-Q v) : ℂ) • m)
    (hψ : ψ ∈ (system Λ matter).physical) :
    centralMinimum Λ w Q * (latticeInner bM μ ψ ψ).re ≤
      (latticeInner bM μ ψ
        ((system Λ matter).electric (fun e ↦ (w e : ℂ) • casimir T) ψ)).re := by
  have hb := isIrrepBasis_repBasis μ continuous_specialUnitaryHom R₀
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R₀ hT
  obtain ⟨q, A, ha, hq⟩ := exists_flux_minimum hz hb hT hC
  have hI := latticeInner_eq_basisInner (E := E) bM μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup (haarInner_eq_repBasis μ continuous_specialUnitaryHom
      R₀ specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective)
  rw [hI, hI]
  have h := labelExpectation_le_electric (bM := bM) (Q := Q) (w := w)
    (t := centralMinimum Λ w Q) (f := fun _ ↦ 0) hb hC (mem_center_of_eq_rootN hz)
    hq (fun v i ↦ hQ v (bM v i)) hψ (fun J hJ ↦ by
      rw [add_zero]
      exact ha.centralMinimum_le_sum hJ hw)
  simpa only [labelExpectation, zero_mul, Finset.sum_const_zero, add_zero] using h

/-- For a pair of opposite nonzero centre charges at distance at least
`r`, every physical eigenvalue is real. It either equals the cost of
a string of length `r` or exceeds it by at least the price of an extra
link. This holds for arbitrary static matter with these central charges.
It leaves open whether the first alternative occurs for that matter. -/
theorem electric_pair_dichotomy (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    (hN : 2 ≤ N) {x y : V} {a : ZMod N} (ha₀ : a ≠ 0)
    {r : ℕ} (hr : ∀ p : Λ.Path x y, r ≤ p.length)
    (hT : IsColourBasis T) (hz : D₀ z = rootN N • 1)
    (hQ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m =
      (fluxPhase (-pairCharge x y a v) : ℂ) • m)
    (hψ : ψ ∈ (system Λ matter).physical) (hne : ψ ≠ 0) {g2 : ℝ} (hg : 0 < g2) {lam : ℂ}
    (hE : (system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) ψ = lam • ψ) :
    ∃ t : ℝ, lam = t ∧
      (t = g2 / 2 * (r * fluxCost a) ∨ g2 / 2 * (r * fluxCost a + linkPrice N) ≤ t) := by
  let _ : MeasurableSpace G₀ := borel _
  have : BorelSpace G₀ := ⟨rfl⟩
  let μ : Measure G₀ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hb := isIrrepBasis_repBasis μ continuous_specialUnitaryHom R₀
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R₀ hT
  obtain ⟨q, A, ha, hq⟩ := exists_flux_minimum hz hb hT hC
  obtain ⟨p, hp, he⟩ := exists_eigenvalue_eq Λ matter bM
    (ev := fun i : Σ J : Dual G₀, Fin J.out.1 × Fin J.out.1 ↦ C i.1) hC hne hE
  by_cases hlt : lam.re < g2 / 2 * (r * fluxCost a + linkPrice N)
  · have hh := ha.followsPath_of_eigenvalue (bM := bM) hb hC (mem_center_of_eq_rootN hz)
      hq (fun v i ↦ hQ v (bM v i)) hψ hN ha₀ hr hg hE hlt hp
    exact ⟨_, hh.1, Or.inl rfl⟩
  rw [he, Complex.ofReal_re] at hlt
  exact ⟨_, he, Or.inr (le_of_not_gt hlt)⟩

end LGT.RepFunctions
