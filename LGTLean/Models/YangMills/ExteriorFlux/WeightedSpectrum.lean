/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Electric
import LGTLean.Models.YangMills.ExteriorFlux.Weighted

/-!
# Weighted electric eigenvalues with static sources

In the orientation of arXiv:1409.3085v2, lines 356–362, a nonzero
Peter–Weyl coefficient in a physical electric eigenstate has both
the prescribed energy and the central flux fixed by the sources.
-/

open MeasureTheory
open Matrix ManyBody LGT.CompactGroup
open scoped TensorProduct

noncomputable section

universe u

namespace LGT.RepFunctions

open YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
  {Λ : Lattice V E} {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {z : G}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type u}
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {ι : Type u} {d : ι → Type u} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {q : ι → ZMod N}
  {α : Type*} [Fintype α] {T : α → lieAlgebra D} {C : ι → ℝ} {Q : V → ZMod N}
  {A : ZMod N → ι} {w : E → ℝ}
  {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

/-- Both constraints hold for every nonzero coefficient separately. -/
theorem divergence_and_energy_of_eigenvalue
    (hb : IsIrrepBasis R b) (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i)
    (hz : z ∈ Subgroup.center G) (hq : ∀ J, R.rep J z = (fluxPhase (q J) : ℂ) • 1)
    (hQ : ∀ v i, ((matter v).charge z : Module.End ℂ (MM v)) (bM v i) =
      (fluxPhase (-Q v) : ℂ) • bM v i)
    (hψ : ψ ∈ (system Λ matter).physical)
    {lam : ℂ}
    (hE : (system Λ matter).electric (fun e ↦ (w e : ℂ) • casimir T) ψ = lam • ψ)
    {p : (∀ v, κM v) × (E → Σ J, d J × d J)}
    (hp : (productBasis bM fun _ : E ↦ b).repr ψ p ≠ 0) :
    Λ.divergence (fun e ↦ q (p.2 e).1) = Q ∧
      lam = ((∑ e, w e * C (p.2 e).1 : ℝ) : ℂ) := by
  have hd := divergence_irrep_of_physical (ρ := fun v _ ↦ -Q v) hb hz hq hQ hψ
    (m := p.1) (j := p.2) hp
  simp only [neg_neg] at hd
  have he := repr_apply_of_eigenbasis _
    (electric_link_productBasis bM Λ matter (ev := fun i ↦ C i.1) hC w) ψ p
  rw [hE, map_smul, Finsupp.smul_apply, smul_eq_mul] at he
  exact ⟨hd, mul_right_cancel₀ hp he⟩

end LGT.RepFunctions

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

/-- Every physical eigenvalue is real and is at least the central
transport cost. The weights may vanish on some of the links. -/
theorem centralMinimum_le_eigenvalue
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {Q : V → ZMod N}
    (hT : IsColourBasis T) (hz : D₀ z = rootN N • 1)
    (hQ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m =
      (fluxPhase (-Q v) : ℂ) • m)
    (hψ : ψ ∈ (system Λ matter).physical) (hne : ψ ≠ 0)
    {lam : ℂ}
    (hE : (system Λ matter).electric (fun e ↦ (w e : ℂ) • casimir T) ψ = lam • ψ) :
    ∃ t : ℝ, lam = t ∧ centralMinimum Λ w Q ≤ t := by
  let _ : MeasurableSpace G₀ := borel _
  have : BorelSpace G₀ := ⟨rfl⟩
  let μ : Measure G₀ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hb := isIrrepBasis_repBasis μ continuous_specialUnitaryHom R₀
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R₀ hT
  obtain ⟨q, A, ha, hq⟩ := exists_flux_minimum hz hb hT hC
  let b := repBasis μ continuous_specialUnitaryHom R₀
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective
  let B := productBasis bM fun _ : E ↦ b
  obtain ⟨p, hp⟩ : ∃ p, B.repr ψ p ≠ 0 := by
    by_contra! h
    exact hne (B.repr.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨hd, he⟩ := divergence_and_energy_of_eigenvalue (Q := Q) (bM := bM)
    hb hC (mem_center_of_eq_rootN hz) hq (fun v i ↦ hQ v (bM v i)) hψ hE hp
  exact ⟨_, he, ha.centralMinimum_le_sum hd hw⟩

end LGT.RepFunctions
