/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Electric
import LGTLean.Models.YangMills.ExteriorFlux.Weighted

/-!
# A lower bound of the electric energy with static charges

On a finite lattice with static matter let `ψ` be a gauge-invariant eigenvector of the electric
energy `∑_e w_e E_e²`. Expand it in products of matter states and matrix elements of irreducible
representations `J e` on the links. If a central element `z` of the gauge group acts on `J` by
`e^{2πi q(J)/N}` and on the matter at the vertex `v` by `e^{-2πi Q_v/N}`, then in every nonzero
coefficient

* the residues `q (J e)` have the divergence `Q`, by Gauss' law for `z`, in the orientation of
  arXiv:1409.3085v2, lines 356–362;
* `∑_e w_e C (J e)` is the eigenvalue, where `C J` is the Casimir of `J`.

For `SU(N)` and weights `w ≥ 0` every eigenvalue is therefore real and at least
`centralMinimum Λ w Q`, the least value of `∑_e w_e fluxCost (l e)` over the fluxes `l : E → ℤ/N` of
divergence `Q` (`Forests.lean`), where `fluxCost x` is the least Casimir of a representation of
residue `x`.

## Main results

* `LGT.RepFunctions.divergence_and_energy_of_eigenvalue`: the two properties of the coefficients.
* `LGT.RepFunctions.centralMinimum_le_eigenvalue`: the lower bound.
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

/-- Let `ψ` be a gauge-invariant eigenvector of `∑_e w_e E_e²` with the eigenvalue `λ`, and let a
central element act on the representation `J` by the phase of `q J` and on the matter at `v` by that
of `-Q v`. For every nonzero coefficient of `ψ` in the basis of matter states and matrix elements of
representations `J e`, the residues `q (J e)` have the divergence `Q`, and `λ = ∑_e w_e C (J e)`. -/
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

/-- For `SU(N)`, weights `w ≥ 0` and static matter on which the generator of the centre acts at `v`
by the phase of `-Q v`, every eigenvalue of `∑_e w_e E_e²` on the gauge-invariant vectors is real
and at least `centralMinimum Λ w Q`. -/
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
    specialUnitaryHom_mem specialUnitaryHom_injective
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem specialUnitaryHom_injective R₀ hT
  obtain ⟨q, A, ha, hq⟩ := exists_flux_minimum hz hb hT hC
  let b := repBasis μ continuous_specialUnitaryHom R₀
    specialUnitaryHom_mem specialUnitaryHom_injective
  let B := productBasis bM fun _ : E ↦ b
  obtain ⟨p, hp⟩ : ∃ p, B.repr ψ p ≠ 0 := by
    by_contra! h
    exact hne (B.repr.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨hd, he⟩ := divergence_and_energy_of_eigenvalue (Q := Q) (bM := bM)
    hb hC (mem_center_of_eq_rootN hz) hq (fun v i ↦ hQ v (bM v i)) hψ hE hp
  exact ⟨_, he, ha.centralMinimum_le_sum hd hw⟩

end LGT.RepFunctions
