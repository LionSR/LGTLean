/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.CutoffSpectrum
import LGTLean.Models.YangMills.LinkPicture
import LGTLean.Realization.SpinRepresentative
import LGTLean.Realization.UnitaryLinkHaar

/-!
# `SU(2)` lattice gauge theory in the spin basis and on the functions of the gauge field

The Kogut–Susskind Hamiltonian of `SU(2)` is studied in this library in two forms: in the spin basis
`|j m m'⟩`, `H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)`
(`LGT.SU2Lattice.Untruncated.gaugeHamiltonian`), and, as the case `G = SU(2)` of the Yang–Mills
Hamiltonian of a compact group, on the functions of the gauge field in `L²(SU(2)^E)`. The Peter–Weyl
map `|j m m'⟩ ↦ √(2j + 1) D^j_{mm'}` on every link identifies the two, with arbitrary matter on the
sites, for example static charges:

* `LGT.SU2Lattice.Untruncated.peterWeyl_gaugeHamiltonian` — it carries one Hamiltonian into the
  other;
* `LGT.SU2Lattice.Untruncated.minMaxValue_physical_eq` — the min–max values on the gauge-invariant
  states agree;
* `LGT.SU2Lattice.Untruncated.exists_unitary_physicalSpinOperator` — the self-adjoint Hamiltonians
  on the gauge-invariant states are unitarily equivalent.

So the theorems on the strong coupling expansion and on the spin cutoff in the spin basis
(`LGTLean/Models/SU2Lattice/CutoffSpectrum.lean`) and those for every compact group
(`LGTLean/Models/YangMills/CutoffStrongCoupling.lean`) are about the same operator.

Sources: arXiv:1409.3085v2, lines 92–110 and 694–697; arXiv:1511.08426, lines 188–193.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter (RepFunctions.specialUnitaryHom (Fin 2)) (Module.End ℂ (MM v)))
  {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → RepFunctions.lieAlgebra (RepFunctions.specialUnitaryHom (Fin 2))}
  (hT : RepFunctions.IsColourBasis T)

omit [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] [DecidableEq V] [Fintype V] in
theorem map_refl_basis [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) :
    (fun v ↦ (bM v).map (LinearEquiv.refl ℂ (MM v))) = bM :=
  funext fun v ↦ Module.Basis.eq_of_apply_eq fun i ↦ by simp

variable (E MM) in
/-- **The Peter–Weyl map** `|j m m'⟩ ↦ √(2j + 1) D^j_{mm'}` on every link of the lattice. -/
abbrev peterWeyl :=
  tensorCongr (fun v ↦ LinearEquiv.refl ℂ (MM v)) fun _ : E ↦ spinFunctionEquiv

variable (Λ T) in
/-- The Kogut–Susskind Hamiltonian of `SU(2)` on the functions of the gauge field: the Yang–Mills
Hamiltonian with the couplings `g²/2` and `β`. -/
abbrev functionHamiltonian :=
  YangMills.couplingHamiltonian Λ matter T (fun _ ↦ g2 / 2) (fun _ : P ↦ (β : ℂ)) plaq

/-- The Hamiltonian in the spin basis, as the Hamiltonian of a link with the electric energy
`j (j + 1)`. -/
theorem gaugeHamiltonian_eq_pictureHamiltonian :
    gaugeHamiltonian spinCoupling Λ plaq g2 β matter =
      YangMills.pictureHamiltonian spinCoupling.gaugeLink
        (RepBasis.electric fun k : ℕ ↦ (k : ℂ) / 2 * ((k : ℂ) / 2 + 1)) Λ matter
        (fun _ ↦ g2 / 2) (fun _ : P ↦ (β : ℂ)) plaq := by
  have h : RepBasis.electric (d := fun k : ℕ ↦ Fin (k + 1)) (casimir (g2 : ℂ)) =
      ((g2 / 2 : ℝ) : ℂ) •
        RepBasis.electric fun k : ℕ ↦ (k : ℂ) / 2 * ((k : ℂ) / 2 + 1) := by
    refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
    rw [LinearMap.smul_apply, DFinsupp.smul_apply, RepBasis.electric_apply,
      RepBasis.electric_apply, smul_smul]
    congr 1
    simp [casimir]
  rw [gaugeHamiltonian_eq, YangMills.pictureHamiltonian, YangMills.pictureElectric,
    YangMills.pictureMagnetic, h]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_add, Complex.star_def, Complex.conj_ofReal]

include hT

/-- **The Peter–Weyl map carries the Hamiltonian of the spin basis into that of the functions of the
gauge field.** -/
theorem peterWeyl_gaugeHamiltonian
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :
    peterWeyl E MM (gaugeHamiltonian spinCoupling Λ plaq g2 β matter ψ) =
      functionHamiltonian Λ plaq g2 β matter T (peterWeyl E MM ψ) := by
  rw [gaugeHamiltonian_eq_pictureHamiltonian]
  exact YangMills.tensorCongr_pictureHamiltonian isEquiv_spinFunctionEquiv
    (casimir_spinFunctionEquiv hT) ψ

attribute [local instance high] Subtype.instMeasurableSpace

variable [∀ v, Fintype (κM v)] (μ : Measure SU2) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **The eigenvalues of the `SU(2)` theory on the gauge-invariant states are the same in the spin
basis and on the functions of the gauge field**, with any matter, for example static charges. -/
theorem minMaxValue_physical_eq (k : ℕ) :
    YangMills.minMaxValue bM μ (functionHamiltonian Λ plaq g2 β matter T)
        (YangMills.system Λ matter).physical k =
      minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis)
        (gaugeHamiltonian spinCoupling Λ plaq g2 β matter)
        (spinStates det_specialUnitaryHom Λ matter) k := by
  have h := YangMills.minMaxValue_physical_picture (z := fun v ↦ LinearEquiv.refl ℂ (MM v))
    (Λ := Λ) (matter := matter) (matter' := matter) (bM := bM) (a := fun _ ↦ g2 / 2)
    (β := fun _ : P ↦ (β : ℂ)) (plaq := plaq) isEquiv_spinFunctionEquiv
    (casimir_spinFunctionEquiv hT) (fun _ _ _ ↦ rfl)
    (haarInner_spinFunctionEquiv μ RepFunctions.continuous_specialUnitaryHom
      RepFunctions.specialUnitaryHom_mem) k
  rw [map_refl_basis, ← gaugeHamiltonian_eq_pictureHamiltonian] at h
  exact h

/-- **The self-adjoint Hamiltonians of `SU(2)` lattice gauge theory in the two pictures are
unitarily equivalent** on the gauge-invariant states, at every coupling `g² > 0` and with any
matter that does not enter the Hamiltonian, for example static charges: a unitary map from the
Hilbert space of the spin basis onto the closure of the gauge-invariant states in
`L²(SU(2)^E; ℂ^m)` extends the Peter–Weyl map and carries
`LGT.SU2Lattice.Untruncated.physicalSpinOperator` into the closed Yang–Mills Hamiltonian. -/
theorem exists_unitary_physicalSpinOperator [μ.IsOpenPosMeasure] (hg : 0 < g2) :
    ∃ (hmem : ∀ ψ ∈ spinStates det_specialUnitaryHom Λ matter,
        peterWeyl E MM ψ ∈ (YangMills.system Λ matter).physical)
      (hL : ∀ ψ ∈ (YangMills.system Λ matter).physical,
        functionHamiltonian Λ plaq g2 β matter T ψ ∈ (YangMills.system Λ matter).physical)
      (W : L2Closure (productBasis bM fun _ : E ↦ linkBasis)
          (spinStates det_specialUnitaryHom Λ matter) ≃ₗᵢ[ℂ]
        YangMills.StateSpace bM μ RepFunctions.continuous_specialUnitaryHom
          (YangMills.system Λ matter).physical),
      (∀ x : spinStates det_specialUnitaryHom Λ matter, W (toL2Closure _ _ x) =
        YangMills.toStateSpace bM μ _ _ ⟨peterWeyl E MM x, hmem x x.property⟩) ∧
      ∀ u v, (W u, W v) ∈ (YangMills.closedOperator bM μ _
          (functionHamiltonian Λ plaq g2 β matter T) hL).graph ↔
        (u, v) ∈ (physicalSpinOperator det_specialUnitaryHom plaq g2 β matter bM).graph := by
  have hphys : (spinStates det_specialUnitaryHom Λ matter).map (peterWeyl E MM).toLinearMap =
      (YangMills.system Λ matter).physical :=
    map_tensorCongr_physical (fun _ ↦ isEquiv_spinFunctionEquiv) fun _ _ _ ↦ rfl
  have hmem : ∀ ψ, peterWeyl E MM ψ ∈ (YangMills.system Λ matter).physical →
      ψ ∈ spinStates det_specialUnitaryHom Λ matter := fun ψ h ↦ by
    rw [← hphys] at h
    obtain ⟨φ, hφ, h⟩ := h
    exact (peterWeyl E MM).injective h ▸ hφ
  have hmem' : ∀ ψ ∈ spinStates det_specialUnitaryHom Λ matter,
      peterWeyl E MM ψ ∈ (YangMills.system Λ matter).physical := fun ψ h ↦
    hphys ▸ Submodule.mem_map_of_mem h
  have h := YangMills.exists_unitary_picture_of_map_eq (z := fun v ↦ LinearEquiv.refl ℂ (MM v))
    (Λ := Λ) (matter := matter) (matter' := matter) (bM := bM) (a := fun _ ↦ g2 / 2)
    (β := fun _ : P ↦ (β : ℂ)) (plaq := plaq) isEquiv_spinFunctionEquiv hT
    (casimir_spinFunctionEquiv hT)
    (haarInner_spinFunctionEquiv μ RepFunctions.continuous_specialUnitaryHom
      RepFunctions.specialUnitaryHom_mem)
    (fun _ ↦ half_pos hg) hphys hmem'
    (fun ψ hψ ↦ hmem _ (by
      rw [peterWeyl, YangMills.tensorCongr_pictureElectric (matter' := matter)
        (casimir_spinFunctionEquiv hT)]
      exact YangMills.electric_mem_physical matter hT _ (hmem' ψ hψ)))
    (fun ψ hψ ↦ hmem _ (by
      rw [peterWeyl, YangMills.tensorCongr_pictureMagnetic (matter' := matter)
        isEquiv_spinFunctionEquiv]
      exact YangMills.magnetic_mem_physical matter _ _ (hmem' ψ hψ)))
  rw [map_refl_basis] at h
  obtain ⟨hL, hL', W, hW, h⟩ := h
  refine ⟨hmem', hL', W, hW, fun u v ↦ (h u v).trans ?_⟩
  unfold physicalSpinOperator
  simp only [gaugeHamiltonian_eq_pictureHamiltonian]

end Untruncated

end SU2Lattice

end LGT

end
