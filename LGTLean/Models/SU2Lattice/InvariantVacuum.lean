/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.FluxTail
import LGTLean.Models.SU2Lattice.SpinPicture
import LGTLean.Models.YangMills.InvariantVacuum

/-!
# The least energy of the pure `SU(2)` theory in the spin basis

The least energy of the Kogut–Susskind Hamiltonian of `SU(2)` without matter on all states of the
spin basis is its least energy on the gauge-invariant states, on every finite lattice and at every
coupling (`LGT.SU2Lattice.Untruncated.minMaxValueOn_spinStates_zero_eq_leastEnergy`). In the bounds
of `LGTLean/Models/SU2Lattice/FluxTail.lean` for the pure theory the excitation energy is thus
measured from the gauge-invariant vacuum. This is the case `G = SU(2)` of
`LGT.YangMills.minMaxValue_physical_zero_eq_leastEnergy`.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

attribute [local instance high] Subtype.instMeasurableSpace

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) {g2 : ℝ} (β : ℝ)

/-- **The least energy of the pure `SU(2)` theory on the gauge-invariant states is that on all
states**, at every coupling. -/
theorem minMaxValueOn_spinStates_zero_eq_leastEnergy (hg : 0 < g2) :
    minMaxValueOn (productBasis (YangMills.noMatterBasis V) fun _ : E ↦ linkBasis)
        (gaugeHamiltonian spinCoupling Λ plaq g2 β
          (YangMills.noMatter V (RepFunctions.specialUnitaryHom (Fin 2))))
        (spinStates det_specialUnitaryHom Λ
          (YangMills.noMatter V (RepFunctions.specialUnitaryHom (Fin 2)))) 0 =
      leastEnergy det_specialUnitaryHom plaq g2 β
        (YangMills.noMatter V (RepFunctions.specialUnitaryHom (Fin 2)))
        (YangMills.noMatterBasis V) := by
  obtain ⟨m, T, -, hT⟩ := RepFunctions.exists_isColourBasis_specialUnitary (n := Fin 2)
  let μ : Measure SU2 := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have h := YangMills.minMaxValue_picture (z := fun _ : V ↦ LinearEquiv.refl ℂ ℂ)
    (Λ := Λ) (matter := YangMills.noMatter V (RepFunctions.specialUnitaryHom (Fin 2)))
    (matter' := YangMills.noMatter V (RepFunctions.specialUnitaryHom (Fin 2)))
    (bM := YangMills.noMatterBasis V) (a := fun _ ↦ g2 / 2)
    (β := fun _ : P ↦ (β : ℂ)) (plaq := plaq) isEquiv_spinFunctionEquiv
    (casimir_spinFunctionEquiv hT)
    (haarInner_spinFunctionEquiv μ RepFunctions.continuous_specialUnitaryHom
      RepFunctions.specialUnitaryHom_mem) ⊤ 0
  rw [Submodule.map_top, LinearEquiv.range, map_refl_basis,
    ← gaugeHamiltonian_eq_pictureHamiltonian] at h
  rw [← minMaxValue_physical_eq plaq g2 β _ _ hT μ]
  exact (YangMills.minMaxValue_physical_zero_eq_leastEnergy μ
    RepFunctions.continuous_specialUnitaryHom RepFunctions.specialUnitaryHom_mem hT
    (fun _ ↦ by positivity) _ plaq).trans h

end Untruncated

end SU2Lattice

end LGT

end
