/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FluxPictureU1
import LGTLean.Examples.FluxTailU1
import LGTLean.Models.YangMills.InvariantVacuum

/-!
# The least energy of compact QED on all fluxes and without charges

The least energy of the Kogut–Susskind Hamiltonian of compact QED on all integer fluxes is its least
energy on the divergence-free fluxes, on every finite lattice and at every coupling `g ≠ 0`
(`LGT.StrongCoupling.minMaxValue_fluxSector_zero_eq_leastEnergy`): static charges do not lower the
energy (`LGT.StrongCoupling.minMaxValue_fluxSector_zero_le`). In the bounds of
`LGTLean/Examples/FluxTailU1.lean` without charges the excitation energy is thus measured from the
physical vacuum. This is the case `G = U(1)` of
`LGT.YangMills.minMaxValue_physical_zero_eq_leastEnergy`.
-/

open Matrix ManyBody MeasureTheory LGT.AbelianFlux LGT.RepFunctions LGT.ZNLimit LGT.PureFlux
  LGT.Compression

namespace LGT

namespace StrongCoupling

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) {g : ℝ}

/-- **The least energy of compact QED without charges is that on all fluxes**, at every coupling. -/
theorem minMaxValue_fluxSector_zero_eq_leastEnergy (hg : g ≠ 0) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 = leastEnergy Λ plaq g := by
  obtain ⟨m, T, -, hT⟩ := exists_isColourBasis (D := charRep Circle.toUnits) charRep_toUnits_mem
  let μ : Measure Circle := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have h1 := minMaxValue_fourier Λ plaq g hT μ Set.univ 0
  rw [Finsupp.supported_univ, Submodule.map_top, LinearEquiv.range] at h1
  rw [leastEnergy, ← h1, ← minMaxValue_physical_eq Λ plaq g hT μ]
  exact YangMills.minMaxValue_physical_zero_eq_leastEnergy μ continuous_charRep_toUnits
    charRep_toUnits_mem hT (fun _ ↦ by positivity) _ plaq

/-- **Static charges do not lower the energy**: the least energy on a set of fluxes that carries a
Rayleigh bound is at least the least energy without charges. -/
theorem minMaxValue_fluxSector_zero_le (hg : g ≠ 0) {S : Set (E → ℤ)}
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) S 0).Nonempty) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 ≤
      minMaxValue (hamiltonianKS Λ plaq g) S 0 :=
  (minMaxValue_fluxSector_zero_eq_leastEnergy Λ plaq hg).trans_le (leastEnergy_le hne)

end StrongCoupling

end LGT
