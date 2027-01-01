/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDTorus
import LGTLean.Realization.MagneticBasis

/-!
# Compact QED on the square torus in the magnetic basis

In arXiv:2006.10038 a gauge-invariant state of compact QED on the `L × L` torus, in one winding
sector, is a function of the angles `θ_p` of the plaquettes, subject to the constraint
`∏_p U_p = 1` (equation `globalconstraint`), that is `Σ_p θ_p = 0`. This is the magnetic basis
`LGTLean.Realization.MagneticBasis` for the integer heights of the plaquettes modulo constants:

* the heights modulo constants are a free abelian group of finite rank, so `ℓ²` of them is unitarily
  equivalent to `L²` of a torus (`LGT.MagneticBasis.fluxBasis` with
  `Module.finBasis ℤ (Heights L ℤ)`);
* the points of this torus are the families of angles `θ_p` with `Σ_p θ_p = 0`
  (`LGT.CompactQED.existsUnique_angles_iff`);
* the magnetic term of the Hamiltonian `Hamiltonianref` is the multiplication by
  `(1 / g²) Σ_p (1 - cos θ_p)` (`LGT.CompactQED.wave_plaquetteHamiltonian`). The electric term is
  diagonal in the flux basis, a sum of squares of `k_e + ε_e` with `k_e` the additive functions
  `LGT.SquareTorus.Heights.curl · e`; by `LGT.MagneticBasis.hasDerivAt_wave` the `k_e` are
  first-order derivatives.

The angles are written as elements of `ℝ / ℤ`, so that `cos θ_p` is the real part of the character
`e^{2πi x}` of `ℝ / ℤ`.
-/

open Module LGT.AbelianFlux LGT.SquareTorus

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} [NeZero L]

instance : Module.Free ℤ (Heights L ℤ) :=
  have : Module.IsTorsionFree ℤ (Heights L ℤ) :=
    Heights.curl_injective.moduleIsTorsionFree (Heights.curl (L := L) (X := ℤ)) fun n x ↦
      map_zsmul _ n x
  inferInstance

/-- An integer height function modulo constants is the combination of the steps of the
plaquettes. -/
theorem sum_smul_plaquetteStep (n : ZMod L × ZMod L → ℤ) :
    ∑ p, n p • plaquetteStep p = Heights.mk n := by
  have h : n = ∑ p, n p • Pi.single p 1 := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  exact (map_sum (QuotientAddGroup.mk' (Pi.constAddMonoidHom (ZMod L × ZMod L) ℤ).range) _ _).symm

variable {ι : Type*} [Finite ι] (b : Basis ι ℤ (Heights L ℤ))

/-- **The angles of the plaquettes**: a family of angles `θ_p` comes from a point of the torus
exactly when `Σ_p θ_p = 0`, the constraint `∏_p U_p = 1` of arXiv:2006.10038v2, equation
`globalconstraint`, and the point is then unique. -/
theorem existsUnique_angles_iff (θ : ZMod L × ZMod L → UnitAddCircle) :
    (∃! x : UnitAddTorus ι, ∀ p, b.constr ℤ x (plaquetteStep p) = θ p) ↔ ∑ p, θ p = 0 := by
  have hs : Submodule.span ℤ (Set.range (plaquetteStep (L := L))) = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H n =>
        change Heights.mk n ∈ _
        rw [← sum_smul_plaquetteStep]
        exact Submodule.sum_mem _ fun p _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  rw [MagneticBasis.existsUnique_angles_iff b hs]
  simp only [sum_smul_plaquetteStep]
  constructor
  · intro h
    simpa using h (fun _ ↦ 1) ((QuotientAddGroup.eq_zero_iff _).mpr ⟨1, rfl⟩)
  · intro h n hn
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff n).mp hn
    simp only [← ha, Pi.constAddMonoidHom_apply, Function.const_apply]
    rw [← Finset.smul_sum, h, smul_zero]

/-- **The Hamiltonian in the magnetic basis**: the magnetic term is the multiplication by
`(1 / g²) Σ_p (1 - cos θ_p)`, for all static charges.
Source: arXiv:2006.10038v2, `Hamiltonianref`, lines 163–172. -/
theorem wave_plaquetteHamiltonian {ι : Type*} [Fintype ι] (b : Basis ι ℤ (Heights L ℤ)) (g EC : ℝ)
    (ε : ZMod L × ZMod L → ℝ) (f : Heights L ℤ →₀ ℂ) (x : UnitAddTorus ι) :
    MagneticBasis.wave b (plaquetteHamiltonian g EC ε f) x =
      MagneticBasis.wave b
        (diagEnd (fun q ↦ ((EC + g ^ 2 / 2 * transversalEnergy ε q : ℝ) : ℂ)) f) x +
      (((g ^ 2)⁻¹ * ∑ p, (1 - (AddCircle.fourier 1 (b.constr ℤ x (plaquetteStep p))).re) : ℝ) :
        ℂ) * MagneticBasis.wave b f x := by
  have h : ∀ p, MagneticBasis.wave b ((1 - (1 / 2 : ℂ) •
      (raise (plaquetteStep p) + lower (plaquetteStep p)) : Module.End ℂ (Heights L ℤ →₀ ℂ)) f) x =
      (1 - (AddCircle.fourier 1 (b.constr ℤ x (plaquetteStep p))).re : ℝ) *
        MagneticBasis.wave b f x := fun p ↦ by
    have h1 := MagneticBasis.wave_cos b (plaquetteStep p) f x
    rw [LinearMap.sub_apply, map_sub, sub_apply, LinearMap.smul_apply, LinearMap.add_apply, h1,
      one_apply_eq_self]
    push_cast
    ring
  rw [plaquetteHamiltonian, LinearMap.add_apply, map_add, add_apply, LinearMap.smul_apply, map_smul,
    smul_apply, LinearMap.sum_apply, map_sum, sum_apply,
    Finset.sum_congr rfl fun p _ ↦ h p, ← Finset.sum_mul, smul_eq_mul]
  push_cast
  ring

end CompactQED

end LGT

end
