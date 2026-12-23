/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Matter
import LGTLean.Realization.AbelianFlux

/-!
# Scalar matter of frozen radius

A complex scalar field of frozen radius, `φ = e^{-iϕ}`, is a rotor on a vertex. In the charge
basis the states are `|Q⟩`, with `Q` in an additive group `F` of charges: `ℤ` for `U(1)`, the
integers modulo `N` for `ℤ_N`. A gauge transformation `g` multiplies `|Q⟩` by the character
`χ_Q(g)`, and the field `φ†` raises the charge by a fixed amount `u`. The charge is unbounded, so
`φ` is invertible; for hard-core matter see `LGTLean/Realization/HardCoreBoson.lean`.

The space, the phases and the raising operator are those of the link in the flux basis
(`LGT.AbelianFlux.gaugeLink`), of which this is the action by right translations.

Source: González-Cuadra, Zohar and Cirac, arXiv:1702.05492v3, `eq:commutation_phi_Q` and the two
displays after it: `[Q, φ†] = φ†`, `φ |Q⟩ = |Q - 1⟩`, `φ† |Q⟩ = |Q + 1⟩`.

## Main definitions

* `LGT.AbelianFlux.scalarMatter` — the matter site.

## Main results

* `LGT.AbelianFlux.fluxOperator_mem_invariants_scalarMatter` — every function of the charge is a
  mass term.
-/

open Matrix

noncomputable section

namespace LGT

namespace AbelianFlux

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F)

/-- A diagonal operator of a character and the lowering operator. -/
theorem diagEnd_fluxChar_mul_lower (g : G) :
    diagEnd (fluxChar χ g) * lower u =
      algebraMap 𝕜 _ (fluxChar χ g⁻¹ u) * lower u * diagEnd (fluxChar χ g) :=
  Finsupp.lhom_ext fun l a ↦ by
    have h : fluxChar χ g⁻¹ u * fluxChar χ g l = fluxChar χ g (l - u) := by
      simp [fluxChar, ofAdd_sub, div_eq_mul_inv, mul_comm]
    simp only [Module.End.mul_apply, lower_single, diagEnd_single, Module.algebraMap_end_apply,
      Finsupp.smul_single, smul_eq_mul, ← h, mul_assoc]

/-- **Scalar matter of frozen radius in the charge basis**: the charge `Q` carries the character
`χ_Q`, `φ†` raises the charge by `u` and `φ` lowers it. Source: arXiv:1702.05492v3,
`eq:commutation_phi_Q`. -/
def scalarMatter {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c) :
    Matter (charRep c) (Module.End 𝕜 (F →₀ 𝕜)) where
  charge := rightUnits χ
  ψ := fun _ ↦ lower u
  ψdag := fun _ ↦ raise u
  charge_ψdag g := by
    subst hc
    funext i
    have h : ((fun _ : Unit ↦ raise u) ᵥ*
        liftMatrix (Module.End 𝕜 (F →₀ 𝕜)) (charRep (χ (Multiplicative.ofAdd u)) g)) i =
        algebraMap 𝕜 _ (fluxChar χ g u) * raise u := by
      simp [Matrix.vecMul, dotProduct, fluxChar, Algebra.commutes]
    rw [h]
    exact conjAlgEquiv_eq_of_mul_eq (diagEnd_fluxChar_mul_raise χ u g)
  charge_ψ g := by
    subst hc
    funext i
    have h : (liftMatrix (Module.End 𝕜 (F →₀ 𝕜)) (charRep (χ (Multiplicative.ofAdd u)) g⁻¹) *ᵥ
        fun _ : Unit ↦ lower u) i = algebraMap 𝕜 _ (fluxChar χ g⁻¹ u) * lower u := by
      simp [Matrix.mulVec, dotProduct, fluxChar]
    rw [h]
    exact conjAlgEquiv_eq_of_mul_eq (diagEnd_fluxChar_mul_lower χ u g)

/-- **Every function of the charge is gauge invariant**, so it is a mass term. -/
theorem fluxOperator_mem_invariants_scalarMatter {c : G →* 𝕜ˣ}
    (hc : χ (Multiplicative.ofAdd u) = c) (f : F → 𝕜) :
    fluxOperator f ∈ (scalarMatter χ u hc).invariants := by
  refine (Matter.mem_invariants_iff _).mpr fun g ↦ ?_
  change diagEnd (fluxChar χ g) * diagEnd f = diagEnd f * diagEnd (fluxChar χ g)
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

end AbelianFlux

end LGT

end
