/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Ampliation
import LGTLean.Net.WeightedPermutation
import LGTLean.Realization.AbelianFlux

/-!
# The link of an abelian theory on square-summable functions of the flux

The flux basis of a link of an abelian gauge theory is indexed by a discrete group `Λ` of fluxes,
the integers for `U(1)`. On the Hilbert space `ℓ²(Λ)` the link variable is the translation of the
flux by `u`, a unitary operator, and the left and right translations of the gauge group are
multiplications by the characters `χ_l` of the fluxes, which are unitary if the characters have
values in the circle (`LGT.AbelianFlux.squareSummableLink`). This is the link of
`LGT.AbelianFlux.gaugeLink`, which acts on the finitely supported functions, by bounded operators
on the completion: on the basis the two are given by the same formulas.

## Main definitions

* `LGT.AbelianFlux.translation` — the translation of the flux on `ℓ²(Λ)`.
* `LGT.AbelianFlux.squareSummableLink` — the gauge link.
* `LGT.AbelianFlux.integerSquareSummableLink` — the link of a `U(1)` gauge theory.
-/

open ManyBody
open scoped lp ComplexConjugate

noncomputable section

namespace LGT

namespace AbelianFlux

open FluxTail

variable {Λ : Type*} [AddCommGroup Λ] {G : Type*} [Group G]

/-- **The translation of the flux by `u`**, `(T_u ψ)(l) = ψ(l - u)`. -/
def translation (u : Λ) : ℓ²(Λ, ℂ) →L[ℂ] ℓ²(Λ, ℂ) :=
  hopOp (fun _ ↦ 1) (C := 1) (fun _ ↦ norm_one.le) (Equiv.subRight u)

theorem translation_apply (u : Λ) (ψ : ℓ²(Λ, ℂ)) (l : Λ) : translation u ψ l = ψ (l - u) :=
  one_mul _

theorem translation_ketL2 (u l : Λ) : translation u (ketL2 l) = ketL2 (l + u) := by
  classical
  ext k
  rw [translation_apply, ketL2_apply, ketL2_apply]
  exact if_congr sub_eq_iff_eq_add rfl rfl

theorem norm_translation_le_one (u : Λ) : ‖translation u‖ ≤ 1 :=
  (norm_hopOp_le _ _ _).trans_eq abs_one

theorem star_translation (u : Λ) : star (translation u) = translation (-u) := by
  rw [ContinuousLinearMap.star_eq_adjoint, translation, adjoint_hopOp]
  ext ψ l
  rw [hopOp_apply, translation_apply, map_one, one_mul, sub_neg_eq_add]
  rfl

theorem translation_mul (u v : Λ) : translation u * translation v = translation (u + v) := by
  ext ψ l
  rw [mul_apply_eq_comp, translation_apply, translation_apply, translation_apply, sub_sub]

theorem translation_zero : translation (0 : Λ) = 1 := by
  ext ψ l
  rw [translation_apply, sub_zero]
  rfl

theorem translation_mul_star (u : Λ) : translation u * star (translation u) = 1 := by
  rw [star_translation, translation_mul, add_neg_cancel, translation_zero]

theorem star_mul_translation (u : Λ) : star (translation u) * translation u = 1 := by
  rw [star_translation, translation_mul, neg_add_cancel, translation_zero]

variable (χ : Multiplicative Λ →* G →* Circle)

/-- The multiplication by the values of the characters of the fluxes at `g`. -/
def phaseRep : G →* (ℓ²(Λ, ℂ) →L[ℂ] ℓ²(Λ, ℂ)) where
  toFun g :=
    hopOp (fun l ↦ (χ (.ofAdd l) g : ℂ)) (C := 1) (fun _ ↦ (Circle.norm_coe _).le) (.refl Λ)
  map_one' := by
    ext ψ l
    rw [hopOp_apply, map_one, Circle.coe_one, one_mul]
    rfl
  map_mul' g h := by
    ext ψ l
    rw [mul_apply_eq_comp, hopOp_apply, hopOp_apply, hopOp_apply, map_mul, Circle.coe_mul,
      mul_assoc]
    rfl

theorem phaseRep_apply (g : G) (ψ : ℓ²(Λ, ℂ)) (l : Λ) :
    phaseRep χ g ψ l = (χ (.ofAdd l) g : ℂ) * ψ l := rfl

theorem commute_phaseRep (g h : G) : Commute (phaseRep χ g) (phaseRep χ h) := by
  ext ψ l
  rw [mul_apply_eq_comp, mul_apply_eq_comp, phaseRep_apply, phaseRep_apply, phaseRep_apply,
    phaseRep_apply, mul_left_comm]

theorem phaseRep_mul_translation (g : G) (u : Λ) :
    phaseRep χ g * translation u =
      algebraMap ℂ (ℓ²(Λ, ℂ) →L[ℂ] ℓ²(Λ, ℂ)) (χ (.ofAdd u) g) * translation u * phaseRep χ g := by
  ext ψ l
  have h1 : (χ (.ofAdd l) g : ℂ) = χ (.ofAdd u) g * χ (.ofAdd (l - u)) g := by
    rw [← Circle.coe_mul, ← MonoidHom.mul_apply, ← map_mul, ← ofAdd_add, add_sub_cancel]
  rw [← Algebra.smul_def, smul_mul_assoc, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    mul_apply_eq_comp, mul_apply_eq_comp, phaseRep_apply, translation_apply, translation_apply,
    phaseRep_apply, h1, mul_assoc]

/-- The right translations of the gauge group. -/
def rightPhase : G →* (ℓ²(Λ, ℂ) →L[ℂ] ℓ²(Λ, ℂ))ˣ := (phaseRep χ).toHomUnits

/-- The left translations of the gauge group: the flux `l` carries the character `χ_{-l}`. -/
def leftPhase : G →* (ℓ²(Λ, ℂ) →L[ℂ] ℓ²(Λ, ℂ))ˣ :=
  (phaseRep (χ.comp (invMonoidHom (α := Multiplicative Λ)))).toHomUnits

theorem coe_leftPhase (g : G) :
    (leftPhase χ g : ℓ²(Λ, ℂ) →L[ℂ] ℓ²(Λ, ℂ)) = phaseRep χ g⁻¹ := by
  ext ψ l
  change (χ (.ofAdd l)⁻¹ g : ℂ) * ψ l = (χ (.ofAdd l) g⁻¹ : ℂ) * ψ l
  rw [map_inv, map_inv, MonoidHom.inv_apply]

/-- **The gauge link of an abelian group on the square-summable functions of the flux**: the flux
`l` carries the character `χ_l`, and the link variable raises the flux by `u`. -/
def squareSummableLink {u : Λ} {c : G →* ℂˣ}
    (hc : ∀ g, (c g : ℂ) = (χ (.ofAdd u) g : ℂ)) :
    GaugeLink (charRep c) (ℓ²(Λ, ℂ) →L[ℂ] ℓ²(Λ, ℂ)) :=
  GaugeLink.ofInverse (leftPhase χ) (rightPhase χ)
    (fun g h ↦ Units.ext <| by
      rw [Units.val_mul, Units.val_mul, coe_leftPhase]
      exact commute_phaseRep χ _ h)
    (Matrix.of fun _ _ ↦ translation u) (Matrix.of fun _ _ ↦ star (translation u))
    (by
      ext i j : 1
      simp [Matrix.mul_apply, translation_mul_star])
    (by
      ext i j : 1
      simp [Matrix.mul_apply, star_mul_translation])
    (fun g ↦ by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, liftMatrix_apply,
        charRep_apply, hc]
      have h1 := phaseRep_mul_translation χ g⁻¹ u
      rw [← coe_leftPhase] at h1
      exact conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) h1)
    (fun g ↦ by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, liftMatrix_apply,
        charRep_apply, hc, ← Algebra.commutes]
      exact conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) (u := rightPhase χ g)
        (phaseRep_mul_translation χ g u))

theorem squareSummableLink_U {u : Λ} {c : G →* ℂˣ}
    (hc : ∀ g, (c g : ℂ) = (χ (.ofAdd u) g : ℂ)) (i j : Unit) :
    (squareSummableLink χ hc).U i j = translation u := rfl

theorem squareSummableLink_Urev {u : Λ} {c : G →* ℂˣ}
    (hc : ∀ g, (c g : ℂ) = (χ (.ofAdd u) g : ℂ)) (i j : Unit) :
    (squareSummableLink χ hc).Urev i j = star (translation u) := rfl

/-- **The link of a `U(1)` gauge theory on `ℓ²(ℤ)`**, for a unitary character `c` of the gauge
group: the flux `l` carries the character `c^l` and the link variable raises the flux by one. -/
def integerSquareSummableLink (c : G →* Circle) :
    GaugeLink (charRep (Circle.toUnits.comp c)) (ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) :=
  squareSummableLink (u := 1) (zpowersHom (G →* Circle) c) fun g ↦ by
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
    rfl

end AbelianFlux

end LGT
