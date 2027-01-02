/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.PlaneOrbit
import LGTLean.Examples.Z2Square.ChargeTranslation

/-!
# Translations under the duality of the `ℤ₂` gauge theory on the torus

Consider the gauge-invariant states of the links of the `L × L` torus with the values `s = (s₁, s₂)`
of the two 't Hooft loops. The duality map `LGT.Z2.torusDualityMap s` sends states of the dual Ising
model, whose couplings have the sign `-1` across a line for every component of `s` that is `-1`, to
these states. Write `s'₁ = s₂`, `s'₂ = s₁`: the spins change sign across the line orthogonal to the
direction `μ` if `s'_μ = -1`. We prove that the map carries the translations of the spins to the
translations of the links. Let `f = dualFourier x` be the function of the spins that belongs to the
state `x`, and suppose `f ∘ T_μ = z f`, where `T_μ` is the translation by one step in the direction
`μ`, combined with the reversal of the spins that cross the line if `s'_μ = -1`. Then the dual state
is an eigenvector of the translation of the links by one step in the direction `μ` with the same
eigenvalue `z`.

*Proof.* If a loop around the torus is moved by one row, its holonomy changes by the product of
the holonomies of the plaquettes of this row. The character of the dual spins changes by the same
factor if the spins cross the line.

The operator `LGT.Z2.translate` acts by pullback, so that the translation by the unit vector in
the direction `μ` is `translate (-axisStep L μ)`.

## Main definitions

* `LGT.Z2.axisStep`: the unit vector in a direction.
* `LGT.Z2.rowSign`: the product of the plaquette signs of one row, if `s'_μ = -1`.

## Main results

* `LGT.Z2.spinCharacter_shift`, `LGT.Z2.sectorSign_shift`: the two factors.
* `LGT.Z2.translate_torusDualityMap`: the duality map carries eigenvalues of translations.
-/

open LGT.SquareTorus (linkTranslation)
open Finset

noncomputable section

namespace LGT.Z2

open Ising GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L : ℕ} [NeZero L]

local notation "𝕍" => ZMod L × ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

variable (s : ℤˣ × ℤˣ) (μ : Fin 2)

/-- The unit vector in the direction `μ` on the torus of the gauge theory. -/
def axisStep (L : ℕ) (μ : Fin 2) : ZMod L × ZMod L :=
  (vertexEquiv L).symm (Pi.single μ 1)

omit [NeZero L] in
theorem vertexEquiv_axisStep :
    vertexEquiv L (axisStep L μ) = Pi.single μ 1 :=
  (vertexEquiv L).apply_symm_apply _

/-- The product of the signs `ν_p` of the plaquettes in the row with coordinate zero in the
direction `μ` if the component of `s` for the other direction is `-1`, and `1` otherwise. -/
def rowSign (ν : 𝕍 → ℤˣ) : ℤˣ :=
  ∏ p, if (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1 ∧ vertexEquiv L p μ = 0 then ν p else 1

/-- Translating the spins and the plaquette signs by one step changes the character of the spins
by the factor `rowSign s μ ν`. -/
theorem spinCharacter_shift (X : 𝒮) (ν : 𝕍 → ℤˣ) :
    spinCharacter (spinTranslation L ![s.2, s.1] μ X) (fun p ↦ ν (p + axisStep L μ)) =
      rowSign s μ ν * spinCharacter X ν := by
  have hm : ∀ (g : ℤ₂) (u : ℤˣ),
      spinPairing (Multiplicative.ofAdd 1 * g) u = u * spinPairing g u := by
    unfold spinPairing
    decide
  rw [rowSign, spinCharacter, spinCharacter, ← prod_mul_distrib]
  refine Fintype.prod_equiv (Equiv.addRight (axisStep L μ)) _ _ fun p ↦ ?_
  simp only [Equiv.coe_addRight, vertexEquiv_add', vertexEquiv_axisStep, Pi.add_apply,
    Pi.single_eq_same]
  by_cases h : (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1
  · rw [spinTranslation, ite_eq_left h]
    change spinPairing ((if vertexEquiv L p μ + 1 = 0 then Multiplicative.ofAdd 1 else 1) *
      X (vertexEquiv L p + Pi.single μ 1)) (ν (p + axisStep L μ)) = _
    by_cases h' : vertexEquiv L p μ + 1 = 0 <;> simp [h, h', hm]
  rw [spinTranslation, ite_eq_right h]
  simp only [h, false_and, ↓reduceIte, one_mul]
  rfl

private theorem signPairing_eq (a b : ℤˣ) : signPairing a b = if a = -1 then b else 1 := by
  revert a b
  decide

private theorem shifted_prod (f : ZMod L → ℤˣ) : ∏ i, f (i + 1) = ∏ i, f i :=
  Equiv.prod_comp (Equiv.addRight (1 : ZMod L)) f

private theorem rowShift (g : 𝒞) :
    winding (g ∘ linkTranslation ((0, 1) : 𝕍)) =
      winding g * (∏ x, plaquetteSign g (x, 0), 1) := by
  have h := shifted_prod (fun y ↦ g ((0, y), true))
  have h' := shifted_prod (fun x ↦ g ((x, 0), true))
  simp only [winding, Function.comp_apply, linkTranslation_apply, Prod.mk_add_mk, add_zero,
    zero_add,
    plaquetteSign, prod_mul_distrib, Prod.mk_mul_mk, h, h', mul_one]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, Int.units_mul_self, one_mul, mul_right_comm,
    Int.units_mul_self, one_mul]

private theorem columnShift (g : 𝒞) :
    winding (g ∘ linkTranslation ((1, 0) : 𝕍)) =
      winding g * (1, ∏ y, plaquetteSign g (0, y)) := by
  have h := shifted_prod (fun x ↦ g ((x, 0), false))
  have h' := shifted_prod (fun y ↦ g ((0, y), false))
  simp only [winding, Function.comp_apply, linkTranslation_apply, Prod.mk_add_mk, add_zero,
    zero_add,
    plaquetteSign, prod_mul_distrib, Prod.mk_mul_mk, h, h', mul_one]
  have hc : ∀ a b c : ℤˣ, a * (b * c * b * a) = c := by decide
  rw [hc]

/-- Translating a configuration of the links by one step changes the sign given by its holonomies
around the torus by the factor `rowSign` of the holonomies of the plaquettes. -/
theorem sectorSign_shift (g : 𝒞) :
    sectorSign s (winding (g ∘ linkTranslation (axisStep L μ))) =
      sectorSign s (winding g) * rowSign s μ (plaquetteSign g) := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) μ with rfl | rfl
  · have h : axisStep L 0 = (1, 0) := by
      apply (vertexEquiv L).injective
      rw [vertexEquiv_axisStep]
      funext i
      fin_cases i <;> simp [vertexEquiv_apply]
    rw [h, columnShift, sectorSign_mul_right]
    congr 1
    rw [rowSign, Fintype.prod_prod_type_right]
    by_cases hs : s.2 = -1 <;> simp [sectorSign, signPairing_eq, vertexEquiv_apply, hs]
  · have h : axisStep L 1 = (0, 1) := by
      apply (vertexEquiv L).injective
      rw [vertexEquiv_axisStep]
      funext i
      fin_cases i <;> simp [vertexEquiv_apply]
    rw [h, rowShift, sectorSign_mul_right]
    congr 1
    rw [rowSign, Fintype.prod_prod_type]
    by_cases hs : s.1 = -1 <;> simp [sectorSign, signPairing_eq, vertexEquiv_apply, hs]

/-- If the spin function of `x` is an eigenfunction of the translation with eigenvalue `z`, the
coefficients of `x` in the basis of the plaquette signs satisfy the same relation up to the
factor `rowSign s μ ν`. -/
theorem dual_shift_coeff (x : DualSpace 𝕍) {z : ℂ}
    (hx : ∀ X, dualFourier x (spinTranslation L ![s.2, s.1] μ X) = z * dualFourier x X)
    (ν : 𝕍 → ℤˣ) :
    ((rowSign s μ ν : ℤ) : ℂ) * (dualBasis _).repr x (fun p ↦ ν (p + axisStep L μ)) =
      z * (dualBasis _).repr x ν := by
  let T : Equiv.Perm (𝕍 → ℤˣ) :=
    (Equiv.addRight (axisStep L μ)).symm.arrowCongr (Equiv.refl _)
  let y := (dualBasis 𝕍).equivFun.symm
    (fun k ↦ ((rowSign s μ k : ℤ) : ℂ) * (dualBasis _).repr x (T k))
  have hy (k) : (dualBasis _).repr y k =
      ((rowSign s μ k : ℤ) : ℂ) * (dualBasis _).repr x (T k) := by
    change (dualBasis 𝕍).equivFun y k = _
    rw [show (dualBasis 𝕍).equivFun y = _ from LinearEquiv.apply_symm_apply _ _]
  have hs : y = z • x := by
    refine dualFourier_injective (funext fun X ↦ ?_)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ← hx, dualFourier_apply, dualFourier_apply]
    refine Fintype.sum_equiv T _ _ fun k ↦ ?_
    have ht : T k = fun p ↦ k (p + axisStep L μ) := rfl
    rw [hy, ht, spinCharacter_shift]
    push_cast
    ring
  have h := (hy ν).symm
  rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact h

/-- If the spin function of `x` is an eigenfunction of the translation of the spins in the
direction `μ` with eigenvalue `z`, its image under the duality map is an eigenvector of the
translation of the links by the unit vector in the direction `μ` with the eigenvalue `z`. The
argument of `translate` is the negative displacement. -/
theorem translate_torusDualityMap (x : DualSpace 𝕍) {z : ℂ}
    (hx : ∀ X, dualFourier x (spinTranslation L ![s.2, s.1] μ X) = z * dualFourier x X) :
    translate (-axisStep L μ) (torusDualityMap s x) = z • torusDualityMap s x := by
  have ht : (linkTranslation (-axisStep L μ)).symm = linkTranslation (axisStep L μ) := by
    ext ⟨p, i⟩ <;> simp [linkTranslation]
  refine linkFun_injective (funext fun g ↦ ?_)
  rw [linkFun_translate, ht, linkFun_smul, Pi.smul_apply, smul_eq_mul]
  have hf (u : 𝒞) : fluxMap (squareTorus L) (squareTorusPlaquettes L) u = plaquetteSign u :=
    funext (fluxMap_torus u)
  have he : plaquetteSign (g ∘ linkTranslation (axisStep L μ)) =
      fun p ↦ plaquetteSign g (p + axisStep L μ) := funext (plaquetteSign_comp_translation g _)
  rw [linkFun, linkFun, configBasis_repr_torusDualityMap, configBasis_repr_torusDualityMap,
    hf, hf, he, sectorSign_shift, Units.val_mul, Int.cast_mul, mul_assoc, dual_shift_coeff s μ x hx]
  ring

end LGT.Z2
