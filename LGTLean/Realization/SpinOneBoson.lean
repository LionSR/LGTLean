/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Boson

/-!
# Two bosons of spin one on a site

Bosonic atoms with three internal states, the components `m = α - 1` of a spin one, on a finite
set `X` of sites. The interaction on the site `x` is

`(U₀/2) N_x (N_x - 1) + (U₂/2) (S_x² - 2 N_x)`

with the number `N_x` and the total spin `S_x` of the atoms on `x`. It vanishes on sites with at
most one atom. On two atoms it is `U₀ + U₂` plus a term on the singlet
`s = Σ_{αβ} w_{αβ} a†_α a†_β`, `w_{2,0} = w_{0,2} = 1`, `w_{1,1} = -1`, whose energy is
`U₀ - 2 U₂`.

Source: Zohar, Cirac and Reznik, arXiv:1204.6574, Hamiltonian (2), lines 121–149.

## Main definitions

* `LGT.SpinOneBoson.siteSpin`, `LGT.SpinOneBoson.siteCasimir` — the spin of a site.
* `LGT.SpinOneBoson.siteInteraction` — the interaction on a site.

## Main results

* `LGT.SpinOneBoson.siteInteraction_empty`, `LGT.SpinOneBoson.siteInteraction_one`,
  `LGT.SpinOneBoson.siteInteraction_two`, `LGT.SpinOneBoson.siteInteraction_singlet`.
-/

namespace LGT

namespace SpinOneBoson

open Boson

/-! ### The matrices of the spin one -/

/-- The matrix of `S_z`, with the components in the order `m = -1, 0, 1`. -/
def spinZ : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-1, 0, 0; 0, 0, 0; 0, 0, 1]

/-- The matrix of `S₊`, with the components in the order `m = -1, 0, 1`. -/
noncomputable def spinP : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; Boson.sq 2, 0, 0; 0, Boson.sq 2, 0]

/-- The matrix of `S₋`, with the components in the order `m = -1, 0, 1`. -/
noncomputable def spinM : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, Boson.sq 2, 0; 0, 0, Boson.sq 2; 0, 0, 0]

/-- The amplitudes of the singlet of two spins one. -/
def singletAmp : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 1; 0, -1, 0; 1, 0, 0]

theorem sq_two_mul_sq_two : Boson.sq 2 * Boson.sq 2 = 2 := by
  exact_mod_cast Boson.sq_mul_sq 2

variable {X : Type*} [DecidableEq X]

/-- The mode of the component `α` at the site `x`. -/
abbrev at' (x : X) (α : Fin 3) : X × Fin 3 :=
  (x, α)

/-- The operator `Σ_{αβ} M_{αβ} a†_α a_β` of the site `x`. -/
noncomputable def siteSpin (x : X) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Module.End ℂ (Fock (X × Fin 3)) :=
  bilin (Prod.mk x) M

/-- The number of atoms on the site `x`. -/
noncomputable def siteNumber (x : X) : Module.End ℂ (Fock (X × Fin 3)) :=
  siteSpin x 1

/-- The square of the total spin of the site `x`, `S_z² + ½ (S₊ S₋ + S₋ S₊)`. -/
noncomputable def siteCasimir (x : X) : Module.End ℂ (Fock (X × Fin 3)) :=
  siteSpin x spinZ * siteSpin x spinZ +
    (1 / 2 : ℂ) • (siteSpin x spinP * siteSpin x spinM + siteSpin x spinM * siteSpin x spinP)

/-- **The interaction on a site**, `(U₀/2) N (N - 1) + (U₂/2) (S² - 2 N)`.
Source: arXiv:1204.6574, lines 139–141. -/
noncomputable def siteInteraction (U₀ U₂ : ℂ) (x : X) : Module.End ℂ (Fock (X × Fin 3)) :=
  (U₀ / 2) • (siteNumber x * (siteNumber x - 1)) +
    (U₂ / 2) • (siteCasimir x - (2 : ℂ) • siteNumber x)

/-- The state has no atom on the site `x`. -/
def EmptyAt (x : X) (φ : Fock (X × Fin 3)) : Prop :=
  ∀ α, an (x, α) φ = 0

theorem siteSpin_empty {x : X} {φ : Fock (X × Fin 3)} (h : EmptyAt x φ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : siteSpin x M φ = 0 := by
  simp only [siteSpin, bilin, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, h _,
    map_zero, smul_zero, Finset.sum_const_zero]

theorem siteSpin_cr (x : X) (M : Matrix (Fin 3) (Fin 3) ℂ) (α : Fin 3) (φ : Fock (X × Fin 3)) :
    siteSpin x M (cr (x, α) φ) =
      ∑ γ, M γ α • cr (x, γ) φ + cr (x, α) (siteSpin x M φ) := by
  have h := congrArg (fun T : Module.End ℂ (Fock (X × Fin 3)) ↦ T φ)
    (bilin_comm_cr (Prod.mk_right_injective x) M α)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.sum_apply,
    LinearMap.smul_apply] at h
  rw [siteSpin, ← h, sub_add_cancel]

theorem siteSpin_cr_of_ne {x y : X} (h : x ≠ y) (M : Matrix (Fin 3) (Fin 3) ℂ) (α : Fin 3)
    (φ : Fock (X × Fin 3)) :
    siteSpin x M (cr (y, α) φ) = cr (y, α) (siteSpin x M φ) := by
  have h := congrArg (fun T : Module.End ℂ (Fock (X × Fin 3)) ↦ T φ)
    (bilin_comm_cr_other (Prod.mk x) M (r := (y, α)) fun _ h' ↦ h (congrArg Prod.fst h'))
  exact sub_eq_zero.mp h

/-- The interaction on `x` does not see atoms created on other sites. -/
theorem siteInteraction_cr_of_ne {x y : X} (h : x ≠ y) (U₀ U₂ : ℂ) (α : Fin 3)
    (φ : Fock (X × Fin 3)) :
    siteInteraction U₀ U₂ x (cr (y, α) φ) = cr (y, α) (siteInteraction U₀ U₂ x φ) := by
  simp only [siteInteraction, siteCasimir, siteNumber, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, siteSpin_cr_of_ne h, map_add,
    map_sub, map_smul]

/-- **No interaction on an empty site.** -/
theorem siteInteraction_empty {x : X} {φ : Fock (X × Fin 3)} (h : EmptyAt x φ) (U₀ U₂ : ℂ) :
    siteInteraction U₀ U₂ x φ = 0 := by
  simp only [siteInteraction, siteCasimir, siteNumber, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, siteSpin_empty h, map_zero,
    map_sub, sub_zero, smul_zero, add_zero]

/-- **No interaction for one atom.** -/
theorem siteInteraction_one {x : X} {φ : Fock (X × Fin 3)} (h : EmptyAt x φ) (U₀ U₂ : ℂ)
    (α : Fin 3) : siteInteraction U₀ U₂ x (cr (x, α) φ) = 0 := by
  have h2 := sq_two_mul_sq_two
  fin_cases α <;>
  · simp [siteInteraction, siteCasimir, siteNumber, siteSpin_empty h, siteSpin_cr,
      Fin.sum_univ_three, spinZ, spinP, spinM, smul_smul, h2,
      -smul_eq_zero]
    module

/-- **Two atoms**: `(U₀ + U₂) a†_α a†_β - U₂ w_{αβ} s`. -/
theorem siteInteraction_two {x : X} {φ : Fock (X × Fin 3)} (h : EmptyAt x φ) (U₀ U₂ : ℂ)
    (α β : Fin 3) :
    siteInteraction U₀ U₂ x (cr (x, α) (cr (x, β) φ)) =
      (U₀ + U₂) • cr (x, α) (cr (x, β) φ) -
        (U₂ * singletAmp α β) • ∑ γ, ∑ δ, singletAmp γ δ • cr (x, γ) (cr (x, δ) φ) := by
  have h2 := sq_two_mul_sq_two
  have hc : ∀ γ δ, cr (x, γ) (cr (x, δ) φ) = cr (x, δ) (cr (x, γ) φ) := fun γ δ ↦ by
    rw [← mul_apply_eq_comp, cr_mul_cr, mul_apply_eq_comp]
  have h10 := hc 1 0
  have h20 := hc 2 0
  have h21 := hc 2 1
  fin_cases α <;> fin_cases β <;>
  · simp [siteInteraction, siteCasimir, siteNumber, siteSpin_empty h, siteSpin_cr,
      Fin.sum_univ_three, spinZ, spinP, spinM, singletAmp, smul_smul, h2,
      h10, h20, h21]
    module

end SpinOneBoson

end LGT
