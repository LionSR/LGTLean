/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link
import LGTLean.Realization.FinsuppOperator
import Mathlib.Data.ZMod.Basic

/-!
# The gauge link of an abelian group in the flux basis

For an abelian gauge group the link space has a basis of flux eigenstates `|l⟩`, labelled by an
additive group `Λ` of fluxes: `ℤ` for `U(1)`, the integers modulo `N` for `ℤ_N`. A gauge
transformation `g` multiplies `|l⟩` by the character `χ_l(g)`, and the link variable raises the
flux by a fixed amount `u`.

The wave functions are the finitely supported functions on `Λ`. For `Λ = ℤ` the link space is
infinite dimensional, and this file is the untruncated link of a `U(1)` gauge theory: the link
variable is invertible and no cutoff on the flux appears.

Source: Zohar and Burrello, arXiv:1409.3085v2. In the Abelian case left and right
transformations are inverse to each other (line 375), and for `U(1)` the link variable raises
the electric field by one unit: `[E, U] = U` (arXiv:1905.00652v2, lines 85–97).

## Main definitions

* `LGT.AbelianFlux.charRep` — a character as a representation on a one-dimensional space.
* `LGT.AbelianFlux.gaugeLink` — the gauge link in the flux basis.
* `LGT.AbelianFlux.integerLink` — the link of integer flux, for `U(1)`.
* `LGT.AbelianFlux.zmodLink` — the link of flux modulo `M`, for `ℤ_M`.
* `LGT.AbelianFlux.fluxOperator` — a diagonal operator in the flux basis, such as the electric
  energy `l ↦ l²`.

## Main results

* `LGT.AbelianFlux.fluxOperator_mem_invariants` — every diagonal operator in the flux basis
  commutes with all translations, so every function of the flux is an electric term.
-/

open Matrix

noncomputable section

namespace LGT

namespace AbelianFlux

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]

/-- A character of the gauge group as a representation on a one-dimensional space. -/
def charRep (c : G →* 𝕜ˣ) : G →* Matrix Unit Unit 𝕜 where
  toFun g := Matrix.of fun _ _ ↦ (c g : 𝕜)
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp [Matrix.mul_apply]

@[simp]
theorem charRep_apply (c : G →* 𝕜ˣ) (g : G) (i j : Unit) : charRep c g i j = c g :=
  rfl

variable (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ)

/-- The value of the character of the flux `l` at the group element `g`, as a function of the
flux. -/
def fluxChar (g : G) : Λ → 𝕜 :=
  fun l ↦ (χ (Multiplicative.ofAdd l) g : 𝕜)

theorem fluxChar_add (g : G) (l l' : Λ) :
    fluxChar χ g (l + l') = fluxChar χ g l * fluxChar χ g l' := by
  simp [fluxChar, ofAdd_add]

theorem fluxChar_one : fluxChar χ (1 : G) = 1 := by
  funext l
  simp [fluxChar]

theorem fluxChar_mul (g h : G) : fluxChar χ (g * h) = fluxChar χ g * fluxChar χ h := by
  funext l
  simp [fluxChar]

/-- The right translations in the flux basis: `|l⟩ ↦ χ_l(g) |l⟩`. -/
def rightHom : G →* Module.End 𝕜 (Λ →₀ 𝕜) where
  toFun g := diagEnd (fluxChar χ g)
  map_one' := by rw [fluxChar_one, diagEnd_one]
  map_mul' g h := by rw [fluxChar_mul, diagEnd_mul]

/-- The left translations in the flux basis: `|l⟩ ↦ χ_l(g)⁻¹ |l⟩`. For an abelian group they are
the inverses of the right translations (arXiv:1409.3085v2, line 375). -/
def leftHom : G →* Module.End 𝕜 (Λ →₀ 𝕜) where
  toFun g := diagEnd (fluxChar χ g⁻¹)
  map_one' := by rw [inv_one, fluxChar_one, diagEnd_one]
  map_mul' g h := by rw [_root_.mul_inv_rev, fluxChar_mul, mul_comm, diagEnd_mul]

/-- The right translations as units. -/
def rightUnits : G →* (Module.End 𝕜 (Λ →₀ 𝕜))ˣ :=
  (rightHom χ).toHomUnits

/-- The left translations as units. -/
def leftUnits : G →* (Module.End 𝕜 (Λ →₀ 𝕜))ˣ :=
  (leftHom χ).toHomUnits

@[simp]
theorem coe_rightUnits (g : G) :
    (rightUnits χ g : Module.End 𝕜 (Λ →₀ 𝕜)) = diagEnd (fluxChar χ g) :=
  rfl

@[simp]
theorem coe_leftUnits (g : G) :
    (leftUnits χ g : Module.End 𝕜 (Λ →₀ 𝕜)) = diagEnd (fluxChar χ g⁻¹) :=
  rfl

theorem commute_leftUnits_rightUnits (g h : G) :
    Commute (leftUnits χ g) (rightUnits χ h) :=
  Commute.units_of_val <| by
    change diagEnd (fluxChar χ g⁻¹) * diagEnd (fluxChar χ h) =
      diagEnd (fluxChar χ h) * diagEnd (fluxChar χ g⁻¹)
    rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-- The operator raising the flux by `u`: `|l⟩ ↦ |l + u⟩`. -/
def raise : Module.End 𝕜 (Λ →₀ 𝕜) :=
  shiftEnd 𝕜 (· + u)

/-- The operator lowering the flux by `u`. -/
def lower : Module.End 𝕜 (Λ →₀ 𝕜) :=
  shiftEnd 𝕜 (· - u)

@[simp]
theorem raise_single (l : Λ) (c : 𝕜) :
    raise (𝕜 := 𝕜) u (Finsupp.single l c) = Finsupp.single (l + u) c :=
  shiftEnd_single _ _ _

@[simp]
theorem lower_single (l : Λ) (c : 𝕜) :
    lower (𝕜 := 𝕜) u (Finsupp.single l c) = Finsupp.single (l - u) c :=
  shiftEnd_single _ _ _

/-- Raising by `-u` is lowering by `u`. -/
theorem raise_neg {X : Type*} [AddCommGroup X] (u : X) : raise (𝕜 := 𝕜) (-u) = lower u :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [raise_single, lower_single, sub_eq_add_neg]


theorem raise_mul_lower : raise (𝕜 := 𝕜) u * lower u = 1 :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [mul_apply_eq_comp, lower_single, raise_single, sub_add_cancel,
      one_apply_eq_self]

theorem lower_mul_raise : lower (𝕜 := 𝕜) u * raise u = 1 :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [mul_apply_eq_comp, lower_single, raise_single, add_sub_cancel_right,
      one_apply_eq_self]

/-- A diagonal operator of a character and the raising operator: moving the character through
the raising operator multiplies it by its value on the raised flux. -/
theorem diagEnd_fluxChar_mul_raise (g : G) :
    diagEnd (fluxChar χ g) * raise u =
      algebraMap 𝕜 _ (fluxChar χ g u) * raise u * diagEnd (fluxChar χ g) :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [mul_apply_eq_comp, raise_single, diagEnd_single, Module.algebraMap_end_apply,
      Finsupp.smul_single, smul_eq_mul, fluxChar_add]
    congr 1
    ring

/-- **The gauge link of an abelian group in the flux basis**: the flux `l` carries the character
`χ_l`, the link variable raises the flux by `u` and is taken in the one-dimensional
representation `c = χ_u`. For `Λ = ℤ`, `u = 1` and `χ_l = c^l` this is the untruncated link of a
`U(1)` gauge theory (`LGT.AbelianFlux.integerLink`). -/
def gaugeLink {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c) :
    GaugeLink (charRep c) (Module.End 𝕜 (Λ →₀ 𝕜)) :=
  GaugeLink.ofInverse
    (leftUnits χ)
    (rightUnits χ)
    (commute_leftUnits_rightUnits χ)
    (Matrix.of fun _ _ ↦ raise u)
    (Matrix.of fun _ _ ↦ lower u)
    (by
        ext i j : 1
        simp [Matrix.mul_apply, raise_mul_lower])
    (by
        ext i j : 1
        simp [Matrix.mul_apply, lower_mul_raise])
    (fun g ↦ by
        subst hc
        refine Matrix.ext fun i j ↦ ?_
        have h : (liftMatrix (Module.End 𝕜 (Λ →₀ 𝕜)) (charRep (χ (Multiplicative.ofAdd u)) g⁻¹) *
            (Matrix.of fun _ _ ↦ raise u : Matrix Unit Unit (Module.End 𝕜 (Λ →₀ 𝕜)))) i j =
            algebraMap 𝕜 _ (fluxChar χ g⁻¹ u) * raise u := by
          simp [Matrix.mul_apply, fluxChar]
        rw [h]
        change conjAlgEquiv 𝕜 (leftUnits χ g) (raise u) = _
        exact conjAlgEquiv_eq_of_mul_eq (diagEnd_fluxChar_mul_raise χ u g⁻¹))
    (fun g ↦ by
        subst hc
        refine Matrix.ext fun i j ↦ ?_
        have h : ((Matrix.of fun _ _ ↦ raise u : Matrix Unit Unit (Module.End 𝕜 (Λ →₀ 𝕜))) *
            liftMatrix (Module.End 𝕜 (Λ →₀ 𝕜)) (charRep (χ (Multiplicative.ofAdd u)) g)) i j =
            algebraMap 𝕜 _ (fluxChar χ g u) * raise u := by
          simp [Matrix.mul_apply, fluxChar, Algebra.commutes]
        rw [h]
        change conjAlgEquiv 𝕜 (rightUnits χ g) (raise u) = _
        exact conjAlgEquiv_eq_of_mul_eq (diagEnd_fluxChar_mul_raise χ u g))

/-- A diagonal operator in the flux basis. The electric energy of a `U(1)` link is the diagonal
operator of `l ↦ l²`. -/
def fluxOperator (f : Λ → 𝕜) : Module.End 𝕜 (Λ →₀ 𝕜) :=
  diagEnd f

/-- Every diagonal operator in the flux basis commutes with all translations: every function of
the flux is an electric term. -/
theorem fluxOperator_mem_invariants {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
    (f : Λ → 𝕜) : fluxOperator f ∈ (gaugeLink χ u hc).invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun g ↦ ?_, fun g ↦ ?_⟩
  · change diagEnd (fluxChar χ g⁻¹) * diagEnd f = diagEnd f * diagEnd (fluxChar χ g⁻¹)
    rw [diagEnd_mul, diagEnd_mul, mul_comm]
  · change diagEnd (fluxChar χ g) * diagEnd f = diagEnd f * diagEnd (fluxChar χ g)
    rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-- The pairing of integer fluxes with the gauge group through a character `c`: the flux `l`
carries the character `c^l`. -/
def integerPairing (c : G →* 𝕜ˣ) : Multiplicative ℤ →* G →* 𝕜ˣ :=
  zpowersHom (G →* 𝕜ˣ) c

theorem integerPairing_one (c : G →* 𝕜ˣ) : integerPairing c (Multiplicative.ofAdd 1) = c := by
  simp [integerPairing]

/-- **The link of integer flux**: the untruncated link of a `U(1)` gauge theory in the flux
basis. The flux `l ∈ ℤ` carries the character `c^l` and the link variable raises the flux by
one. -/
def integerLink (c : G →* 𝕜ˣ) : GaugeLink (charRep c) (Module.End 𝕜 (ℤ →₀ 𝕜)) :=
  gaugeLink (integerPairing c) 1 (integerPairing_one c)

@[simp]
theorem integerLink_U (c : G →* 𝕜ˣ) :
    (integerLink c).U = Matrix.of fun _ _ ↦ raise (𝕜 := 𝕜) (1 : ℤ) :=
  rfl

@[simp]
theorem integerLink_Urev (c : G →* 𝕜ˣ) :
    (integerLink c).Urev = Matrix.of fun _ _ ↦ lower (𝕜 := 𝕜) (1 : ℤ) :=
  rfl

/-- The pairing of fluxes modulo `M` with the gauge group through a character `c` whose `M`-th
power is trivial: the flux `l` carries the character `c^l`. -/
def zmodPairing (M : ℕ) (c : G →* 𝕜ˣ) (hcM : c ^ M = 1) : Multiplicative (ZMod M) →* G →* 𝕜ˣ :=
  AddMonoidHom.toMultiplicativeLeft <|
    ZMod.lift M ⟨zmultiplesHom (Additive (G →* 𝕜ˣ)) (Additive.ofMul c), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hcM, ofMul_one]⟩

theorem zmodPairing_one (M : ℕ) (c : G →* 𝕜ˣ) (hcM : c ^ M = 1) :
    zmodPairing M c hcM (Multiplicative.ofAdd 1) = c := by
  have h : ((1 : ℤ) : ZMod M) = 1 := Int.cast_one
  change Additive.toMul (ZMod.lift M _ (1 : ZMod M)) = c
  rw [← h, ZMod.lift_coe]
  simp

/-- **The link of flux modulo `M`**: the link of a `ℤ_M` gauge theory in the flux basis, for a
character `c` whose `M`-th power is trivial. Its link space has dimension `M`. -/
def zmodLink (M : ℕ) (c : G →* 𝕜ˣ) (hcM : c ^ M = 1) :
    GaugeLink (charRep c) (Module.End 𝕜 (ZMod M →₀ 𝕜)) :=
  gaugeLink (zmodPairing M c hcM) 1 (zmodPairing_one M c hcM)

end AbelianFlux

end LGT

end
