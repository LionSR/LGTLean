/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Matter
import LGTLean.Net.LadderPhase
import LGTLean.Realization.AbelianFlux

/-!
# Hard-core boson matter with an abelian charge

A matter site with two states, empty and occupied, on which the gauge group acts through a
character `c`: the state of occupation `o` has charge `o - s`, where `s` is a background charge
of the site, and transforms by `c(g)^(o - s)`. The creation operator fills the empty state and
the annihilation operator empties the occupied one.

This is the matter of the lattice Schwinger model in its spin formulation, where the staggered
charge is `Q = n - ½(1 - (-1)^x)`: the background charge `s` is `0` on even and `1` on odd
sites (Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, `eq:Gaussferm`, lines 257–261;
Zohar and Cirac, arXiv:1905.00652v2, `Qdef`, lines 299–326). A boundary electric field is a
further background charge at the first site.

## Main definitions

* `LGT.HardCoreBoson.create`, `LGT.HardCoreBoson.annihilate`, `LGT.HardCoreBoson.number` — the
  operators of a two-state site.
* `LGT.HardCoreBoson.matter` — the matter structure with charge `o - s`.
* `LGT.HardCoreBoson.powNumber` — the operator `u^n`, multiplying the occupied state by `u`.

## Main results

* `LGT.HardCoreBoson.number_mem_invariants` — the number operator is gauge invariant, so a mass
  term is a multiple of it.
* `LGT.HardCoreBoson.isLadder_number_create`, `LGT.HardCoreBoson.isLadder_number_annihilate` —
  `[n, a†] = a†` and `[n, a] = -a`.
* `LGT.HardCoreBoson.isPhased_powNumber_create`, `LGT.HardCoreBoson.isPhased_powNumber_annihilate`
  — `u^n a† = u a† u^n` and `u^n a = u⁻¹ a u^n`.
-/

open Matrix

noncomputable section

namespace LGT

namespace HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G]

variable (𝕜) in
/-- The creation operator of a two-state site: `|empty⟩ ↦ |occupied⟩`, `|occupied⟩ ↦ 0`. -/
def create : Module.End 𝕜 (Bool →₀ 𝕜) :=
  shiftEnd 𝕜 (fun _ ↦ true) * diagEnd fun o ↦ if o then 0 else 1

variable (𝕜) in
/-- The annihilation operator of a two-state site: `|occupied⟩ ↦ |empty⟩`, `|empty⟩ ↦ 0`. -/
def annihilate : Module.End 𝕜 (Bool →₀ 𝕜) :=
  shiftEnd 𝕜 (fun _ ↦ false) * diagEnd fun o ↦ if o then 1 else 0

variable (𝕜) in
/-- The number operator of a two-state site. -/
def number : Module.End 𝕜 (Bool →₀ 𝕜) :=
  diagEnd fun o ↦ if o then 1 else 0

/-- Entrywise verification on the two basis states of a site. -/
theorem ext_site {X Y : Module.End 𝕜 (Bool →₀ 𝕜)}
    (h : ∀ o, X (Finsupp.single o 1) = Y (Finsupp.single o 1)) : X = Y :=
  Finsupp.lhom_ext fun o a ↦ by
    rw [show (Finsupp.single o a : Bool →₀ 𝕜) = a • Finsupp.single o 1 by simp, map_smul,
      map_smul, h]

@[simp]
theorem create_single_false (x : 𝕜) :
    create 𝕜 (Finsupp.single false x) = Finsupp.single true x := by
  simp [create]

@[simp]
theorem create_single_true (x : 𝕜) : create 𝕜 (Finsupp.single true x) = 0 := by
  simp [create]

@[simp]
theorem annihilate_single_true (x : 𝕜) :
    annihilate 𝕜 (Finsupp.single true x) = Finsupp.single false x := by
  simp [annihilate]

@[simp]
theorem annihilate_single_false (x : 𝕜) : annihilate 𝕜 (Finsupp.single false x) = 0 := by
  simp [annihilate]

@[simp]
theorem number_single (o : Bool) (x : 𝕜) :
    number 𝕜 (Finsupp.single o x) = Finsupp.single o (if o then x else 0) := by
  cases o <;> simp [number]

variable (c : G →* 𝕜ˣ) (s : ℤ)

/-- The charge of a state of occupation `o` at a site with background charge `s`. -/
def chargeOf (o : Bool) : ℤ :=
  (if o then 1 else 0) - s

/-- The phase by which the gauge transformation `g` multiplies the state of occupation `o`. -/
def chargeChar (g : G) : Bool → 𝕜 :=
  fun o ↦ ((c g ^ chargeOf s o : 𝕜ˣ) : 𝕜)

theorem chargeChar_true (g : G) :
    chargeChar c s g true = (c g : 𝕜) * chargeChar c s g false := by
  simp only [chargeChar, chargeOf, ite_true, Bool.false_eq_true, ite_false, zero_sub]
  rw [sub_eq_add_neg, zpow_add, zpow_one, Units.val_mul]

/-- The gauge transformations of the matter: `|o⟩ ↦ c(g)^(o - s) |o⟩`. -/
def chargeHom : G →* Module.End 𝕜 (Bool →₀ 𝕜) where
  toFun g := diagEnd (chargeChar c s g)
  map_one' := by
    have : chargeChar c s (1 : G) = 1 := by
      funext o
      simp [chargeChar]
    rw [this, diagEnd_one]
  map_mul' g h := by
    have : chargeChar c s (g * h) = chargeChar c s g * chargeChar c s h := by
      funext o
      simp [chargeChar, mul_zpow]
    rw [this, diagEnd_mul]

/-- The gauge transformations of the matter as units. -/
def chargeUnits : G →* (Module.End 𝕜 (Bool →₀ 𝕜))ˣ :=
  (chargeHom c s).toHomUnits

@[simp]
theorem coe_chargeUnits (g : G) :
    (chargeUnits c s g : Module.End 𝕜 (Bool →₀ 𝕜)) = diagEnd (chargeChar c s g) :=
  rfl

/-- The creation operator raises the charge by one. -/
theorem chargeChar_mul_create (g : G) :
    diagEnd (chargeChar c s g) * create 𝕜 =
      create 𝕜 * algebraMap 𝕜 _ (c g : 𝕜) * diagEnd (chargeChar c s g) :=
  Finsupp.lhom_ext fun o x ↦ by
    cases o
    · simp only [Module.End.mul_apply, create_single_false, diagEnd_single,
        Module.algebraMap_end_apply, Finsupp.smul_single, smul_eq_mul, chargeChar_true]
      congr 1
      ring
    · simp only [Module.End.mul_apply, create_single_true, diagEnd_single,
        Module.algebraMap_end_apply, Finsupp.smul_single, map_zero]

/-- The annihilation operator lowers the charge by one. -/
theorem chargeChar_mul_annihilate (g : G) :
    diagEnd (chargeChar c s g) * annihilate 𝕜 =
      algebraMap 𝕜 _ (c g⁻¹ : 𝕜) * annihilate 𝕜 * diagEnd (chargeChar c s g) :=
  Finsupp.lhom_ext fun o x ↦ by
    cases o
    · simp only [Module.End.mul_apply, annihilate_single_false, diagEnd_single, map_zero]
    · simp only [Module.End.mul_apply, annihilate_single_true, diagEnd_single,
        Module.algebraMap_end_apply, Finsupp.smul_single, smul_eq_mul, chargeChar_true, map_inv]
      congr 1
      rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]

/-- **Hard-core boson matter** with background charge `s`, for the character `c`: the state of
occupation `o` has charge `o - s`. Source: arXiv:1905.00652v2, `Qdef`, lines 299–326. -/
def matter : Matter (AbelianFlux.charRep c) (Module.End 𝕜 (Bool →₀ 𝕜)) where
  charge := chargeUnits c s
  ψ := fun _ ↦ annihilate 𝕜
  ψdag := fun _ ↦ create 𝕜
  charge_ψdag g := by
    funext i
    have h : ((fun _ : Unit ↦ create 𝕜) ᵥ*
        liftMatrix (Module.End 𝕜 (Bool →₀ 𝕜)) (AbelianFlux.charRep c g)) i =
        create 𝕜 * algebraMap 𝕜 _ (c g : 𝕜) := by
      simp [Matrix.vecMul, dotProduct]
    rw [h]
    exact conjAlgEquiv_eq_of_mul_eq (chargeChar_mul_create c s g)
  charge_ψ g := by
    funext i
    have h : (liftMatrix (Module.End 𝕜 (Bool →₀ 𝕜)) (AbelianFlux.charRep c g⁻¹) *ᵥ
        fun _ : Unit ↦ annihilate 𝕜) i = algebraMap 𝕜 _ (c g⁻¹ : 𝕜) * annihilate 𝕜 := by
      simp [Matrix.mulVec, dotProduct]
    rw [h]
    exact conjAlgEquiv_eq_of_mul_eq (chargeChar_mul_annihilate c s g)

/-- The number operator commutes with the gauge transformations. -/
theorem number_mem_invariants : number 𝕜 ∈ (matter c s).invariants := by
  refine (Matter.mem_invariants_iff _).mpr fun g ↦ ?_
  change diagEnd (chargeChar c s g) * diagEnd _ = diagEnd _ * diagEnd (chargeChar c s g)
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-! ### Ladder and phase relations of the site -/

/-- **The number operator raises by one under creation**: `[n, a†] = a†`. Source:
arXiv:1607.08121, lines 1768–1774. -/
theorem isLadder_number_create : IsLadder (number 𝕜) (1 : 𝕜) (create 𝕜) := by
  unfold IsLadder
  exact ext_site fun o ↦ by cases o <;> simp

/-- The number operator lowers by one under annihilation: `[n, a] = -a`. -/
theorem isLadder_number_annihilate : IsLadder (number 𝕜) (-1 : 𝕜) (annihilate 𝕜) := by
  unfold IsLadder
  exact ext_site fun o ↦ by cases o <;> simp

variable (𝕜) in
/-- **The operator `u^n` of a two-state site**: `|empty⟩ ↦ |empty⟩`, `|occupied⟩ ↦ u |occupied⟩`.
For `u = e^{iα}` it is `e^{iα ψ†ψ}`, the phase `V_{W'}` of the source. Source: arXiv:1607.08121,
lines 1328 and 1812–1819. -/
def powNumber (u : 𝕜) : Module.End 𝕜 (Bool →₀ 𝕜) :=
  diagEnd fun o ↦ if o then u else 1

/-- `u^n u'^n = (u u')^n`. -/
theorem powNumber_mul_powNumber (u u' : 𝕜) :
    powNumber 𝕜 u * powNumber 𝕜 u' = powNumber 𝕜 (u * u') := by
  rw [powNumber, powNumber, powNumber, diagEnd_mul]
  congr 1
  funext o
  cases o <;> simp

/-- `1^n = 1`. -/
theorem powNumber_one : powNumber 𝕜 1 = 1 := by
  rw [powNumber, ← diagEnd_one]
  congr 1
  funext o
  cases o <;> rfl

/-- `u^n a† = u a† u^n`. -/
theorem isPhased_powNumber_create (u : 𝕜) : IsPhased (powNumber 𝕜 u) u (create 𝕜) := by
  unfold IsPhased
  exact ext_site fun o ↦ by cases o <;> simp [powNumber]

/-- `u^n a = u' a u^n` when `u' u = 1`. -/
theorem isPhased_powNumber_annihilate {u u' : 𝕜} (h : u' * u = 1) :
    IsPhased (powNumber 𝕜 u) u' (annihilate 𝕜) := by
  unfold IsPhased
  exact ext_site fun o ↦ by cases o <;> simp [powNumber, h]

end HardCoreBoson

end LGT

end
