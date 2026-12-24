/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Matter
import LGTLean.Realization.AbelianFlux
import LGTLean.Realization.Boson

/-!
# Boson matter with an abelian charge

A matter site with one bosonic mode, on which the gauge group acts through a character `c`: the
state `|n⟩` of `n` bosons has charge `n - s`, where `s` is a background charge of the site, and
transforms by `c(g)^(n - s)`. The matter field is the annihilation operator `a` of the mode
(`LGT.Boson.an`). The occupation is unbounded; for at most one boson see
`LGTLean/Realization/HardCoreBoson.lean`, and for a scalar field of frozen radius, whose charge may
be negative, `LGTLean/Realization/ScalarMatter.lean`. Every function of the occupation is gauge
invariant, for instance a mass term `m n` or a repulsion `U n²`.

## Main definitions

* `LGT.BosonMatter.matter` — the matter site.

## Main results

* `LGT.BosonMatter.diagEnd_mem_invariants` — functions of the occupation are gauge invariant.
-/

open Matrix

noncomputable section

namespace LGT

namespace BosonMatter

open Boson

variable {G : Type*} [Group G] (c : G →* ℂˣ) (s : ℤ)

/-- The phase by which the gauge transformation `g` multiplies the state of `n` bosons. -/
def chargeChar (g : G) (n : Unit → ℕ) : ℂ :=
  ((c g ^ ((n () : ℤ) - s) : ℂˣ) : ℂ)

theorem chargeChar_add_e (g : G) (n : Unit → ℕ) :
    chargeChar c s g (n + e ()) = (c g : ℂ) * chargeChar c s g n := by
  rw [chargeChar, chargeChar, ← Units.val_mul, ← zpow_one_add]
  congr 3
  rw [Pi.add_apply, e_self]
  push_cast
  ring

/-- The gauge transformations of the matter: `|n⟩ ↦ c(g)^(n - s) |n⟩`. -/
def chargeHom : G →* Module.End ℂ (Fock Unit) where
  toFun g := diagEnd (chargeChar c s g)
  map_one' := by
    rw [show chargeChar c s (1 : G) = 1 from funext fun n ↦ by simp [chargeChar], diagEnd_one]
  map_mul' g h := by
    rw [diagEnd_mul]
    exact congrArg _ (funext fun n ↦ by simp [chargeChar, mul_zpow])

/-- The creation operator raises the charge by one. -/
theorem chargeChar_mul_cr (g : G) :
    diagEnd (chargeChar c s g) * cr () =
      cr () * algebraMap ℂ _ (c g : ℂ) * diagEnd (chargeChar c s g) := by
  rw [diagEnd_mul_cr, mul_assoc]
  refine congrArg _ (Finsupp.lhom_ext fun n z ↦ ?_)
  rw [mul_apply_eq_comp, diagEnd_single, diagEnd_single, Module.algebraMap_end_apply,
    Finsupp.smul_single, chargeChar_add_e, smul_eq_mul, mul_assoc]

/-- The annihilation operator lowers the charge by one. -/
theorem chargeChar_mul_an (g : G) :
    diagEnd (chargeChar c s g) * an () =
      algebraMap ℂ _ ((c g⁻¹ : ℂˣ) : ℂ) * an () * diagEnd (chargeChar c s g) :=
  Finsupp.lhom_ext fun n z ↦ by
    simp only [mul_apply_eq_comp, an_single, diagEnd_single, Module.algebraMap_end_apply,
      Finsupp.smul_single, smul_eq_mul]
    by_cases h : n () = 0
    · simp [h]
    · have h1 := chargeChar_add_e c s g (n - e ())
      rw [sub_e_add_e h] at h1
      rw [h1, map_inv]
      congr 1
      rw [mul_assoc, mul_left_comm (Boson.sq _) (c g : ℂ), Units.inv_mul_cancel_left, mul_left_comm]

/-- **Boson matter** with background charge `s`, for the character `c`: the state of `n` bosons has
charge `n - s`, and the matter field is the annihilation operator. -/
def matter : Matter (AbelianFlux.charRep c) (Module.End ℂ (Fock Unit)) where
  charge := (chargeHom c s).toHomUnits
  ψ := fun _ ↦ an ()
  ψdag := fun _ ↦ cr ()
  charge_ψdag g := by
    funext i
    have h : ((fun _ : Unit ↦ cr ()) ᵥ*
        liftMatrix (Module.End ℂ (Fock Unit)) (AbelianFlux.charRep c g)) i =
        cr () * algebraMap ℂ _ (c g : ℂ) := by
      simp [Matrix.vecMul, dotProduct]
    rw [h]
    exact conjAlgEquiv_eq_of_mul_eq (chargeChar_mul_cr c s g)
  charge_ψ g := by
    funext i
    have h : (liftMatrix (Module.End ℂ (Fock Unit)) (AbelianFlux.charRep c g⁻¹) *ᵥ
        fun _ : Unit ↦ an ()) i = algebraMap ℂ _ ((c g⁻¹ : ℂˣ) : ℂ) * an () := by
      simp [Matrix.mulVec, dotProduct]
    rw [h]
    exact conjAlgEquiv_eq_of_mul_eq (chargeChar_mul_an c s g)

/-- **Functions of the occupation are gauge invariant.** -/
theorem diagEnd_mem_invariants (f : (Unit → ℕ) → ℂ) : diagEnd f ∈ (matter c s).invariants := by
  refine (Matter.mem_invariants_iff _).mpr fun g ↦ ?_
  change diagEnd (chargeChar c s g) * diagEnd f = diagEnd f * diagEnd (chargeChar c s g)
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

end BosonMatter

end LGT

end
