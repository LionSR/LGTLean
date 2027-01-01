/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Matter
import LGTLean.Net.Leakage.Monomial
import LGTLean.Realization.AbelianFlux
import LGTLean.Realization.Boson

/-!
# Boson matter with an abelian charge

A matter site with bosonic modes `ι`, on which the gauge group acts through a character `c`: the
modes carry integer charges `q_i`, the state `|n⟩` has charge `Σ_i q_i n_i - s`, where `s` is a
background charge of the site, and transforms by `c(g)` to this power
(`LGT.BosonMatter.chargeHom`). The operators `a†_i` and `a_i` change the charge by `q_i` and `-q_i`,
and every function of the occupations is gauge invariant, for instance a mass term `m n` or a
repulsion `U n²`.

With one mode of charge `1` the state of `n` bosons has charge `n - s`, and the matter field is the
annihilation operator `a` of the mode (`LGT.BosonMatter.matter`). The occupation is unbounded; for
at most one boson see `LGTLean/Realization/HardCoreBoson.lean`, and for a scalar field of frozen
radius, whose charge may be negative, `LGTLean/Realization/ScalarMatter.lean`. Two modes with the
charges `1` and `-1` give the charged scalar field of
`LGTLean/Realization/ChargedScalar.lean`.

## Main definitions

* `LGT.BosonMatter.chargeHom` — the gauge transformations of modes with integer charges.
* `LGT.BosonMatter.matter` — the matter site with one mode.

## Main results

* `LGT.BosonMatter.chargeHom_mul_cr`, `LGT.BosonMatter.chargeHom_mul_an` — the charges of the
  creation and annihilation operators.
* `LGT.BosonMatter.commute_diagEnd`, `LGT.BosonMatter.diagEnd_mem_invariants` — functions of the
  occupations are gauge invariant.
* `LGT.Boson.isAdjointPair_cr_an` — `a†_i` and `a_i` are adjoint monomial operators.
-/

open Matrix

noncomputable section

namespace LGT

/-- **The creation and annihilation operators of a mode are adjoint monomial operators**, with the
coefficients `√(n_i + 1)` and `√n_i`. -/
theorem Boson.isAdjointPair_cr_an {ι : Type*} [DecidableEq ι] (i : ι) :
    ManyBody.IsAdjointPair (Finsupp.basisSingleOne (R := ℂ)) (Boson.cr i) (Boson.an i)
      (fun n : ι → ℕ ↦ Boson.sq (n i + 1)) (fun n ↦ Boson.sq (n i)) (· + Boson.e i)
      (· - Boson.e i) where
  left n := by simp [Boson.cr_single]
  right n := by simp [Boson.an_single]
  left_inv n _ := ⟨Boson.add_e_sub_e i n, by
    rw [Pi.add_apply, Boson.e_self]
    exact (Complex.conj_ofReal _).symm⟩
  right_inv n hn := by
    have h : n i ≠ 0 := fun h ↦ hn (by simp [h])
    refine ⟨Boson.sub_e_add_e h, ?_⟩
    rw [Pi.sub_apply, Boson.e_self, Nat.sub_one_add_one h]
    exact (Complex.conj_ofReal _).symm

namespace BosonMatter

open Boson

section Charge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] (c : G →* ℂˣ) (q : ι → ℤ)
  (s : ℤ)

omit [DecidableEq ι] in
/-- The phase by which the gauge transformation `g` multiplies the state with the occupations `n`:
the character `c(g)` to the power of the charge `Σ_i q_i n_i - s`. -/
def chargeChar (g : G) (n : ι → ℕ) : ℂ :=
  ((c g ^ (∑ i, q i * (n i : ℤ) - s) : ℂˣ) : ℂ)

theorem chargeChar_add_e (g : G) (n : ι → ℕ) (i : ι) :
    chargeChar c q s g (n + e i) = ((c g ^ q i : ℂˣ) : ℂ) * chargeChar c q s g n := by
  rw [chargeChar, chargeChar, ← Units.val_mul, ← _root_.zpow_add]
  congr 2
  have h : ∑ j, q j * ((n + e i) j : ℤ) = ∑ j, q j * (n j : ℤ) + q i := by
    simp [mul_add, Finset.sum_add_distrib, e, Pi.single_apply]
  rw [h]
  ring

omit [DecidableEq ι] in
/-- The gauge transformations of the modes: `|n⟩ ↦ c(g)^(Σ_i q_i n_i - s) |n⟩`. -/
def chargeHom : G →* Module.End ℂ (Fock ι) where
  toFun g := diagEnd (chargeChar c q s g)
  map_one' := by
    rw [show chargeChar c q s (1 : G) = 1 from funext fun n ↦ by simp [chargeChar], diagEnd_one]
  map_mul' g h := by
    rw [diagEnd_mul]
    exact congrArg _ (funext fun n ↦ by simp [chargeChar, mul_zpow])

/-- The creation operator of the mode `i` raises the charge by `q_i`. -/
theorem chargeHom_mul_cr (g : G) (i : ι) :
    chargeHom c q s g * cr i =
      cr i * algebraMap ℂ _ ((c g ^ q i : ℂˣ) : ℂ) * chargeHom c q s g := by
  change diagEnd (chargeChar c q s g) * cr i = _ * diagEnd (chargeChar c q s g)
  rw [diagEnd_mul_cr, mul_assoc]
  refine congrArg _ (Finsupp.lhom_ext fun n z ↦ ?_)
  rw [mul_apply_eq_comp, diagEnd_single, diagEnd_single, Module.algebraMap_end_apply,
    Finsupp.smul_single, chargeChar_add_e, smul_eq_mul, mul_assoc]

/-- The annihilation operator of the mode `i` lowers the charge by `q_i`. -/
theorem chargeHom_mul_an (g : G) (i : ι) :
    chargeHom c q s g * an i =
      algebraMap ℂ _ ((c g⁻¹ ^ q i : ℂˣ) : ℂ) * an i * chargeHom c q s g := by
  change diagEnd (chargeChar c q s g) * an i = _ * diagEnd (chargeChar c q s g)
  exact Finsupp.lhom_ext fun n z ↦ by
    simp only [mul_apply_eq_comp, an_single, diagEnd_single, Module.algebraMap_end_apply,
      Finsupp.smul_single, smul_eq_mul]
    by_cases h : n i = 0
    · simp [h]
    · have h1 := chargeChar_add_e c q s g (n - e i) i
      rw [sub_e_add_e h] at h1
      rw [h1, map_inv, _root_.inv_zpow]
      congr 1
      rw [mul_assoc, mul_left_comm (Boson.sq _) ((c g ^ q i : ℂˣ) : ℂ), Units.inv_mul_cancel_left,
        mul_left_comm]

omit [DecidableEq ι] in
/-- Functions of the occupations commute with the gauge transformations. -/
theorem commute_diagEnd (f : (ι → ℕ) → ℂ) (g : G) : Commute (chargeHom c q s g) (diagEnd f) := by
  change diagEnd (chargeChar c q s g) * diagEnd f = diagEnd f * diagEnd (chargeChar c q s g)
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

end Charge

variable {G : Type*} [Group G] (c : G →* ℂˣ) (s : ℤ)

/-- **Boson matter** with background charge `s`, for the character `c`: the state of `n` bosons has
charge `n - s`, and the matter field is the annihilation operator. -/
def matter : Matter (AbelianFlux.charRep c) (Module.End ℂ (Fock Unit)) where
  charge := (chargeHom c (1 : Unit → ℤ) s).toHomUnits
  ψ := fun _ ↦ an ()
  ψdag := fun _ ↦ cr ()
  charge_ψdag g := by
    funext i
    have h : ((fun _ : Unit ↦ cr ()) ᵥ*
        liftMatrix (Module.End ℂ (Fock Unit)) (AbelianFlux.charRep c g)) i =
        cr () * algebraMap ℂ _ (c g : ℂ) := by
      simp [Matrix.vecMul, dotProduct]
    rw [h]
    exact conjAlgEquiv_eq_of_mul_eq (by simpa using chargeHom_mul_cr c (1 : Unit → ℤ) s g ())
  charge_ψ g := by
    funext i
    have h : (liftMatrix (Module.End ℂ (Fock Unit)) (AbelianFlux.charRep c g⁻¹) *ᵥ
        fun _ : Unit ↦ an ()) i = algebraMap ℂ _ ((c g⁻¹ : ℂˣ) : ℂ) * an () := by
      simp [Matrix.mulVec, dotProduct]
    rw [h]
    exact conjAlgEquiv_eq_of_mul_eq (by simpa using chargeHom_mul_an c (1 : Unit → ℤ) s g ())

/-- **Functions of the occupation are gauge invariant.** -/
theorem diagEnd_mem_invariants (f : (Unit → ℕ) → ℂ) : diagEnd f ∈ (matter c s).invariants :=
  (Matter.mem_invariants_iff _).mpr (commute_diagEnd c 1 s f)

end BosonMatter

end LGT

end
