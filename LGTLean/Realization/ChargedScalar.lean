/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.MonomialFamily
import LGTLean.Realization.BosonMatter

/-!
# A charged scalar field with particles and antiparticles

A matter site with two bosonic modes, `a` for particles and `b` for antiparticles, with the charges
`1` and `-1`: the state of `m` particles and `n` antiparticles has charge `m - n - s`, where `s` is
a background charge. The matter field is

`φ = a + b†`, `φ† = a† + b`:

`φ` lowers the charge by one, by annihilating a particle or creating an antiparticle. Both
occupations are unbounded. The density of the field contains pair creation and annihilation,
`φ† φ = a† a + b† b + 1 + (a† b† + b a)` (`LGT.ChargedScalar.phiDag_mul_phi`), so that a mass term
`φ† φ` is not a function of the occupations. The pair operator `a† b† + b a` is gauge invariant.

For a scalar field of frozen radius see `LGTLean/Realization/ScalarMatter.lean`.

Source: Chanda, Zakrzewski, Lewenstein and Tagliacozzo, arXiv:1909.12657v3, `supple_bsm_jz.tex`,
lines 62–66 for the field (`φ_j = (a_j + b_j†) / √2`; the factor is left out here), line 90 for the
names, lines 97–101 for the gauge transformations and lines 108–111 for the charge
`a† a - b† b`.

## Main definitions

* `LGT.ChargedScalar.create`, `LGT.ChargedScalar.destroy` — the two terms of `φ†` and of `φ`.
* `LGT.ChargedScalar.matter` — the matter site.
* `LGT.ChargedScalar.pair` — the operator `a† b† + b a`.

## Main results

* `LGT.ChargedScalar.phiDag_mul_phi` — the density `φ† φ`.
* `LGT.ChargedScalar.pair_mem_invariants` — `a† b† + b a` is gauge invariant.
* `LGT.ChargedScalar.isAdjointPair_create_destroy`, `LGT.ChargedScalar.isAdjointPair_pair` — the
  terms as adjoint monomial operators.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open Boson BosonMatter

/-- The two terms of `φ† = a† + b`: the creation of a particle, for `true`, and the annihilation of
an antiparticle, for `false`. The mode `true` is that of the particles. -/
def create : Bool → Module.End ℂ (Fock Bool)
  | true => cr true
  | false => an false

/-- The two terms of `φ = a + b†`: the annihilation of a particle, for `true`, and the creation of
an antiparticle, for `false`. -/
def destroy : Bool → Module.End ℂ (Fock Bool)
  | true => an true
  | false => cr false

/-- The occupations after an operator `create σ`. -/
def up : Bool → (Bool → ℕ) → Bool → ℕ
  | true, n => n + e true
  | false, n => n - e false

/-- The occupations after an operator `destroy σ`. -/
def down : Bool → (Bool → ℕ) → Bool → ℕ
  | true, n => n - e true
  | false, n => n + e false

/-- The coefficients of the operators `create σ`. -/
def upAmp : Bool → (Bool → ℕ) → ℂ
  | true, n => Boson.sq (n true + 1)
  | false, n => Boson.sq (n false)

/-- The coefficients of the operators `destroy σ`. -/
def downAmp : Bool → (Bool → ℕ) → ℂ
  | true, n => Boson.sq (n true)
  | false, n => Boson.sq (n false + 1)

/-- **The terms of `φ†` and `φ` are adjoint monomial operators.** -/
theorem isAdjointPair_create_destroy (σ : Bool) :
    IsAdjointPair (Finsupp.basisSingleOne (R := ℂ)) (create σ) (destroy σ) (upAmp σ) (downAmp σ)
      (up σ) (down σ) := by
  cases σ
  · exact (isAdjointPair_cr_an false).symm
  · exact isAdjointPair_cr_an true

/-- The pair operator `a† b† + b a`. -/
def pair : Module.End ℂ (Fock Bool) :=
  cr true * cr false + an false * an true

/-- **The creation and the annihilation of a pair are adjoint monomial operators.** -/
theorem isAdjointPair_pair :
    IsAdjointPair (Finsupp.basisSingleOne (R := ℂ)) (cr true * cr false) (an false * an true)
      (fun n : Bool → ℕ ↦ Boson.sq (n false + 1) * Boson.sq (n true + 1))
      (fun n ↦ Boson.sq (n true) * Boson.sq (n false)) (fun n ↦ n + e false + e true)
      (fun n ↦ n - e true - e false) := by
  convert (isAdjointPair_cr_an true).mul (isAdjointPair_cr_an false) using 1 <;>
    · funext n
      simp

section Matter

variable {G : Type*} [Group G] (c : G →* ℂˣ) (s : ℤ)

/-- The charges of the modes: `1` for particles and `-1` for antiparticles. -/
def charge : Bool → ℤ
  | true => 1
  | false => -1

/-- The gauge transformation of the terms of `φ†`. -/
theorem chargeHom_mul_create (g : G) (σ : Bool) :
    chargeHom c charge s g * create σ =
      create σ * algebraMap ℂ _ (c g : ℂ) * chargeHom c charge s g := by
  cases σ
  · refine (chargeHom_mul_an c charge s g false).trans ?_
    rw [Algebra.commutes]
    simp [charge, create]
  · simpa [charge, create] using chargeHom_mul_cr c charge s g true

/-- The gauge transformation of the terms of `φ`. -/
theorem chargeHom_mul_destroy (g : G) (σ : Bool) :
    chargeHom c charge s g * destroy σ =
      algebraMap ℂ _ ((c g⁻¹ : ℂˣ) : ℂ) * destroy σ * chargeHom c charge s g := by
  cases σ
  · refine (chargeHom_mul_cr c charge s g false).trans ?_
    rw [← Algebra.commutes]
    simp [charge, destroy]
  · simpa [charge, destroy] using chargeHom_mul_an c charge s g true

/-- **The charged scalar field** with background charge `s`, for the character `c`: the state of `m`
particles and `n` antiparticles has charge `m - n - s`, and the matter field is `φ = a + b†`.
Source: arXiv:1909.12657v3, `supple_bsm_jz.tex`, lines 62–66 and 97–101. -/
def matter : Matter (AbelianFlux.charRep c) (Module.End ℂ (Fock Bool)) where
  charge := (chargeHom c charge s).toHomUnits
  ψ := fun _ ↦ ∑ σ, destroy σ
  ψdag := fun _ ↦ ∑ σ, create σ
  charge_ψdag g := by
    funext i
    have h : ((fun _ : Unit ↦ ∑ σ, create σ) ᵥ*
        liftMatrix (Module.End ℂ (Fock Bool)) (AbelianFlux.charRep c g)) i =
        (∑ σ, create σ) * algebraMap ℂ _ (c g : ℂ) := by
      simp [Matrix.vecMul, dotProduct]
    rw [h]
    refine conjAlgEquiv_eq_of_mul_eq ?_
    change chargeHom c charge s g * _ = _ * chargeHom c charge s g
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ chargeHom_mul_create c s g σ
  charge_ψ g := by
    funext i
    have h : (liftMatrix (Module.End ℂ (Fock Bool)) (AbelianFlux.charRep c g⁻¹) *ᵥ
        fun _ : Unit ↦ ∑ σ, destroy σ) i =
          algebraMap ℂ _ ((c g⁻¹ : ℂˣ) : ℂ) * ∑ σ, destroy σ := by
      simp [Matrix.mulVec, dotProduct]
    rw [h]
    refine conjAlgEquiv_eq_of_mul_eq ?_
    change chargeHom c charge s g * _ = _ * chargeHom c charge s g
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ chargeHom_mul_destroy c s g σ

/-- **The density of the field**: `φ† φ = a† a + b† b + 1 + (a† b† + b a)`. -/
theorem phiDag_mul_phi : (matter c s).ψdag () * (matter c s).ψ () =
    diagEnd (fun n ↦ (n true : ℂ) + n false + 1) + pair := by
  have h : diagEnd (fun n : Bool → ℕ ↦ (n true : ℂ) + n false + 1) =
      cr true * an true + an false * cr false := by
    rw [cr_mul_an, an_mul_cr, num, ← diagEnd_add]
    exact congrArg _ (funext fun n ↦ add_assoc _ _ _)
  change (∑ σ, create σ) * ∑ σ, destroy σ = _
  rw [h, Fintype.sum_bool, Fintype.sum_bool, pair]
  simp only [create, destroy, add_mul, mul_add]
  abel

/-- Functions of the two occupations are gauge invariant. -/
theorem diagEnd_mem_invariants (f : (Bool → ℕ) → ℂ) : diagEnd f ∈ (matter c s).invariants :=
  (Matter.mem_invariants_iff _).mpr (commute_diagEnd c charge s f)

/-- **The pair operator is gauge invariant.** -/
theorem pair_mem_invariants : pair ∈ (matter c s).invariants := by
  refine (Matter.mem_invariants_iff _).mpr fun g ↦ ?_
  have h1 : ∀ n : Bool → ℕ, chargeChar c charge s g (n + e false + e true) =
      chargeChar c charge s g n := fun n ↦ by
    simp [chargeChar_add_e, charge]
  refine (Commute.add_right ?_ ?_ :
    Commute (chargeHom c charge s g) (cr true * cr false + an false * an true))
  · change diagEnd (chargeChar c charge s g) * (cr true * cr false) =
      cr true * cr false * diagEnd (chargeChar c charge s g)
    rw [← mul_assoc, diagEnd_mul_cr, mul_assoc, diagEnd_mul_cr, ← mul_assoc]
    simp only [h1]
  · change diagEnd (chargeChar c charge s g) * (an false * an true) =
      an false * an true * diagEnd (chargeChar c charge s g)
    refine Finsupp.lhom_ext fun n z ↦ ?_
    simp only [mul_apply_eq_comp, an_single, diagEnd_single]
    by_cases ht : n true = 0
    · simp [ht]
    by_cases hf : n false = 0
    · simp [hf]
    have h2 : n - e true - e false + e false + e true = n := by
      rw [sub_e_add_e (by simpa using hf), sub_e_add_e ht]
    rw [← h1 (n - e true - e false), h2]
    congr 1
    ring

end Matter

end ChargedScalar

end LGT

end

namespace LGT.Boson

/-- The number of particles in both modes. -/
def level (n : Bool → ℕ) : ℝ := n true + n false

theorem level_nonneg (n : Bool → ℕ) : 0 ≤ level n := by unfold level; positivity

end LGT.Boson
