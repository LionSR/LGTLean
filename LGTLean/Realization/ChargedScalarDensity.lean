/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ChargedScalar

/-!
# The densities of a charged scalar field and of its momentum

For the field `φ = a + b†` of `LGTLean/Realization/ChargedScalar.lean`, with the conjugate momentum
`π = i (a† - b)`, the two densities are

* `φ† φ = N + 1 + (a† b† + b a)` (`LGT.ChargedScalar.density_eq`),
* `π† π = N + 1 - (a† b† + b a)` (`LGT.ChargedScalar.momentumDensity_eq`),

with the number `N = a† a + b† b` of particles and antiparticles. Hence a kinetic energy `κ π† π`
and a mass term `M φ† φ` together are `(κ + M) (N + 1) + (M - κ) (a† b† + b a)`
(`LGT.ChargedScalar.smul_momentumDensity_add_smul_density`). The square `(φ† φ)²` changes the
occupations by up to two pairs, with coefficients that are quadratic in the occupations. It is
written here as a sum of adjoint pairs of monomial operators (`LGT.ChargedScalar.density_sq_eq`).

Source for the momentum: Chanda, Zakrzewski, Lewenstein and Tagliacozzo, arXiv:1909.12657v3,
`supple_bsm_jz.tex`, lines 62–66, where both fields have an additional factor `1 / √2`. The quartic
term is not in this source.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open Boson BosonMatter

/-- **The density** `φ† φ` of the field `φ = a + b†`. -/
def density : Module.End ℂ (Fock Bool) := (∑ σ, create σ) * ∑ σ, destroy σ

/-- **The density of the momentum** `π† π`, for `π = i (a† - b)`. -/
def momentumDensity : Module.End ℂ (Fock Bool) :=
  (cr false - an true) * (an false - cr true)

/-- The density in the operators of the matter site. -/
theorem density_eq_matter {G : Type*} [Group G] (c : G →* ℂˣ) (s : ℤ) :
    density = (matter c s).ψdag () * (matter c s).ψ () := rfl

theorem density_eq : density = diagEnd (fun n ↦ (n true : ℂ) + n false + 1) + pair :=
  phiDag_mul_phi (1 : Unit →* ℂˣ) 0

theorem momentumDensity_eq :
    momentumDensity = diagEnd (fun n ↦ (n true : ℂ) + n false + 1) - pair := by
  have h : diagEnd (fun n : Bool → ℕ ↦ (n true : ℂ) + n false + 1) =
      an true * cr true + cr false * an false := by
    rw [cr_mul_an, an_mul_cr, num, ← diagEnd_add]
    exact congrArg _ (funext fun n ↦ add_right_comm _ _ _)
  rw [momentumDensity, h, pair, sub_mul, mul_sub, mul_sub, cr_mul_cr false true,
    an_mul_an true false]
  abel

/-- **The kinetic and the mass term together**, in the occupations and the pair operator. -/
theorem smul_momentumDensity_add_smul_density (κ M : ℝ) :
    (κ : ℂ) • momentumDensity + (M : ℂ) • density =
      diagEnd (fun n ↦ (((κ + M) * (n true + n false + 1) : ℝ) : ℂ)) +
        ((M - κ : ℝ) : ℂ) • pair := by
  have h : diagEnd (fun n : Bool → ℕ ↦ (((κ + M) * (n true + n false + 1) : ℝ) : ℂ)) =
      ((κ + M : ℝ) : ℂ) • diagEnd fun n ↦ (n true : ℂ) + n false + 1 :=
    Finsupp.lhom_ext fun n z ↦ by
      rw [LinearMap.smul_apply, diagEnd_single, diagEnd_single, Finsupp.smul_single, smul_eq_mul]
      push_cast
      ring_nf
  rw [h, density_eq, momentumDensity_eq]
  push_cast
  module

/-- The density is gauge invariant. -/
theorem density_mem_invariants {G : Type*} [Group G] (c : G →* ℂˣ) (s : ℤ) :
    density ∈ (matter c s).invariants :=
  density_eq ▸ Subalgebra.add_mem _ (diagEnd_mem_invariants c s _) (pair_mem_invariants c s)

/-! ### The density as a sum of monomial operators -/

/-- The three terms of the density: `N + 1`, the creation and the annihilation of a pair. -/
def densityTerm : Option Bool → Module.End ℂ (Fock Bool)
  | none => diagEnd fun n ↦ (n true : ℂ) + n false + 1
  | some true => cr true * cr false
  | some false => an false * an true

/-- The coefficients of the terms of the density. -/
def densityAmp : Option Bool → (Bool → ℕ) → ℂ
  | none, n => n true + n false + 1
  | some true, n => Boson.sq (n false + 1) * Boson.sq (n true + 1)
  | some false, n => Boson.sq (n true) * Boson.sq (n false)

/-- The occupations after a term of the density. -/
def densityCfg : Option Bool → (Bool → ℕ) → Bool → ℕ
  | none, n => n
  | some true, n => n + e false + e true
  | some false, n => n - e true - e false

theorem density_eq_sum : density = ∑ i, densityTerm i := by
  rw [density_eq, Fintype.sum_option, Fintype.sum_bool]
  rfl

theorem density_eq_sum_map_not : density = ∑ i, densityTerm (Option.map not i) := by
  rw [density_eq, Fintype.sum_option, Fintype.sum_bool, pair, add_comm (cr true * cr false)]
  rfl

/-- The terms of the density are adjoint to each other in pairs. -/
theorem isAdjointPair_densityTerm (i : Option Bool) :
    IsAdjointPair (Finsupp.basisSingleOne (R := ℂ)) (densityTerm i)
      (densityTerm (Option.map not i)) (densityAmp i) (densityAmp (Option.map not i))
      (densityCfg i) (densityCfg (Option.map not i)) := by
  rcases i with - | - | -
  · have h : ∀ n : Bool → ℕ, densityAmp none n = star (densityAmp none n) := fun n ↦ by
      simp [densityAmp]
    exact ⟨fun n ↦ by simp [densityTerm, densityAmp, densityCfg, diagEnd_single],
      fun n ↦ by simp [densityTerm, densityAmp, densityCfg, diagEnd_single],
      fun n _ ↦ ⟨rfl, h n⟩, fun n _ ↦ ⟨rfl, h n⟩⟩
  · exact isAdjointPair_pair.symm
  · exact isAdjointPair_pair

/-- **The square of the density as a sum of adjoint pairs of monomial operators.** -/
theorem density_sq_eq : density ^ 2 = ∑ j : Option Bool × Option Bool,
    ((1 / 2 : ℂ) • (densityTerm j.1 * densityTerm j.2) +
      (1 / 2 : ℂ) • (densityTerm (Option.map not j.2) * densityTerm (Option.map not j.1))) := by
  have h1 : ∑ j : Option Bool × Option Bool, densityTerm j.1 * densityTerm j.2 = density ^ 2 := by
    rw [_root_.sq, density_eq_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have h2 : ∑ j : Option Bool × Option Bool,
      densityTerm (Option.map not j.2) * densityTerm (Option.map not j.1) = density ^ 2 := by
    rw [_root_.sq, density_eq_sum_map_not, Finset.sum_mul_sum, Fintype.sum_prod_type,
      Finset.sum_comm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h1, h2, ← add_smul,
    add_halves, one_smul]

end ChargedScalar

end LGT

end
