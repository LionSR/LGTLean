/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargePlane

/-!
# The energy of states with static charges as a sum of local energies

Consider `H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v` on the `L × L` torus, where `A_v` is the
product of the `X_e` at the vertex `v`, and static charges `s` are given eigenvalues
`A_v = s_v = ±1`. For `L ≥ 3` the energy of a normalized eigenvector with the charges `s` is
`Σ_u e(u) - J Σ_v s_v`, where `e(u)` is the mean of the terms of the two links and of the
plaquette at the vertex `u`; it is written as the energy at the origin of the state translated by
`-u` (`LGT.Z2.energy_eq_sum`). For `κ ≥ 0` the lowest energy with static charges is at least that
without charges, apart from the term with the `A_v` (`LGT.Z2.energy_one_le`): the absolute values of
the coefficients of a state with charges, in the basis of the configurations of the links, are those
of a state without charges whose energy is not larger.

## Main definitions

* `LGT.Z2.originEnergy` — the energy of the terms at the origin, as a function of the means.
* `LGT.Z2.torusMean` — the means of the products of `Z_e` and `X_e` in a state of the torus.

## Main results

* `LGT.Z2.energy_eq_sum`, `LGT.Z2.energy_one_le`.
-/

open LGT.SquareTorus (linkTranslation)
open Filter Finset ManyBody Topology

open scoped ComplexOrder InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement Ising

local notation "𝔼" => (ℤ × ℤ) × Bool

/-- The energy of the two links that start at the origin and of the plaquette there, from the values
`f G F` of the products `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e`. -/
def originEnergy (κ b : ℝ) (f : Finset 𝔼 → Finset 𝔼 → ℂ) : ℝ :=
  κ * ((1 - (f ∅ {((0, 0), true)}).re) + (1 - (f ∅ {((0, 0), false)}).re)) -
    b * (f (shiftPlaquette (Equiv.addRight 1) (0, 0)) ∅).re

theorem shiftPlaquette_zero_near : ∀ e ∈ shiftPlaquette (Equiv.addRight 1) (0, 0),
    e.1 ∈ boxVertices 1 := by
  decide

/-- If the means of the products in the box of size one differ by at most `δ`, the energies at the
origin differ by at most `(2 κ + b) δ`. -/
theorem abs_originEnergy_sub_le {κ b δ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    {f f' : Finset 𝔼 → Finset 𝔼 → ℂ} (h : ∀ G F, (∀ e ∈ G, e.1 ∈ boxVertices 1) →
      (∀ e ∈ F, e.1 ∈ boxVertices 1) → ‖f G F - f' G F‖ ≤ δ) :
    |originEnergy κ b f - originEnergy κ b f'| ≤ (2 * κ + b) * δ := by
  have h0 : ∀ e ∈ (∅ : Finset 𝔼), e.1 ∈ boxVertices 1 := fun e he ↦ (notMem_empty e he).elim
  have h1 : ∀ i, ∀ e ∈ ({((0, 0), i)} : Finset 𝔼), e.1 ∈ boxVertices 1 := by decide
  have h2 : ∀ G F, (∀ e ∈ G, e.1 ∈ boxVertices 1) → (∀ e ∈ F, e.1 ∈ boxVertices 1) →
      |(f G F).re - (f' G F).re| ≤ δ := fun G F hG hF ↦ by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h G F hG hF)
  have h3 := abs_le.1 (h2 _ _ h0 (h1 true))
  have h4 := abs_le.1 (h2 _ _ h0 (h1 false))
  have h5 := abs_le.1 (h2 _ _ shiftPlaquette_zero_near h0)
  rw [abs_le, originEnergy, originEnergy]
  constructor <;> nlinarith

section Torus

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

/-- The means of the products in a state of the torus. -/
def torusMean (ψ : 𝓗) (G F : Finset 𝔼) : ℂ :=
  ⟪torusState L ψ, signFlip G F (torusState L ψ)⟫_ℂ

/-- The Hamiltonian as a sum of products. -/
theorem twoFieldHamiltonian_eq_sum (κ b J : ℝ) (φ : 𝓗) :
    twoFieldHamiltonian L κ b J (0 : ℝ) φ = (κ : ℂ) • ∑ e, (φ - localProduct ∅ {e} φ) -
      (b : ℂ) • ∑ v, localProduct (plaquetteSet L v) ∅ φ - (J : ℂ) • ∑ v, starOperator L v φ := by
  rw [show ∑ v, starOperator L v φ = ∑ v, localProduct ∅ (starSet L v) φ from
    sum_congr rfl fun v _ ↦ starOperator_eq_localProduct v φ]
  have hinj : Function.Injective (linkFunHom (L := L)) := linkFun_injective
  refine hinj (funext fun g ↦ ?_)
  have h1 : ∀ (G F) (φ : 𝓗), linkFunHom (localProduct G F φ) g =
      signAt G g * linkFun φ (g * Matrix.signOn F) := fun G F φ ↦ by
    refine (linkFun_localProduct G F φ g).trans ?_
    congr 1
    rw [signAt, signProduct]
    push_cast
    exact prod_congr rfl fun e _ ↦ by rw [Ising.sgnR]; push_cast; rfl
  have h2 : ∀ φ : 𝓗, linkFunHom φ g = linkFun φ g := fun _ ↦ rfl
  simp only [map_sub, map_smul, map_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, h1,
    signAt_empty, one_mul, smul_eq_mul]
  simp only [h2]
  rw [linkFun_twoFieldHamiltonian_apply]
  have h3 : g * Matrix.signOn ∅ = g := mul_one g
  simp only [h3, Complex.ofReal_zero, zero_mul, sub_zero, ← mul_sum]
  ring

theorem centred_zero : centred L 0 = 0 := by
  have h := centred_intCast L (x := 0) (by have := NeZero.pos L; simpa using this)
  rwa [Int.cast_zero] at h

/-- **The energy as a sum of local energies.** If a normalized eigenvector `ψ` of `H` has the
static charges `s`, its energy is the sum over `u` of the energies at the origin of the state
translated by `-u`, minus `J Σ_v s_v`. -/
theorem energy_eq_sum (hL : 3 ≤ L) {κ b J E : ℝ} {s : ZMod L × ZMod L → ℤˣ} {ψ : 𝓗}
    (hψ : ψ ∈ chargeSpace L s) (h1 : ‖torusState L ψ‖ = 1)
    (hE : twoFieldHamiltonian L κ b J (0 : ℝ) ψ = (E : ℂ) • ψ) :
    E = ∑ u, originEnergy κ b (torusMean (translate u ψ)) - J * ∑ v, ((s v : ℤ) : ℝ) := by
  have hself : stateInner L ψ ψ = 1 := by
    rw [← inner_torusState, inner_self_eq_norm_sq_to_K, h1]
    simp
  have hmean : ∀ (u) (G F : Finset ((ZMod L × ZMod L) × Bool)),
      torusMean (translate u ψ) (G.map (torusLink L)) (F.map (torusLink L)) =
        stateInner L ψ (localProduct (G.map (linkTranslation u).toEmbedding)
          (F.map (linkTranslation u).toEmbedding) ψ) := fun u G F ↦ by
    rw [torusMean, signFlip_torusState, inner_torusState, localProduct_translate,
      stateInner_translate]
  have hX : ∀ u i, torusMean (translate u ψ) ∅ {((0, 0), i)} =
      stateInner L ψ (localProduct ∅ {(u, i)} ψ) := fun u i ↦ by
    have h2 := hmean u ∅ {((0, 0), i)}
    rw [Finset.map_empty, Finset.map_empty, map_singleton, map_singleton] at h2
    have h3 : torusLink L ((0, 0), i) = ((0, 0), i) :=
      Prod.ext (Prod.ext centred_zero centred_zero) rfl
    have h4 : (linkTranslation u).toEmbedding ((0, 0), i) = (u, i) := Prod.ext (zero_add u) rfl
    rwa [h3, h4] at h2
  have hW : ∀ u, torusMean (translate u ψ) (shiftPlaquette (Equiv.addRight 1) (0, 0)) ∅ =
      stateInner L ψ (localProduct (plaquetteSet L u) ∅ ψ) := fun u ↦ by
    have h2 := hmean u (plaquetteSet L 0) ∅
    have h3 : torusVertex L 0 = (0, 0) := Prod.ext centred_zero centred_zero
    have h4 : torusShift L 0 = 1 := torusShift_eq L (x := 0) (by change 2 * 0 + 2 < L; omega)
    rw [Finset.map_empty, Finset.map_empty, map_plaquetteSet_translation, zero_add,
      map_plaquetteSet, h3] at h2
    rw [← h2]
    congr 1
    simp only [shiftPlaquette, h4]
    rfl
  have h2 := congrArg (fun φ ↦ (stateInner L ψ φ).re) hE
  simp only [map_smul, hself, smul_eq_mul, mul_one, Complex.ofReal_re] at h2
  rw [← h2, twoFieldHamiltonian_eq_sum]
  have h3 : ∑ v, starOperator L v ψ = ((∑ v, ((s v : ℤ) : ℝ) : ℝ) : ℂ) • ψ := by
    push_cast
    rw [sum_smul]
    exact sum_congr rfl fun v _ ↦ mem_chargeSpace.1 hψ v
  rw [h3]
  simp only [map_sub, map_smul, map_sum, hself, smul_eq_mul, mul_one, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.re_sum, Complex.one_re, Complex.ofReal_re, originEnergy, hX, hW]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]

/-- **Static charges do not lower the energy**, apart from the term with the `A_v`: for `J = 0`
and `κ ≥ 0` the lowest energy with the charges `s` is at least that without charges. -/
theorem energy_one_le (hL : 2 ≤ L) {κ b E₀ E : ℝ} (hκ : 0 ≤ κ) {s : ZMod L × ZMod L → ℤˣ}
    (h₀ : IsLowestChargeEnergy L κ b 0 (fun _ ↦ 1) E₀) (h : IsLowestChargeEnergy L κ b 0 s E) :
    E₀ ≤ E := by
  obtain ⟨φ, hφ, hφ1, hφE⟩ := h.exists_state
  obtain ⟨η, hη⟩ := linkFun_surjective (V := ZMod L × ZMod L)
    fun g : 𝒞 ↦ ((‖linkFun φ g‖ : ℝ) : ℂ)
  have habs : ∀ u : ℤˣ, ‖((u : ℤ) : ℂ)‖ = 1 := fun u ↦ by
    rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> simp
  have hηm : η ∈ chargeSpace L fun _ ↦ 1 := mem_chargeSpace.2 fun v ↦ by
    refine linkFun_injective (funext fun g ↦ ?_)
    rw [linkFun_starOperator, hη, Units.val_one, Int.cast_one, one_smul, hη]
    have h1 := linkFun_starOperator v φ g
    rw [mem_chargeSpace.1 hφ v, linkFun_smul, Pi.smul_apply, smul_eq_mul] at h1
    dsimp only
    rw [← h1, norm_mul, habs, one_mul]
  have hnorm : ‖torusState L η‖ ^ 2 = ‖torusState L φ‖ ^ 2 := by
    rw [norm_torusState_sq, norm_torusState_sq, hη]
    simp
  have h1 := h₀.le_inner hL (mem_chargedTorusSpace.2 ⟨η, hηm, rfl⟩)
  rw [hnorm, hφ1, one_pow, mul_one, totalOn_torusState L hL, inner_torusState] at h1
  have h2 : (stateInner L φ (twoFieldHamiltonian L κ b (0 : ℝ) (0 : ℝ) φ)).re = E := by
    rw [hφE, map_smul, ← inner_torusState, inner_self_eq_norm_sq_to_K, hφ1]
    simp
  refine h1.trans (le_trans ?_ h2.le)
  have key : ∀ θ : 𝓗, (stateInner L θ (twoFieldHamiltonian L κ b (0 : ℝ) (0 : ℝ) θ)).re =
      ∑ g : 𝒞, (∑ e, κ * (‖linkFun θ g‖ ^ 2 -
        (star (linkFun θ g) * linkFun θ (g * Matrix.signOn {e})).re) +
          ∑ v, -b * ((signAt (plaquetteSet L v) g).re * ‖linkFun θ g‖ ^ 2)) := fun θ ↦ by
    rw [stateInner_eq_sum, Complex.re_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    have h3 : star (linkFun θ g) * linkFun θ g = ((‖linkFun θ g‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_mul']; push_cast; rfl
    have h4 : ∀ v, signAt (plaquetteSet L v) g = (((signAt (plaquetteSet L v) g).re : ℝ) : ℂ) :=
      fun v ↦ by rcases signAt_eq_one_or (plaquetteSet L v) g with h | h <;> rw [h] <;> simp
    have h5 : star (linkFun θ g) * linkFun (twoFieldHamiltonian L κ b (0 : ℝ) (0 : ℝ) θ) g =
        ∑ e, (κ : ℂ) * (((‖linkFun θ g‖ ^ 2 : ℝ) : ℂ) -
          star (linkFun θ g) * linkFun θ (g * Matrix.signOn {e})) +
            ∑ v, ((-b * ((signAt (plaquetteSet L v) g).re * ‖linkFun θ g‖ ^ 2) : ℝ) : ℂ) := by
      rw [linkFun_twoFieldHamiltonian_apply]
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, neg_zero, sum_const_zero, add_zero]
      rw [mul_add, mul_sum, mul_sum]
      congr 1
      · refine sum_congr rfl fun e _ ↦ ?_
        rw [← h3]
        ring
      · refine sum_congr rfl fun v _ ↦ ?_
        rw [Complex.ofReal_mul, Complex.ofReal_mul, ← h4, ← h3]
        push_cast
        ring
    rw [h5, Complex.add_re, Complex.re_sum, Complex.re_sum]
    simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  rw [key, key]
  refine sum_le_sum fun g _ ↦ add_le_add (sum_le_sum fun e _ ↦ ?_) (sum_le_sum fun v _ ↦ ?_)
  · refine mul_le_mul_of_nonneg_left ?_ hκ
    have h3 : (star (linkFun η g) * linkFun η (g * Matrix.signOn {e})).re =
        ‖linkFun φ g‖ * ‖linkFun φ (g * Matrix.signOn {e})‖ := by
      rw [hη, ← starRingEnd_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h4 : ‖linkFun η g‖ = ‖linkFun φ g‖ := by rw [hη]; simp
    have h5 := Complex.re_le_norm (star (linkFun φ g) * linkFun φ (g * Matrix.signOn {e}))
    rw [norm_mul, norm_star] at h5
    rw [h3, h4]
    linarith
  · have h4 : ‖linkFun η g‖ = ‖linkFun φ g‖ := by rw [hη]; simp
    rw [h4]

end Torus

end LGT.Z2

end
