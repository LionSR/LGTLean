/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.UniformTrotter.DiagonalConjugation
import LGTLean.Reduction.UniformTrotter.EnergyBound

/-!
# Bounded hopping terms coupled to the fluxes

Notation of `LGTLean/Reduction/UniformTrotter/FluxShift.lean`: `X` is a set of configurations with
integer fluxes `x_e` on the links `E`, `A = (g²/2) Σ_e x_e²` and
`B = (1/(2g²)) Σ_p (2 - T_p - T_p†)`. To these a coupling to other degrees of freedom adds a bounded
potential `M : X → ℝ` and the sum `K = Σ_e k_e` of one hopping term `(k_e ψ)(x) = c_e(x) ψ(σ_e x)`
for every link, which changes the flux of `e` only, by at most one unit
(`LGT.UniformTrotter.FluxHopping`). For lattice gauge theory with matter `M` is the mass term and
`k_e` the hopping term of the matter field across `e`; without matter all are zero.

The coefficients `c_e` and `M` do not depend on the fluxes, and the involutions `σ_e` commute with
their translations. So `K` commutes with all translations of the fluxes, hence with `B`, and so do
`K_e = [x_e, K]`, `[x_e, K_e]` and `[M, k_e]`. Of the double commutator
`[B + K, [A + M, B + K]]` there remain the squares of the total currents `L_e = J_e + K_e` and the
commutators `g² [K, K_e] x_e`, `(g²/2) [K, [x_e, K_e]]` and `[K, [M, k_e]]`. If every hopping term
commutes with all but `D` others (`LGT.UniformTrotter.FluxHopping.IsLocal`), these have norms at
most `2 D κ²` times `g² ‖x_e χ‖`, `g²/2` and `δ`, for `κ` a bound of the coefficients and `δ` of the
change of `M` in a hop. None contains a power of `1/g`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.UniformTrotter.FluxHopping` — a bounded potential and one hopping term for every link.
* `LGT.UniformTrotter.FluxHopping.energy` — the diagonal energy `A + M`.
* `LGT.UniformTrotter.FluxHopping.op`, `LGT.UniformTrotter.FluxHopping.boundedPart` — `K` and
  `B + K`.
* `LGT.UniformTrotter.FluxHopping.IsLocal` — every hopping term commutes with all but `D` others.

## Main results

* `LGT.UniformTrotter.FluxHopping.isMul_energy` — the commutator `[A + M, B + K]`.
* `LGT.UniformTrotter.FluxHopping.exists_secondDifference` — the second differences of `A + M` along
  the hops.
* `LGT.UniformTrotter.FluxHopping.exists_conjugation_le` — the conjugation of `A + M` by
  `e^{-i s (B + K)}`, to second order in `s`.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace UniformTrotter

open FluxTail

/-- **A bounded coupling of the fluxes to other degrees of freedom**: a bounded potential
`M : X → ℝ`, such as the mass term of a matter field, and for every link `e` a hopping term
`(k_e ψ)(x) = c_e(x) ψ(σ_e x)`, with an involution `σ_e` of the configurations that changes no
flux but `x_e`, and `x_e` by at most one unit. The coefficients and the potential are invariant
under the translations of the fluxes, and the involutions commute with them. -/
structure FluxHopping (E X : Type*) [FluxSpace E X] where
  /-- the potential -/
  pot : X → ℝ
  /-- a bound of the potential -/
  potBound : ℝ
  potBound_nonneg : 0 ≤ potBound
  abs_pot_le : ∀ x, |pot x| ≤ potBound
  /-- the involution of the configurations of every hopping term -/
  perm : E → Equiv.Perm X
  /-- the coefficient of every hopping term -/
  coeff : E → X → ℂ
  /-- a bound of the coefficients -/
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_coeff_le : ∀ e x, ‖coeff e x‖ ≤ bound
  /-- a bound of the change of the potential in a hop -/
  stepBound : ℝ
  stepBound_nonneg : 0 ≤ stepBound
  abs_pot_sub_le : ∀ e x, |pot x - pot (perm e x)| ≤ stepBound
  perm_perm : ∀ e x, perm e (perm e x) = x
  conj_coeff_perm : ∀ e x, conj (coeff e (perm e x)) = coeff e x
  perm_translate : ∀ e v x, perm e (translate v x) = translate v (perm e x)
  coeff_translate : ∀ e v x, coeff e (translate v x) = coeff e x
  pot_translate : ∀ v x, pot (translate v x) = pot x
  flux_perm_of_ne : ∀ {e e' : E} (x : X), e' ≠ e → flux (perm e x) e' = flux x e'
  abs_flux_sub_le : ∀ e x, |flux x e - flux (perm e x) e| ≤ 1

namespace FluxHopping

variable {E P X : Type*} [FluxSpace E X] (𝓚 : FluxHopping E X)

/-- No coupling. -/
instance : Zero (FluxHopping E X) where
  zero :=
    { pot := 0
      potBound := 0
      potBound_nonneg := le_rfl
      abs_pot_le := fun _ ↦ by simp
      perm := fun _ ↦ Equiv.refl X
      coeff := 0
      bound := 0
      bound_nonneg := le_rfl
      norm_coeff_le := fun _ _ ↦ by simp
      stepBound := 0
      stepBound_nonneg := le_rfl
      abs_pot_sub_le := fun _ _ ↦ by simp
      perm_perm := fun _ _ ↦ rfl
      conj_coeff_perm := fun _ _ ↦ by simp
      perm_translate := fun _ _ _ ↦ rfl
      coeff_translate := fun _ _ _ ↦ rfl
      pot_translate := fun _ _ ↦ rfl
      flux_perm_of_ne := fun _ _ ↦ rfl
      abs_flux_sub_le := fun _ _ ↦ by simp }

/-! ### The hopping terms and their commutators with the fluxes -/

/-- The hopping term of the link `e`, multiplied by a bounded function `h` of the configuration. -/
def weighted (e : E) (h : X → ℝ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  hopOp (fun x ↦ 𝓚.coeff e x * h x) (C := 𝓚.bound * C) (fun x ↦ by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (𝓚.norm_coeff_le e x) (hC x) (norm_nonneg _) 𝓚.bound_nonneg) (𝓚.perm e)

theorem weighted_apply (e : E) (h : X → ℝ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) (ψ : ℓ²(X, ℂ)) (x : X) :
    𝓚.weighted e h hC ψ x = 𝓚.coeff e x * h x * ψ (𝓚.perm e x) :=
  rfl

theorem norm_weighted_apply_le (e : E) (h : X → ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |h x| ≤ C)
    (ψ : ℓ²(X, ℂ)) : ‖𝓚.weighted e h hC ψ‖ ≤ 𝓚.bound * C * ‖ψ‖ := by
  refine ContinuousLinearMap.le_of_opNorm_le _ ((norm_hopOp_le _ _ _).trans_eq ?_) ψ
  exact abs_of_nonneg (mul_nonneg 𝓚.bound_nonneg hC0)

/-- **The hopping term of a link**, `(k_e ψ)(x) = c_e(x) ψ(σ_e x)`. -/
def hop (e : E) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  𝓚.weighted e (fun _ ↦ 1) (C := 1) fun _ ↦ by simp

theorem hop_apply (e : E) (ψ : ℓ²(X, ℂ)) (x : X) :
    𝓚.hop e ψ x = 𝓚.coeff e x * ψ (𝓚.perm e x) := by
  rw [hop, weighted_apply, Complex.ofReal_one, mul_one]

theorem norm_hop_apply_le (e : E) (ψ : ℓ²(X, ℂ)) : ‖𝓚.hop e ψ‖ ≤ 𝓚.bound * ‖ψ‖ := by
  have h := 𝓚.norm_weighted_apply_le e (fun _ ↦ 1) zero_le_one (fun _ ↦ by simp) ψ
  rwa [mul_one] at h

theorem isSelfAdjoint_hop (e : E) : IsSelfAdjoint (𝓚.hop e) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hop, weighted, adjoint_hopOp]
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  have h : (𝓚.perm e).symm x = 𝓚.perm e x := by
    rw [Equiv.symm_apply_eq, 𝓚.perm_perm]
  rw [hopOp_apply, hopOp_apply, h, Complex.ofReal_one, mul_one, mul_one, 𝓚.conj_coeff_perm]

/-- **Hops that commute as weighted permutations commute.** -/
theorem commute_hop {e e' : E} (h : ∀ x, 𝓚.perm e (𝓚.perm e' x) = 𝓚.perm e' (𝓚.perm e x) ∧
    𝓚.coeff e' x * 𝓚.coeff e (𝓚.perm e' x) = 𝓚.coeff e x * 𝓚.coeff e' (𝓚.perm e x)) :
    Commute (𝓚.hop e) (𝓚.hop e') :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hop_apply, hop_apply, hop_apply, hop_apply,
      ← mul_assoc, ← mul_assoc, (h x).1, (h x).2]

/-- The change of the flux of the link `e` in a hop. -/
def fluxStep (e : E) (x : X) : ℝ :=
  flux x e - flux (𝓚.perm e x) e

theorem abs_fluxStep_le (e : E) (x : X) : |𝓚.fluxStep e x| ≤ 1 := by
  rw [fluxStep]
  exact_mod_cast 𝓚.abs_flux_sub_le e x

/-- The change of the potential in a hop. -/
def potStep (e : E) (x : X) : ℝ :=
  𝓚.pot x - 𝓚.pot (𝓚.perm e x)

theorem abs_potStep_le (e : E) (x : X) : |𝓚.potStep e x| ≤ 𝓚.stepBound :=
  𝓚.abs_pot_sub_le e x

/-- **The current of the hopping terms**, `K_e = [x_e, K]`. -/
def current (e : E) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  𝓚.weighted e (𝓚.fluxStep e) (𝓚.abs_fluxStep_le e)

/-- The second commutator `K'_e = [x_e, K_e]`. -/
def curvature (e : E) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  𝓚.weighted e (fun x ↦ 𝓚.fluxStep e x ^ 2) (C := 1) fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    exact 𝓚.abs_fluxStep_le e x

/-- The commutator `[M, k_e]` of the potential with the hopping term of a link. -/
def potCurrent (e : E) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  𝓚.weighted e (𝓚.potStep e) (𝓚.abs_potStep_le e)

variable [Fintype E]

/-- **The sum of the hopping terms** `K = Σ_e k_e`. -/
def op : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ∑ e, 𝓚.hop e

theorem op_apply (ψ : ℓ²(X, ℂ)) (x : X) : 𝓚.op ψ x = ∑ e, 𝓚.coeff e x * ψ (𝓚.perm e x) := by
  rw [op, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [hop_apply]

theorem isShiftSum_op : IsShiftSum 𝓚.op 0 𝓚.coeff fun e ↦ 𝓚.perm e := fun ψ x ↦ by
  rw [op_apply, zero_mul, zero_add]

theorem isSelfAdjoint_op : IsSelfAdjoint 𝓚.op :=
  isSelfAdjoint_sum _ fun e _ ↦ 𝓚.isSelfAdjoint_hop e

theorem norm_op_apply_le (ψ : ℓ²(X, ℂ)) : ‖𝓚.op ψ‖ ≤ Fintype.card E * 𝓚.bound * ‖ψ‖ := by
  rw [op, sum_apply]
  refine (norm_sum_le_of_le _ fun e _ ↦ 𝓚.norm_hop_apply_le e ψ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- `[x_e, K] = K_e`. -/
theorem isMul_op (e : E) (ψ φ : ℓ²(X, ℂ)) (h : IsMul (fun x : X ↦ (flux x e : ℝ)) ψ φ) :
    IsMul (fun x : X ↦ (flux x e : ℝ)) (𝓚.op ψ) (𝓚.op φ + 𝓚.current e ψ) := fun x ↦ by
  rw [lp.coeFn_add, Pi.add_apply, op_apply, op_apply, current, weighted_apply, Finset.mul_sum,
    eq_comm, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · rw [h, fluxStep]
    push_cast
    ring
  · intro e' _ he
    rw [h]
    simp only [𝓚.flux_perm_of_ne x he.symm]
    ring
  · exact fun h ↦ absurd (Finset.mem_univ e) h

/-! ### The translations of the fluxes -/

omit [Fintype E] in
theorem commute_weighted_shift (e : E) (h : X → ℝ) {C : ℝ} (hC : ∀ x, |h x| ≤ C)
    (hh : ∀ v x, h (translate v x) = h x) (v : E → ℤ) :
    Commute (𝓚.weighted e h hC) (shift v) :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, weighted_apply, shift_apply, shift_apply,
      weighted_apply, 𝓚.coeff_translate, hh, 𝓚.perm_translate]

omit [Fintype E] in
theorem fluxStep_translate (e : E) (v : E → ℤ) (x : X) :
    𝓚.fluxStep e (translate v x) = 𝓚.fluxStep e x := by
  rw [fluxStep, fluxStep, 𝓚.perm_translate, flux_translate, flux_translate, Pi.add_apply,
    Pi.add_apply]
  push_cast
  ring

omit [Fintype E] in
theorem commute_current_shift (e : E) (v : E → ℤ) : Commute (𝓚.current e) (shift v) :=
  𝓚.commute_weighted_shift e _ _ (𝓚.fluxStep_translate e) v

omit [Fintype E] in
theorem commute_curvature_shift (e : E) (v : E → ℤ) : Commute (𝓚.curvature e) (shift v) :=
  𝓚.commute_weighted_shift e _ _ (fun v x ↦ by rw [𝓚.fluxStep_translate]) v

omit [Fintype E] in
theorem commute_potCurrent_shift (e : E) (v : E → ℤ) : Commute (𝓚.potCurrent e) (shift v) :=
  𝓚.commute_weighted_shift e _ _ (fun v x ↦ by
    rw [potStep, potStep, 𝓚.perm_translate, 𝓚.pot_translate, 𝓚.pot_translate]) v

theorem commute_op_shift (v : E → ℤ) : Commute 𝓚.op (shift v) :=
  Commute.sum_left _ _ _ fun e _ ↦ 𝓚.commute_weighted_shift e _ _ (fun _ _ ↦ rfl) v

/-! ### The commutators with the energies -/

/-- **The diagonal energy**: the electric energy plus the potential. -/
def energy (g : ℝ) (x : X) : ℝ :=
  electricEnergy g x + 𝓚.pot x

/-- The change of the diagonal energy in a hop, in terms of the flux after the hop. -/
theorem energy_sub (g : ℝ) (e : E) (x : X) :
    𝓚.energy g x - 𝓚.energy g (𝓚.perm e x) =
      g ^ 2 * 𝓚.fluxStep e x * flux (𝓚.perm e x) e + g ^ 2 / 2 * 𝓚.fluxStep e x ^ 2 +
        𝓚.potStep e x := by
  have h : ∑ e', (flux x e' : ℝ) ^ 2 - ∑ e', (flux (𝓚.perm e x) e' : ℝ) ^ 2 =
      (flux x e : ℝ) ^ 2 - (flux (𝓚.perm e x) e : ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
    · intro e' _ he
      rw [𝓚.flux_perm_of_ne x he, sub_self]
    · exact fun h ↦ absurd (Finset.mem_univ e) h
  rw [energy, energy, electricEnergy, electricEnergy, potStep, fluxStep]
  linear_combination g ^ 2 / 2 * h

/-- `[A + M, K] ψ = g² Σ_e K_e x_e ψ + ((g²/2) Σ_e K'_e + Σ_e [M, k_e]) ψ`. -/
theorem isMul_energy_op (g : ℝ) {ψ φ : ℓ²(X, ℂ)} {η : E → ℓ²(X, ℂ)}
    (hη : ∀ e, IsMul (fun x : X ↦ (flux x e : ℝ)) ψ (η e)) (h : IsMul (𝓚.energy g) ψ φ) :
    IsMul (𝓚.energy g) (𝓚.op ψ) (𝓚.op φ + (((g ^ 2 : ℝ) : ℂ) • ∑ e, 𝓚.current e (η e) +
      (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, 𝓚.curvature e ψ + ∑ e, 𝓚.potCurrent e ψ))) := fun x ↦ by
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, lp.coeFn_sum,
    Finset.sum_apply, op_apply, current, curvature, potCurrent, weighted_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 : (𝓚.energy g x : ℂ) = 𝓚.energy g (𝓚.perm e x) +
      (g ^ 2 * 𝓚.fluxStep e x * flux (𝓚.perm e x) e + g ^ 2 / 2 * 𝓚.fluxStep e x ^ 2 +
        𝓚.potStep e x) := by
    rw [← sub_eq_iff_eq_add']
    exact_mod_cast 𝓚.energy_sub g e x
  rw [h1, h, hη]
  push_cast
  ring

/-! ### Locality -/

omit [Fintype E] in
/-- **The hops are local**: the hopping term of every link commutes, as a weighted permutation, with
those of all links but at most `D`, itself included, and these do not change the energy that the
potential gains in its hop. -/
def IsLocal (D : ℕ) : Prop :=
  ∀ e, ∃ S : Finset E, S.card ≤ D ∧ ∀ e' ∉ S, e' ≠ e ∧ ∀ x,
    𝓚.perm e (𝓚.perm e' x) = 𝓚.perm e' (𝓚.perm e x) ∧
      𝓚.coeff e' x * 𝓚.coeff e (𝓚.perm e' x) = 𝓚.coeff e x * 𝓚.coeff e' (𝓚.perm e x) ∧
        𝓚.potStep e (𝓚.perm e' x) = 𝓚.potStep e x

private theorem norm_op_weighted_sub_le (e : E) {h : X → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |h x| ≤ C) {D : ℕ} {S : Finset E} (hS : S.card ≤ D)
    (hh : ∀ e' ∉ S, ∀ x, 𝓚.perm e (𝓚.perm e' x) = 𝓚.perm e' (𝓚.perm e x) ∧
      𝓚.coeff e' x * 𝓚.coeff e (𝓚.perm e' x) = 𝓚.coeff e x * 𝓚.coeff e' (𝓚.perm e x) ∧
        h (𝓚.perm e' x) = h x) (ψ : ℓ²(X, ℂ)) :
    ‖𝓚.op (𝓚.weighted e h hC ψ) - 𝓚.weighted e h hC (𝓚.op ψ)‖ ≤
      2 * D * 𝓚.bound ^ 2 * C * ‖ψ‖ := by
  have h1 : 𝓚.op (𝓚.weighted e h hC ψ) - 𝓚.weighted e h hC (𝓚.op ψ) =
      ∑ e' ∈ S, (𝓚.hop e' (𝓚.weighted e h hC ψ) - 𝓚.weighted e h hC (𝓚.hop e' ψ)) := by
    rw [op, sum_apply, sum_apply, map_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ S) fun e' _ he' ↦ ?_).symm
    refine sub_eq_zero.2 (lp.ext <| funext fun x ↦ ?_)
    obtain ⟨h2, h3, h4⟩ := hh e' he' x
    rw [hop_apply, weighted_apply, weighted_apply, hop_apply, h2, h4]
    linear_combination h x * ψ (𝓚.perm e' (𝓚.perm e x)) * h3
  have h2 : ∀ e', ‖𝓚.hop e' (𝓚.weighted e h hC ψ) - 𝓚.weighted e h hC (𝓚.hop e' ψ)‖ ≤
      2 * 𝓚.bound ^ 2 * C * ‖ψ‖ := fun e' ↦ by
    have hb := 𝓚.bound_nonneg
    have h3 := (𝓚.norm_hop_apply_le e' (𝓚.weighted e h hC ψ)).trans
      (mul_le_mul_of_nonneg_left (𝓚.norm_weighted_apply_le e h hC0 hC ψ) hb)
    have h4 := (𝓚.norm_weighted_apply_le e h hC0 hC (𝓚.hop e' ψ)).trans
      (mul_le_mul_of_nonneg_left (𝓚.norm_hop_apply_le e' ψ) (mul_nonneg hb hC0))
    refine (norm_sub_le _ _).trans ((add_le_add h3 h4).trans (le_of_eq ?_))
    ring
  rw [h1]
  refine (norm_sum_le_of_le _ fun e' _ ↦ h2 e').trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (S.card : ℝ) ≤ D := by exact_mod_cast hS
  have h4 : 0 ≤ 2 * 𝓚.bound ^ 2 * C * ‖ψ‖ := by positivity
  calc _ ≤ D * (2 * 𝓚.bound ^ 2 * C * ‖ψ‖) := mul_le_mul_of_nonneg_right h3 h4
    _ = _ := by ring

variable {𝓚} {D : ℕ}

omit [Fintype E] in
private theorem IsLocal.exists_finset (h𝓚 : 𝓚.IsLocal D) (e : E) :
    ∃ S : Finset E, S.card ≤ D ∧ ∀ e' ∉ S, ∀ x,
      𝓚.perm e (𝓚.perm e' x) = 𝓚.perm e' (𝓚.perm e x) ∧
        𝓚.coeff e' x * 𝓚.coeff e (𝓚.perm e' x) = 𝓚.coeff e x * 𝓚.coeff e' (𝓚.perm e x) ∧
          𝓚.potStep e (𝓚.perm e' x) = 𝓚.potStep e x ∧
            𝓚.fluxStep e (𝓚.perm e' x) = 𝓚.fluxStep e x := by
  obtain ⟨S, hS, h⟩ := h𝓚 e
  refine ⟨S, hS, fun e' he' x ↦ ?_⟩
  obtain ⟨h0, h1⟩ := h e' he'
  refine ⟨(h1 x).1, (h1 x).2.1, (h1 x).2.2, ?_⟩
  rw [fluxStep, fluxStep, (h1 x).1, 𝓚.flux_perm_of_ne _ h0.symm, 𝓚.flux_perm_of_ne _ h0.symm]

/-- `‖[K, K_e] ψ‖ ≤ 2 D κ² ‖ψ‖`. -/
theorem IsLocal.norm_op_current_sub_le (h𝓚 : 𝓚.IsLocal D) (e : E) (ψ : ℓ²(X, ℂ)) :
    ‖𝓚.op (𝓚.current e ψ) - 𝓚.current e (𝓚.op ψ)‖ ≤ 2 * D * 𝓚.bound ^ 2 * ‖ψ‖ := by
  obtain ⟨S, hS, h⟩ := h𝓚.exists_finset e
  have h1 := 𝓚.norm_op_weighted_sub_le e zero_le_one (𝓚.abs_fluxStep_le e) hS
    (fun e' he' x ↦ ⟨(h e' he' x).1, (h e' he' x).2.1, (h e' he' x).2.2.2⟩) ψ
  rwa [mul_one] at h1

/-- `‖[K, K'_e] ψ‖ ≤ 2 D κ² ‖ψ‖`. -/
theorem IsLocal.norm_op_curvature_sub_le (h𝓚 : 𝓚.IsLocal D) (e : E) (ψ : ℓ²(X, ℂ)) :
    ‖𝓚.op (𝓚.curvature e ψ) - 𝓚.curvature e (𝓚.op ψ)‖ ≤ 2 * D * 𝓚.bound ^ 2 * ‖ψ‖ := by
  obtain ⟨S, hS, h⟩ := h𝓚.exists_finset e
  have h1 := 𝓚.norm_op_weighted_sub_le e (h := fun x ↦ 𝓚.fluxStep e x ^ 2) zero_le_one
    (fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
      exact 𝓚.abs_fluxStep_le e x) hS
    (fun e' he' x ↦ ⟨(h e' he' x).1, (h e' he' x).2.1, by rw [(h e' he' x).2.2.2]⟩) ψ
  rwa [mul_one] at h1

/-- `‖[K, [M, k_e]] ψ‖ ≤ 2 D κ² δ ‖ψ‖`, `δ` a bound of the change of the potential in a hop. -/
theorem IsLocal.norm_op_potCurrent_sub_le (h𝓚 : 𝓚.IsLocal D) (e : E) (ψ : ℓ²(X, ℂ)) :
    ‖𝓚.op (𝓚.potCurrent e ψ) - 𝓚.potCurrent e (𝓚.op ψ)‖ ≤
      2 * D * 𝓚.bound ^ 2 * 𝓚.stepBound * ‖ψ‖ := by
  obtain ⟨S, hS, h⟩ := h𝓚.exists_finset e
  exact 𝓚.norm_op_weighted_sub_le e 𝓚.stepBound_nonneg (𝓚.abs_potStep_le e) hS
    (fun e' he' x ↦ ⟨(h e' he' x).1, (h e' he' x).2.1, (h e' he' x).2.2.1⟩) ψ

/-! ### Second differences of the diagonal energy along the hops -/

variable (𝓚) in
/-- The square of the change of the diagonal energy in a hop, in terms of the flux after the hop. -/
private theorem sq_energy_sub_le (g : ℝ) (e : E) (x : X) :
    (𝓚.energy g x - 𝓚.energy g (𝓚.perm e x)) ^ 2 ≤
      2 * g ^ 4 * (flux (𝓚.perm e x) e : ℝ) ^ 2 + (g ^ 4 + 4 * 𝓚.stepBound ^ 2) := by
  have h1 := 𝓚.abs_fluxStep_le e x
  have h2 := 𝓚.abs_potStep_le e x
  have h3 : |𝓚.energy g x - 𝓚.energy g (𝓚.perm e x)| ≤
      g ^ 2 * |(flux (𝓚.perm e x) e : ℝ)| + (g ^ 2 / 2 + 𝓚.stepBound) := by
    rw [energy_sub]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) h2).trans (le_of_eq
      (add_assoc _ _ _))
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg g)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg g) h1) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ g ^ 2 / 2), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (by rwa [sq_le_one_iff_abs_le_one])
  rw [← sq_abs, ← sq_abs (flux (𝓚.perm e x) e : ℝ)]
  refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans ?_
  nlinarith [sq_nonneg (g ^ 2 * |(flux (𝓚.perm e x) e : ℝ)| - (g ^ 2 / 2 + 𝓚.stepBound)),
    sq_nonneg (g ^ 2 / 2 - 𝓚.stepBound)]

variable (𝓚) in
/-- **The second differences of the diagonal energy along the hops.** Weighted by the coefficients
of the hopping terms, the squares of the differences of `A + M` are bounded on `ψ` by
`(5/2) κ (4 g² ‖A ψ‖ + |E| (g⁴ + 4 δ²) ‖ψ‖)`. -/
theorem exists_secondDifference (g : ℝ) {ψ φ : ℓ²(X, ℂ)} (h : IsMul (electricEnergy g) ψ φ) :
    ∃ D : ℓ²(X, ℂ), (∀ x, ∑ e, ‖𝓚.coeff e x‖ *
        (𝓚.energy g x - 𝓚.energy g (𝓚.perm e x)) ^ 2 * ‖ψ (𝓚.perm e x)‖ ≤ ‖D x‖) ∧
      ‖D‖ ≤ 5 / 2 * 𝓚.bound * (4 * g ^ 2 * ‖φ‖ +
        Fintype.card E * (g ^ 4 + 4 * 𝓚.stepBound ^ 2) * ‖ψ‖) := by
  classical
  set κ := 𝓚.bound with hκ
  have hκ0 : 0 ≤ κ := 𝓚.bound_nonneg
  set c : ℝ := g ^ 4 + 4 * 𝓚.stepBound ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set N : ℝ := ((Fintype.card E : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have ha0 : ∀ y : X, 0 ≤ electricEnergy g y := fun y ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ by positivity)
  have hsymm : ∀ e x, (𝓚.perm e).symm x = 𝓚.perm e x := fun e x ↦ by
    rw [Equiv.symm_apply_eq, 𝓚.perm_perm]
  -- the weights before and after the hop
  have hω : ∀ e x, ‖𝓚.coeff e x‖ * (𝓚.energy g x - 𝓚.energy g (𝓚.perm e x)) ^ 2 ≤
      κ * (2 * g ^ 4 * (flux (𝓚.perm e x) e : ℝ) ^ 2 + c) := fun e x ↦
    mul_le_mul (𝓚.norm_coeff_le e x) (𝓚.sq_energy_sub_le g e x) (sq_nonneg _) hκ0
  have hω' : ∀ e x, ‖𝓚.coeff e x‖ * (𝓚.energy g x - 𝓚.energy g (𝓚.perm e x)) ^ 2 ≤
      κ * (2 * g ^ 4 * (flux x e : ℝ) ^ 2 + c) := fun e x ↦ by
    have := 𝓚.sq_energy_sub_le g e (𝓚.perm e x)
    rw [𝓚.perm_perm, ← neg_sub, neg_sq] at this
    exact mul_le_mul (𝓚.norm_coeff_le e x) this (sq_nonneg _) hκ0
  have hsum : ∀ x : X, ∑ e, κ * (2 * g ^ 4 * (flux x e : ℝ) ^ 2 + c) =
      κ * (4 * (g ^ 2 * electricEnergy g x) + N * c) := fun x ↦ by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, electricEnergy]
    ring
  -- the electric energy after a hop
  have hshift : ∀ e x, electricEnergy g (𝓚.perm e x) ≤ 2 * electricEnergy g x + g ^ 2 :=
    fun e x ↦ by
    have h1 : ∀ e' ∈ Finset.univ, (flux (𝓚.perm e x) e' : ℝ) ^ 2 ≤
        2 * (flux x e' : ℝ) ^ 2 + if e' = e then 2 else 0 := fun e' _ ↦ by
      by_cases he : e' = e
      · subst he
        have h2 := abs_le.1 (𝓚.abs_fluxStep_le e' x)
        rw [fluxStep] at h2
        rw [ite_eq_left rfl]
        nlinarith [sq_nonneg ((flux x e' : ℝ) + (flux x e' - flux (𝓚.perm e' x) e'))]
      · rw [𝓚.flux_perm_of_ne x he, ite_eq_right he]
        nlinarith [sq_nonneg (flux x e' : ℝ)]
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ g ^ 2 / 2)
    rw [electricEnergy, electricEnergy]
    linarith
  obtain ⟨D, hD, hDn⟩ := exists_shiftSum_bound (σ := 𝓚.perm)
    (ω := fun e x ↦ ‖𝓚.coeff e x‖ * (𝓚.energy g x - 𝓚.energy g (𝓚.perm e x)) ^ 2)
    (G := fun x ↦ κ * (4 * (g ^ 2 * electricEnergy g x) + N * c))
    (M := fun x ↦ 5 / 2 * κ * (4 * g ^ 2 * electricEnergy g x + N * c)) (u := ψ)
    (η := ((5 / 2 * κ : ℝ) : ℂ) • (((4 * g ^ 2 : ℝ) : ℂ) • φ + ((N * c : ℝ) : ℂ) • ψ))
    (fun e x ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (fun x ↦ (Finset.sum_le_sum fun e _ ↦ hω' e x).trans_eq (hsum x)) (fun y ↦ by
      have h0 := ha0 y
      set a := g ^ 2 * electricEnergy g y with ha
      have ha' : 0 ≤ a := by positivity
      have hNc : 0 ≤ N * c := by positivity
      have h1 : ∀ e ∈ Finset.univ, κ * (4 * (g ^ 2 * electricEnergy g ((𝓚.perm e).symm y)) +
          N * c) * (‖𝓚.coeff e ((𝓚.perm e).symm y)‖ * (𝓚.energy g ((𝓚.perm e).symm y) -
            𝓚.energy g (𝓚.perm e ((𝓚.perm e).symm y))) ^ 2) ≤
          κ * (8 * a + 5 * (N * c)) * (κ * (2 * g ^ 4 * (flux y e : ℝ) ^ 2 + c)) := fun e _ ↦ by
        have hN1 : 1 ≤ N := by
          rw [hN]
          exact_mod_cast Fintype.card_pos_iff.2 ⟨e⟩
        have h2 := hω e ((𝓚.perm e).symm y)
        rw [Equiv.apply_symm_apply] at h2 ⊢
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hκ0) h2
          (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (by positivity)
        rw [hsymm]
        have h3 := mul_le_mul_of_nonneg_left (hshift e y) (sq_nonneg g)
        have h4 : g ^ 4 ≤ c := by
          rw [hc]
          nlinarith [sq_nonneg 𝓚.stepBound]
        have h5 : c ≤ N * c := le_mul_of_one_le_left hc0 hN1
        nlinarith
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, hsum, ← ha,
        show 5 / 2 * κ * (4 * g ^ 2 * electricEnergy g y + N * c) =
          κ * (5 / 2 * (4 * a + N * c)) by rw [ha]; ring]
      have h6 : (8 * a + 5 * (N * c)) * (4 * a + N * c) ≤ (5 / 2 * (4 * a + N * c)) ^ 2 := by
        nlinarith [mul_nonneg ha' hNc, sq_nonneg a, sq_nonneg (N * c)]
      calc _ = κ ^ 2 * ((8 * a + 5 * (N * c)) * (4 * a + N * c)) := by ring
        _ ≤ κ ^ 2 * (5 / 2 * (4 * a + N * c)) ^ 2 := mul_le_mul_of_nonneg_left h6 (sq_nonneg κ)
        _ = _ := by ring)
    (fun y ↦ le_of_eq (by
      rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
        Pi.smul_apply, Pi.smul_apply, h y]
      simp only [smul_eq_mul]
      rw [← mul_assoc, ← add_mul, ← mul_assoc, norm_mul, ← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl))
  refine ⟨D, hD, hDn.trans ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (by positivity)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

end FluxHopping

/-! ### Operators that commute with the translations -/

section Commute

variable {E P X : Type*} [Fintype P] [FluxSpace E X] {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem commute_magneticEnergy_of_shift (h : ∀ v, Commute A (shift v)) (w : P → E → ℤ) (g : ℝ) :
    Commute A (magneticEnergy w g) := by
  refine (Commute.sum_right _ _ _ fun p _ ↦ ?_).smul_right _
  rw [star_shift]
  exact ((Commute.ofNat_right _ 2).sub_right (h _)).sub_right (h _)

theorem commute_fluxCurrent_of_shift (h : ∀ v, Commute A (shift v)) (w : P → E → ℤ) (g : ℝ)
    (e : E) : Commute A (fluxCurrent w g e) := by
  refine (Commute.sum_right _ _ _ fun p _ ↦ ?_).smul_right _
  rw [star_shift]
  exact ((h _).sub_right (h _)).smul_right _

theorem commute_fluxCurvature_of_shift (h : ∀ v, Commute A (shift v)) (w : P → E → ℤ) (g : ℝ)
    (e : E) : Commute A (fluxCurvature w g e) := by
  refine (Commute.sum_right _ _ _ fun p _ ↦ ?_).smul_right _
  rw [star_shift]
  exact ((h _).add_right (h _)).smul_right _

end Commute

/-! ### The conjugation of the diagonal energy -/

namespace FluxHopping

variable {E P X : Type*} [Fintype E] [Fintype P] [FluxSpace E X] {𝓚 : FluxHopping E X}
  {w : P → E → ℤ} {g : ℝ} {n q D : ℕ}

/-- The potential as a bounded operator. -/
def potOp (𝓚 : FluxHopping E X) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp 𝓚.pot 𝓚.potBound 𝓚.abs_pot_le

omit [Fintype E] [Fintype P] in
theorem isMul_pot (𝓚 : FluxHopping E X) (ψ : ℓ²(X, ℂ)) : IsMul 𝓚.pot ψ (𝓚.potOp ψ) := fun _ ↦ rfl

omit [Fintype E] [Fintype P] in
theorem norm_potOp_apply_le (𝓚 : FluxHopping E X) (ψ : ℓ²(X, ℂ)) :
    ‖𝓚.potOp ψ‖ ≤ 𝓚.potBound * ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg 𝓚.potBound_nonneg (norm_nonneg _))).1 ?_
  rw [mul_pow, ← tsum_norm_sq, ← tsum_norm_sq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) (summable_norm_sq _) ((summable_norm_sq ψ).mul_left _)
  rw [𝓚.isMul_pot ψ x, norm_mul, mul_pow, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (𝓚.abs_pot_le x) 2)
    (by positivity)

omit [Fintype P] in
/-- The electric energy of a state in the domain of the diagonal energy. -/
theorem isMul_electricEnergy (𝓚 : FluxHopping E X) {ψ φ : ℓ²(X, ℂ)} (h : IsMul (𝓚.energy g) ψ φ) :
    IsMul (electricEnergy g) ψ (φ - 𝓚.potOp ψ) := fun x ↦ by
  rw [lp.coeFn_sub, Pi.sub_apply, h x, 𝓚.isMul_pot ψ x, energy]
  push_cast
  ring

/-- `[A + M, B] = [A, B]`: the potential commutes with the magnetic energy. -/
theorem isMul_energy_magneticEnergy (𝓚 : FluxHopping E X) (hg : g ≠ 0) {ψ φ : ℓ²(X, ℂ)}
    {η : E → ℓ²(X, ℂ)} (hη : ∀ e, IsMul (fun x : X ↦ (flux x e : ℝ)) ψ (η e))
    (h : IsMul (𝓚.energy g) ψ φ) :
    IsMul (𝓚.energy g) (magneticEnergy w g ψ)
      (magneticEnergy w g φ + commutator w g ψ η) := by
  obtain ⟨η', ζ, hf, hφ⟩ := exists_isFlux hg (𝓚.isMul_electricEnergy h)
  have he : η' = η := funext fun e ↦ (hf.first e).unique (hη e)
  subst he
  have h1 := hf.isMul_magneticEnergy (w := w) (g := g)
  rw [← hφ] at h1
  have hc : Commute 𝓚.potOp (magneticEnergy w g) :=
    commute_magneticEnergy_of_shift (fun v ↦ ContinuousLinearMap.ext fun ψ ↦ lp.ext <|
      funext fun x ↦ by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, shift_apply, 𝓚.isMul_pot _ x, 𝓚.isMul_pot,
          shift_apply, 𝓚.pot_translate]) w g
  have h2 : 𝓚.potOp (magneticEnergy w g ψ) = magneticEnergy w g (𝓚.potOp ψ) :=
    congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A ψ) hc.eq
  intro x
  have h3 := h1 x
  have h4 := 𝓚.isMul_pot (magneticEnergy w g ψ) x
  rw [h2] at h4
  rw [map_sub, lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply] at h3
  rw [lp.coeFn_add, Pi.add_apply, energy]
  push_cast
  linear_combination h3 + h4

variable (𝓚 w g) in
/-- **The bounded part of the Hamiltonian** `B + K`: the magnetic energy and the hopping terms. -/
def boundedPart : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  magneticEnergy w g + 𝓚.op

theorem isSelfAdjoint_boundedPart : IsSelfAdjoint (𝓚.boundedPart w g) :=
  isSelfAdjoint_magnetic.add 𝓚.isSelfAdjoint_op

/-- **The first commutator** `[A + M, B + K]` on a state with the fluxes `η`. -/
def totalCommutator (𝓚 : FluxHopping E X) (w : P → E → ℤ) (g : ℝ) (ψ : ℓ²(X, ℂ))
    (η : E → ℓ²(X, ℂ)) : ℓ²(X, ℂ) :=
  commutator w g ψ η + (((g ^ 2 : ℝ) : ℂ) • ∑ e, 𝓚.current e (η e) +
    (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, 𝓚.curvature e ψ + ∑ e, 𝓚.potCurrent e ψ))

/-- The commutator with the bounded part of the Hamiltonian,
`(A + M) (B + K) ψ = (B + K) (A + M) ψ + [A + M, B + K] ψ`. -/
theorem isMul_energy (𝓚 : FluxHopping E X) (hg : g ≠ 0) {ψ φ : ℓ²(X, ℂ)}
    {η : E → ℓ²(X, ℂ)} (hη : ∀ e, IsMul (fun x : X ↦ (flux x e : ℝ)) ψ (η e))
    (h : IsMul (𝓚.energy g) ψ φ) :
    IsMul (𝓚.energy g) (𝓚.boundedPart w g ψ)
      (𝓚.boundedPart w g φ + 𝓚.totalCommutator w g ψ η) := by
  rw [boundedPart, add_apply, add_apply, totalCommutator, add_add_add_comm]
  exact (𝓚.isMul_energy_magneticEnergy hg hη h).add (𝓚.isMul_energy_op g hη h)

omit [Fintype E] [Fintype P] in
private theorem apply_apply_of_commute {A A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : Commute A A')
    (ψ : ℓ²(X, ℂ)) : A (A' ψ) = A' (A ψ) :=
  congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A ψ) h.eq

variable (𝓚 w g) in
/-- **The total current** `L_e = J_e + K_e = [x_e, B + K]`. -/
def totalCurrent (e : E) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  fluxCurrent w g e + 𝓚.current e

variable (𝓚 w g) in
/-- The operators `G_e = g² L_e` of the first commutator. -/
private def commutatorCoeff (e : E) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ((g ^ 2 : ℝ) : ℂ) • 𝓚.totalCurrent w g e

variable (𝓚 w g) in
/-- The operators `G₀` of the first commutator: `(g²/2) Σ_e ([x_e, J_e] + [x_e, K_e]) + [M, K]`. -/
private def commutatorPart : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, fluxCurvature w g e +
    (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, 𝓚.curvature e + ∑ e, 𝓚.potCurrent e)

private theorem totalCommutator_eq (ψ : ℓ²(X, ℂ)) (η : E → ℓ²(X, ℂ)) :
    ∑ e, 𝓚.commutatorCoeff w g e (η e) + 𝓚.commutatorPart w g ψ =
      𝓚.totalCommutator w g ψ η := by
  simp only [totalCommutator, commutator, commutatorPart, commutatorCoeff, totalCurrent, add_apply,
    smul_apply, sum_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  abel

/-- The magnetic energy commutes with the hopping terms and their commutators, and the hopping terms
commute with the magnetic currents: what remains of `[B + K, G_e]` is `g² [K, K_e]`. -/
private theorem boundedPart_current_sub (e : E) (η : ℓ²(X, ℂ)) :
    𝓚.boundedPart w g (𝓚.commutatorCoeff w g e η) -
        𝓚.commutatorCoeff w g e (𝓚.boundedPart w g η) =
      ((g ^ 2 : ℝ) : ℂ) • (𝓚.op (𝓚.current e η) - 𝓚.current e (𝓚.op η)) := by
  have h1 := apply_apply_of_commute (commute_fluxCurrent_of_shift (fun v ↦
    (commute_magneticEnergy_of_shift (commute_shift_shift (X := X) v) w g).symm) w g e) η
  have h2 := apply_apply_of_commute (commute_fluxCurrent_of_shift 𝓚.commute_op_shift w g e) η
  have h3 := apply_apply_of_commute
    (commute_magneticEnergy_of_shift (𝓚.commute_current_shift e) w g) η
  simp only [boundedPart, commutatorCoeff, totalCurrent, add_apply, smul_apply, map_smul, map_add,
    h1, h2, h3]
  module

omit [Fintype E] in
private theorem current_current (e : E) (y : ℓ²(X, ℂ)) :
    𝓚.commutatorCoeff w g e (𝓚.totalCurrent w g e y) =
      ((g ^ 2 : ℝ) : ℂ) • (fluxCurrent w g e (fluxCurrent w g e y) +
        ((2 : ℂ) • 𝓚.current e (fluxCurrent w g e y) + 𝓚.current e (𝓚.current e y))) := by
  have h1 := apply_apply_of_commute
    (commute_fluxCurrent_of_shift (𝓚.commute_current_shift e) w g e) y
  simp only [commutatorCoeff, totalCurrent, add_apply, smul_apply, map_add, h1]
  module

private theorem boundedPart_commutatorPart_sub (y : ℓ²(X, ℂ)) :
    𝓚.boundedPart w g (𝓚.commutatorPart w g y) - 𝓚.commutatorPart w g (𝓚.boundedPart w g y) =
      ((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, (𝓚.op (𝓚.curvature e y) - 𝓚.curvature e (𝓚.op y)) +
        ∑ e, (𝓚.op (𝓚.potCurrent e y) - 𝓚.potCurrent e (𝓚.op y)) := by
  have h1 := fun e ↦ apply_apply_of_commute
    (commute_magneticEnergy_of_shift (𝓚.commute_curvature_shift e) w g) y
  have h2 := fun e ↦ apply_apply_of_commute
    (commute_magneticEnergy_of_shift (𝓚.commute_potCurrent_shift e) w g) y
  have h3 := fun e ↦ apply_apply_of_commute (commute_magneticEnergy_of_shift
    (fun v ↦ (commute_fluxCurvature_of_shift (commute_shift_shift (X := X) v) w g e).symm) w g) y
  have h4 := fun e ↦ apply_apply_of_commute
    (commute_fluxCurvature_of_shift 𝓚.commute_op_shift w g e) y
  simp only [boundedPart, commutatorPart, add_apply, smul_apply, sum_apply, map_add, map_smul,
    map_sum, h1, h2, h3, h4, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  module

/-- **The conjugation of the diagonal energy by `e^{-i s (B + K)}`, to second order.** Let `χ` be
in the domain of `A + M`, with fluxes `η_e = x_e χ`, `‖χ‖ ≤ ν`, and let `a`, `j` and `b` bound
`g² Σ_e ‖x_e χ‖`, `g² Σ_e ‖J_e χ‖` and `‖B χ‖`. -/
theorem exists_conjugation_le (hg : g ≠ 0) (hw : IsSparse w n q) (h𝓚 : 𝓚.IsLocal D)
    {χ φ : ℓ²(X, ℂ)} {η : E → ℓ²(X, ℂ)}
    (hη : ∀ e, IsMul (fun x : X ↦ (flux x e : ℝ)) χ (η e)) (hφ : IsMul (𝓚.energy g) χ φ)
    {ν a j b : ℝ} (hν : ‖χ‖ ≤ ν) (ha : g ^ 2 * ∑ e, ‖η e‖ ≤ a)
    (hj : g ^ 2 * ∑ e, ‖fluxCurrent w g e χ‖ ≤ j) (hb : ‖magneticEnergy w g χ‖ ≤ b)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ z, IsMul (𝓚.energy g) (expI (𝓚.boundedPart w g) s χ)
        (expI (𝓚.boundedPart w g) s (φ + z)) ∧
      ‖z + (Complex.I * s) • 𝓚.totalCommutator w g χ η‖ ≤ s ^ 2 / 2 *
        (2 * n * q * b + 2 * 𝓚.bound * j + g ^ 2 * Fintype.card E * 𝓚.bound ^ 2 * ν +
          2 * D * 𝓚.bound ^ 2 * (a + s * (j + g ^ 2 * Fintype.card E * 𝓚.bound * ν) +
            g ^ 2 / 2 * Fintype.card E * ν + Fintype.card E * 𝓚.stepBound * ν)) := by
  have hκ0 : 0 ≤ 𝓚.bound := 𝓚.bound_nonneg
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have hsa := 𝓚.isSelfAdjoint_boundedPart (w := w) (g := g)
  have hKB := commute_magneticEnergy_of_shift 𝓚.commute_op_shift w g
  have hB1 : ∀ s, ‖magneticEnergy w g (expI (𝓚.boundedPart w g) s χ)‖ = ‖magneticEnergy w g χ‖ :=
    fun s ↦ norm_apply_expI_of_commute hsa ((Commute.refl _).add_right hKB.symm) s χ
  have hJ1 : ∀ e s, ‖fluxCurrent w g e (expI (𝓚.boundedPart w g) s χ)‖ = ‖fluxCurrent w g e χ‖ :=
    fun e s ↦ norm_apply_expI_of_commute hsa
      ((commute_magnetic_current (isCommutingUnitary_shift w) e).symm.add_right
        (commute_fluxCurrent_of_shift 𝓚.commute_op_shift w g e).symm) s χ
  have hy : ∀ s, ‖expI (𝓚.boundedPart w g) s χ‖ ≤ ν := fun s ↦
    (norm_expI_apply hsa s χ).trans_le hν
  have hcurr : ∀ e ψ, ‖𝓚.current e ψ‖ ≤ 𝓚.bound * ‖ψ‖ := fun e ψ ↦ by
    have h := 𝓚.norm_weighted_apply_le e _ zero_le_one (𝓚.abs_fluxStep_le e) ψ
    rwa [mul_one] at h
  -- the expansion
  have h := exists_conjugation_sub_le (f := 𝓚.energy g) (ξ := fun e x ↦ (flux x e : ℝ))
    (L := 𝓚.totalCurrent w g) (G := 𝓚.commutatorCoeff w g)
    (G₀ := 𝓚.commutatorPart w g) hsa
    (fun e ψ η h ↦ by
      rw [boundedPart, totalCurrent, add_apply, add_apply, add_apply, add_add_add_comm]
      exact (isMul_magneticEnergy w g e _ _ h).add (𝓚.isMul_op e _ _ h))
    (fun ψ η φ hη h ↦ by
      rw [totalCommutator_eq]
      exact 𝓚.isMul_energy hg hη h) hη hφ hs (ℓ := fun e ↦ ‖fluxCurrent w g e χ‖ + 𝓚.bound * ν)
    (fun e σ _ _ ↦ (norm_add_le _ _).trans (add_le_add (hJ1 e σ).le
      ((hcurr e _).trans (mul_le_mul_of_nonneg_left (hy σ) hκ0))))
    (W := 2 * n * q * b + 2 * 𝓚.bound * j + g ^ 2 * Fintype.card E * 𝓚.bound ^ 2 * ν +
          2 * D * 𝓚.bound ^ 2 * (a + s * (j + g ^ 2 * Fintype.card E * 𝓚.bound * ν) +
            g ^ 2 / 2 * Fintype.card E * ν + Fintype.card E * 𝓚.stepBound * ν)) ?_
  · rwa [totalCommutator_eq] at h
  · intro σ hσ0 hσ η' hη' hηn
    set y := expI (𝓚.boundedPart w g) σ χ with hydef
    simp only [current_current, boundedPart_current_sub, Finset.sum_sub_distrib,
      ← Finset.smul_sum]
    rw [boundedPart_commutatorPart_sub]
    simp only [Finset.sum_add_distrib, smul_add]
    rw [← Finset.sum_sub_distrib]
    have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
    set Λ : ℝ := 2 * D * 𝓚.bound ^ 2 with hΛ
    have hΛ0 : 0 ≤ Λ := by positivity
    have hr : ∀ {r : ℝ} (_ : 0 ≤ r) (v : ℓ²(X, ℂ)), ‖(r : ℂ) • v‖ = r * ‖v‖ := fun hr v ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
    have hconst : ∀ c : ℝ, ∑ _e : E, c = Fintype.card E * c := fun c ↦ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have t1 : ‖((g ^ 2 : ℝ) : ℂ) • ∑ e, (𝓚.op (𝓚.current e (η' e)) -
        𝓚.current e (𝓚.op (η' e)))‖ ≤ Λ * (a + s * (j + g ^ 2 * Fintype.card E * 𝓚.bound * ν)) := by
      rw [hr hg2]
      calc _ ≤ g ^ 2 * ∑ e, Λ * (‖η e‖ + σ * (‖fluxCurrent w g e χ‖ + 𝓚.bound * ν)) :=
            mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun e _ ↦
              (h𝓚.norm_op_current_sub_le e _).trans (mul_le_mul_of_nonneg_left (hηn e) hΛ0)) hg2
        _ = Λ * (g ^ 2 * ∑ e, ‖η e‖ + σ * (g ^ 2 * ∑ e, ‖fluxCurrent w g e χ‖ +
              g ^ 2 * Fintype.card E * 𝓚.bound * ν)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_add_distrib, hconst]
            ring
        _ ≤ Λ * (a + σ * (j + g ^ 2 * Fintype.card E * 𝓚.bound * ν)) := by gcongr
        _ ≤ _ := by
            have h0 : 0 ≤ j := le_trans (by positivity) hj
            gcongr
    have t2 : ‖((g ^ 2 : ℝ) : ℂ) • ∑ e, fluxCurrent w g e (fluxCurrent w g e y)‖ ≤
        2 * n * q * b := by
      refine (norm_sum_fluxCurrent_sq_le hg hw y).trans ?_
      rw [hB1]
      gcongr
    have t3 : ‖((g ^ 2 : ℝ) : ℂ) • ∑ e, (2 : ℂ) • 𝓚.current e (fluxCurrent w g e y)‖ ≤
        2 * 𝓚.bound * j := by
      rw [hr hg2]
      calc _ ≤ g ^ 2 * ∑ e, 2 * (𝓚.bound * ‖fluxCurrent w g e χ‖) := by
            refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun e _ ↦ ?_) hg2
            rw [norm_smul, Complex.norm_ofNat, ← hJ1 e σ]
            exact mul_le_mul_of_nonneg_left (hcurr e _) zero_le_two
        _ = 2 * 𝓚.bound * (g ^ 2 * ∑ e, ‖fluxCurrent w g e χ‖) := by
            simp only [← Finset.mul_sum]
            ring
        _ ≤ _ := by gcongr
    have t4 : ‖((g ^ 2 : ℝ) : ℂ) • ∑ e, 𝓚.current e (𝓚.current e y)‖ ≤
        g ^ 2 * Fintype.card E * 𝓚.bound ^ 2 * ν := by
      rw [hr hg2]
      calc _ ≤ g ^ 2 * ∑ _e : E, 𝓚.bound * (𝓚.bound * ν) :=
            mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun e _ ↦ (hcurr e _).trans
              (mul_le_mul_of_nonneg_left ((hcurr e y).trans
                (mul_le_mul_of_nonneg_left (hy σ) hκ0)) hκ0)) hg2
        _ = _ := by
            rw [hconst]
            ring
    have t5 : ‖((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, (𝓚.op (𝓚.curvature e y) -
        𝓚.curvature e (𝓚.op y))‖ ≤ Λ * (g ^ 2 / 2 * Fintype.card E * ν) := by
      rw [hr (by positivity)]
      calc _ ≤ g ^ 2 / 2 * ∑ _e : E, Λ * ν :=
            mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun e _ ↦
              (h𝓚.norm_op_curvature_sub_le e y).trans
                (mul_le_mul_of_nonneg_left (hy σ) hΛ0)) (by positivity)
        _ = _ := by
            rw [hconst]
            ring
    have t6 : ‖∑ e, (𝓚.op (𝓚.potCurrent e y) - 𝓚.potCurrent e (𝓚.op y))‖ ≤
        Λ * (Fintype.card E * 𝓚.stepBound * ν) := by
      calc _ ≤ ∑ _e : E, Λ * 𝓚.stepBound * ν := norm_sum_le_of_le _ fun e _ ↦
              (h𝓚.norm_op_potCurrent_sub_le e y).trans
                (mul_le_mul_of_nonneg_left (hy σ) (mul_nonneg hΛ0 𝓚.stepBound_nonneg))
        _ = _ := by
            rw [hconst]
            ring
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add t1
      ((norm_add_le _ _).trans (add_le_add t2 ((norm_add_le _ _).trans (add_le_add t3 t4))))))
        ((norm_add_le _ _).trans (add_le_add t5 t6))).trans (le_of_eq ?_))
    ring

end FluxHopping

end UniformTrotter

end LGT
