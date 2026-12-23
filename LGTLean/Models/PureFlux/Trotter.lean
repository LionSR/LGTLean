/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.StrongCoupling
import LGTLean.Net.ProductFormula.Unbounded
import LGTLean.Net.TrotterLocal
import Mathlib.Algebra.Order.Chebyshev

/-!
# Trotter errors of the untruncated `U(1)` theory

For the pure `U(1)` theory on a finite lattice of any kind, with all integer fluxes,
`H = (g²/2) ∑_e l_e² + ∑_p (β_p W_p + h.c.)`, this file bounds the error of the product formulas
over the electric and the magnetic energy (`LGT.PureFlux.norm_lieStep_iterate_sub_le`,
`LGT.PureFlux.norm_strangStep_iterate_sub_le`). Compact QED is the case `β_p = -1 / (2 g²)`, with
`L = 4` links around a plaquette.

The electric energy `H_E` is unbounded, and every bound in terms of `‖H_E‖` diverges with a cutoff
of the fluxes. The bounds here have no cutoff: they are for a state `ψ` of finitely many flux
configurations, in terms of `‖ψ‖` and `‖H_E ψ‖`. The nested commutators are computed on the flux
basis. A shift by `w` with entries in `{-1, 0, 1}` on at most `L` links changes the energy `ω` by at
most `g² L + ω`, with a square of at most `g⁴ L² / 2 + 4 g² L ω`, and commuting with a second shift
leaves the constant `g² ∑_e w_e w'_e`. Hence `[H_E, H_B]` and `[H_E, [H_E, H_B]]` are bounded
relative to `H_E`, and `[H_B, [H_E, H_B]]` is bounded.

The general statements are in `LGTLean/Net/ProductFormula/Unbounded.lean`.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace PureFlux

open AbelianFlux

/-! ### Diagonal operators and shifts -/

section Shift

variable {X : Type*}

/-- **A diagonal operator bounded relative to another one**: if `|h| ≤ a₁ + a₂ ω`, then
`‖h φ‖ ≤ a₁ ‖φ‖ + a₂ ‖ω φ‖`. -/
theorem norm_toL2_diagEnd_le {h : X → ℂ} {ω : X → ℝ} {a₁ a₂ : ℝ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (hh : ∀ x, ‖h x‖ ≤ a₁ + a₂ * ω x) (φ : X →₀ ℂ) :
    ‖toL2 Finsupp.basisSingleOne (diagEnd h φ)‖ ≤ a₁ * ‖toL2 Finsupp.basisSingleOne φ‖ +
      a₂ * ‖toL2 Finsupp.basisSingleOne (diagEnd (fun x ↦ (ω x : ℂ)) φ)‖ := by
  set g : X → ℂ := fun x ↦ h x / ((a₁ + a₂ * ω x : ℝ) : ℂ) with hg
  have h3 : diagEnd h φ =
      diagEnd g ((a₁ : ℂ) • φ + (a₂ : ℂ) • diagEnd (fun x ↦ (ω x : ℂ)) φ) := by
    ext x
    simp only [diagEnd_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hg]
    by_cases hx : a₁ + a₂ * ω x = 0
    · have h0 : h x = 0 := norm_le_zero_iff.mp ((hh x).trans_eq hx)
      rw [h0]
      simp
    · have hx' : ((a₁ + a₂ * ω x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have e : (a₁ : ℂ) * φ x + a₂ * (ω x * φ x) = ((a₁ + a₂ * ω x : ℝ) : ℂ) * φ x := by
        push_cast
        ring
      rw [e, ← mul_assoc, div_mul_cancel₀ _ hx']
  have h4 : IsL2Bounded (Finsupp.basisSingleOne (R := ℂ) (ι := X)) (diagEnd g) 1 :=
    isL2Bounded_of_basis (a := g) (σ := id) (fun x ↦ by simp) Function.injective_id.injOn
      zero_le_one fun x ↦ by
        rw [hg]
        dsimp only
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ((norm_nonneg _).trans (hh x))]
        exact div_le_one_of_le₀ (hh x) ((norm_nonneg _).trans (hh x))
  rw [h3]
  refine (h4 _).trans ?_
  rw [one_mul, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h₁,
    Real.norm_of_nonneg h₂]

variable [AddCommGroup X]

/-- Raising by `w` after a diagonal operator is not longer than the diagonal operator. -/
theorem norm_toL2_raise_mul_diagEnd_le (w : X) {h : X → ℂ} {ω : X → ℝ} {a₁ a₂ : ℝ} (h₁ : 0 ≤ a₁)
    (h₂ : 0 ≤ a₂) (hh : ∀ x, ‖h x‖ ≤ a₁ + a₂ * ω x) (φ : X →₀ ℂ) :
    ‖toL2 Finsupp.basisSingleOne ((raise (𝕜 := ℂ) w * diagEnd h) φ)‖ ≤
      a₁ * ‖toL2 Finsupp.basisSingleOne φ‖ +
        a₂ * ‖toL2 Finsupp.basisSingleOne (diagEnd (fun x ↦ (ω x : ℂ)) φ)‖ := by
  have h3 : IsL2Bounded (Finsupp.basisSingleOne (R := ℂ) (ι := X)) (raise (𝕜 := ℂ) w) 1 :=
    isL2Bounded_of_basis (a := fun _ ↦ 1) (σ := (· + w)) (fun x ↦ by simp)
      (add_left_injective w).injOn zero_le_one fun _ ↦ by simp
  refine (h3 _).trans ?_
  rw [one_mul]
  exact norm_toL2_diagEnd_le h₁ h₂ hh φ

/-- `[ω, R_w h] = R_w h (ω(· + w) - ω)` for the shift `R_w` and diagonal `ω` and `h`. -/
theorem lie_diagEnd_raise_mul (ω h : X → ℂ) (w : X) :
    ⁅diagEnd ω, raise (𝕜 := ℂ) w * diagEnd h⁆ =
      raise w * diagEnd fun x ↦ h x * (ω (x + w) - ω x) := by
  refine Finsupp.lhom_ext fun x c ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply]
  simp only [mul_apply_eq_comp, diagEnd_single, raise_single, ← Finsupp.single_sub]
  congr 1
  ring

/-- `[R_w, R_v h] = R_{w + v} (h - h(· + w))`. -/
theorem lie_raise_raise_mul (h : X → ℂ) (w v : X) :
    ⁅raise (𝕜 := ℂ) w, raise v * diagEnd h⁆ = raise (w + v) * diagEnd fun x ↦ h x - h (x + w) := by
  refine Finsupp.lhom_ext fun x c ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply]
  simp only [mul_apply_eq_comp, diagEnd_single, raise_single]
  rw [show x + v + w = x + (w + v) by abel, show x + w + v = x + (w + v) by abel,
    ← Finsupp.single_sub]
  congr 1
  ring

end Shift

/-! ### Sums of shifts of integer fluxes -/

section Commutators

variable {E Q : Type*} [Fintype E] [Fintype Q] (g2 : ℝ) (γ : Q → ℂ) (W : Q → E → ℤ)

/-- The change `(g²/2) ∑_e (2 l_e w_e + w_e²)` of the electric energy if the fluxes are raised by
`w`. -/
def energyChange (w l : E → ℤ) : ℝ := ∑ e, g2 / 2 * (2 * l e * w e + (w e : ℝ) ^ 2)

theorem electricEnergy_add_sub (w l : E → ℤ) :
    electricEnergy g2 (l + w) - electricEnergy g2 l = energyChange g2 w l := by
  rw [electricEnergy, electricEnergy, energyChange, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Pi.add_apply]
  push_cast
  ring

theorem energyChange_sub (w v l : E → ℤ) :
    energyChange g2 v l - energyChange g2 v (l + w) = -(g2 * ∑ e, (w e : ℝ) * v e) := by
  rw [energyChange, energyChange, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Pi.add_apply]
  push_cast
  ring

variable {g2} {L : ℕ}

/-- A shift by at most one on at most `L` links changes the electric energy `ω` by at most
`g² L + ω`, and the square of the change is at most `g⁴ L² / 2 + 4 g² L ω`. -/
theorem abs_energyChange_le (hg : 0 ≤ g2) {w : E → ℤ} (hw : ∀ e, |w e| ≤ 1)
    (hL : (Finset.univ.filter fun e ↦ w e ≠ 0).card ≤ L) (l : E → ℤ) :
    |energyChange g2 w l| ≤ g2 * L + 1 * electricEnergy g2 l ∧
      energyChange g2 w l ^ 2 ≤ g2 ^ 2 / 2 * L ^ 2 + 4 * g2 * L * electricEnergy g2 l := by
  set s := Finset.univ.filter fun e ↦ w e ≠ 0
  have h1 : energyChange g2 w l = ∑ e ∈ s, g2 / 2 * (2 * l e * w e + (w e : ℝ) ^ 2) := by
    refine (Finset.sum_filter_of_ne fun e _ h ↦ ?_).symm
    exact fun h0 ↦ h (by simp [h0])
  have hw' : ∀ e, |(w e : ℝ)| ≤ 1 := fun e ↦ by exact_mod_cast hw e
  have hL' : (s.card : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : ∀ e, |2 * (l e : ℝ) * w e + (w e : ℝ) ^ 2| ≤ 2 * |(l e : ℝ)| + 1 := fun e ↦ by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_two]
      exact mul_le_of_le_one_right (by positivity) (hw' e)
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hw' e)
  have h3 : ∑ e ∈ s, g2 / 2 * (l e : ℝ) ^ 2 ≤ electricEnergy g2 l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
  constructor
  · rw [h1]
    calc _ ≤ ∑ e ∈ s, g2 / 2 * (2 + (l e : ℝ) ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (div_nonneg hg zero_le_two)]
          refine mul_le_mul_of_nonneg_left ((h2 e).trans ?_) (div_nonneg hg zero_le_two)
          nlinarith [sq_nonneg (|(l e : ℝ)| - 1), sq_abs (l e : ℝ)]
      _ = g2 * s.card + ∑ e ∈ s, g2 / 2 * (l e : ℝ) ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by rw [one_mul]; gcongr
  · rw [h1]
    calc _ ≤ (s.card : ℝ) * ∑ e ∈ s, (g2 / 2 * (2 * l e * w e + (w e : ℝ) ^ 2)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ L * ∑ e ∈ s, (g2 / 2) ^ 2 * (2 + 8 * (l e : ℝ) ^ 2) := by
          refine mul_le_mul hL' (Finset.sum_le_sum fun e _ ↦ ?_)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
          rw [mul_pow, ← sq_abs (2 * (l e : ℝ) * w e + (w e : ℝ) ^ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (g2 / 2))
          have h4 := pow_le_pow_left₀ (abs_nonneg _) (h2 e) 2
          nlinarith [sq_nonneg (2 * |(l e : ℝ)| - 1), sq_abs (l e : ℝ)]
      _ = g2 ^ 2 / 2 * (L * s.card) + 4 * g2 * L * ∑ e ∈ s, g2 / 2 * (l e : ℝ) ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := by
          rw [sq (L : ℝ)]
          gcongr

/-- The electric energy as an operator. -/
def electricEnd (g2 : ℝ) : Module.End ℂ ((E → ℤ) →₀ ℂ) :=
  diagEnd fun l ↦ (electricEnergy g2 l : ℂ)

/-- A sum of shifts of the fluxes. -/
def shiftSum : Module.End ℂ ((E → ℤ) →₀ ℂ) := ∑ q, γ q • raise (W q)

theorem ring_lie_smul {R : Type*} [Ring R] [Algebra ℂ R] (a : ℂ) (x y : R) :
    ⁅x, a • y⁆ = a • ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem lie_electricEnd_shiftSum (g2 : ℝ) : ⁅electricEnd (E := E) g2, shiftSum γ W⁆ =
    ∑ q, γ q • (raise (W q) * diagEnd fun l ↦ (energyChange g2 (W q) l : ℂ)) := by
  have h1 : ∀ w : E → ℤ, (raise w : Module.End ℂ ((E → ℤ) →₀ ℂ)) = raise w * diagEnd fun _ ↦ 1 :=
    fun w ↦ Finsupp.lhom_ext fun x c ↦ by simp [mul_apply_eq_comp]
  rw [shiftSum, ProductFormula.lie_finset_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [ring_lie_smul]
  congr 1
  conv_lhs => rw [h1, electricEnd, lie_diagEnd_raise_mul]
  congr 2
  funext l
  rw [← electricEnergy_add_sub]
  push_cast
  ring

theorem lie_electricEnd_lie (g2 : ℝ) :
    ⁅electricEnd (E := E) g2, ⁅electricEnd (E := E) g2, shiftSum γ W⁆⁆ =
    ∑ q, γ q • (raise (W q) * diagEnd fun l ↦ ((energyChange g2 (W q) l ^ 2 : ℝ) : ℂ)) := by
  rw [lie_electricEnd_shiftSum, ProductFormula.lie_finset_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [ring_lie_smul, electricEnd, lie_diagEnd_raise_mul]
  congr 3
  funext l
  rw [← electricEnergy_add_sub]
  push_cast
  ring

theorem lie_shiftSum_lie (g2 : ℝ) : ⁅shiftSum γ W, ⁅electricEnd (E := E) g2, shiftSum γ W⁆⁆ =
    ∑ q, ∑ q', (γ q * γ q') • (raise (W q + W q') * diagEnd fun _ ↦
      ((-(g2 * ∑ e, (W q e : ℝ) * W q' e) : ℝ) : ℂ)) := by
  rw [lie_electricEnd_shiftSum]
  conv_lhs => rw [shiftSum]
  rw [ProductFormula.finset_sum_lie]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [ProductFormula.lie_finset_sum]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [ring_lie_smul, ProductFormula.ring_smul_lie, lie_raise_raise_mul, smul_smul, mul_comm]
  congr 3
  funext l
  rw [← energyChange_sub g2 (W q) (W q') l]
  push_cast
  ring

/-! ### Bounds -/

omit [Fintype E] in
/-- The sum of the shifts has norm at most the sum of the absolute values of its coefficients. -/
theorem isL2Bounded_shiftSum : IsL2Bounded (fluxBasis ℤ E) (shiftSum γ W) (∑ q, ‖γ q‖) :=
  IsL2Bounded.sum _ fun q _ ↦ by
    have h := (isAdjointPair_raise (E := E) (W q)).isL2Bounded zero_le_one fun _ ↦ by simp
    simpa using h.smul (γ q)

variable {γ W}

/-- A sum of shifts after diagonal operators, bounded relative to the electric energy. -/
theorem norm_sum_shift_le {g2 a₁ a₂ : ℝ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) {h : Q → (E → ℤ) → ℝ}
    (hh : ∀ q l, |h q l| ≤ a₁ + a₂ * electricEnergy g2 l) (φ : (E → ℤ) →₀ ℂ) :
    ‖toL2 (fluxBasis ℤ E)
        ((∑ q, γ q • (raise (𝕜 := ℂ) (W q) * diagEnd fun l ↦ (h q l : ℂ))) φ)‖ ≤
      a₁ * (∑ q, ‖γ q‖) * ‖toL2 (fluxBasis ℤ E) φ‖ +
        a₂ * (∑ q, ‖γ q‖) * ‖toL2 (fluxBasis ℤ E) (electricEnd g2 φ)‖ := by
  rw [LinearMap.sum_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ q, ‖γ q‖ * (a₁ * ‖toL2 (fluxBasis ℤ E) φ‖ +
        a₂ * ‖toL2 (fluxBasis ℤ E) (electricEnd g2 φ)‖) := Finset.sum_le_sum fun q _ ↦ by
          rw [LinearMap.smul_apply, map_smul, norm_smul]
          refine mul_le_mul_of_nonneg_left (norm_toL2_raise_mul_diagEnd_le _ h₁ h₂ (fun l ↦ ?_) φ)
            (norm_nonneg _)
          rw [Complex.norm_real]
          exact hh q l
    _ = _ := by
      rw [← Finset.sum_mul]
      ring

variable (hg : 0 ≤ g2) (hW : ∀ q e, |W q e| ≤ 1)
  (hL : ∀ q, (Finset.univ.filter fun e ↦ W q e ≠ 0).card ≤ L)

include hg hW hL

/-- `‖[D, B] φ‖ ≤ Γ (g² L ‖φ‖ + ‖D φ‖)`. -/
theorem norm_lie_electricEnd_le (φ : (E → ℤ) →₀ ℂ) :
    ‖toL2 (fluxBasis ℤ E) (⁅electricEnd (E := E) g2, shiftSum γ W⁆ φ)‖ ≤
      g2 * L * (∑ q, ‖γ q‖) * ‖toL2 (fluxBasis ℤ E) φ‖ +
        1 * (∑ q, ‖γ q‖) * ‖toL2 (fluxBasis ℤ E) (electricEnd g2 φ)‖ := by
  rw [lie_electricEnd_shiftSum]
  exact norm_sum_shift_le (by positivity) zero_le_one
    (fun q l ↦ (abs_energyChange_le hg (hW q) (hL q) l).1) φ

/-- `‖[D, [D, B]] φ‖ ≤ Γ (g⁴ L² ‖φ‖ / 2 + 4 g² L ‖D φ‖)`. -/
theorem norm_lie_electricEnd_lie_le (φ : (E → ℤ) →₀ ℂ) :
    ‖toL2 (fluxBasis ℤ E) (⁅electricEnd (E := E) g2, ⁅electricEnd (E := E) g2, shiftSum γ W⁆⁆ φ)‖ ≤
      g2 ^ 2 / 2 * L ^ 2 * (∑ q, ‖γ q‖) * ‖toL2 (fluxBasis ℤ E) φ‖ +
        4 * g2 * L * (∑ q, ‖γ q‖) * ‖toL2 (fluxBasis ℤ E) (electricEnd g2 φ)‖ := by
  rw [lie_electricEnd_lie]
  refine norm_sum_shift_le (by positivity) (by positivity) (fun q l ↦ ?_) φ
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (abs_energyChange_le hg (hW q) (hL q) l).2

omit hW hL in
/-- `‖[B, [D, B]]‖ ≤ g² ∑_{q q'} |γ_q| |γ_q'| |w_q · w_q'|`. -/
theorem isL2Bounded_lie_shiftSum_lie :
    IsL2Bounded (fluxBasis ℤ E) ⁅shiftSum γ W, ⁅electricEnd (E := E) g2, shiftSum γ W⁆⁆
      (g2 * ∑ q, ∑ q', ‖γ q‖ * ‖γ q'‖ * |∑ e, (W q e : ℝ) * W q' e|) := by
  rw [lie_shiftSum_lie, Finset.mul_sum]
  refine IsL2Bounded.sum _ fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine IsL2Bounded.sum _ fun q' _ ↦ fun φ ↦ ?_
  rw [LinearMap.smul_apply, map_smul, norm_smul, norm_mul]
  have h := norm_toL2_raise_mul_diagEnd_le (W q + W q') (ω := fun _ ↦ 0)
    (h := fun _ ↦ ((-(g2 * ∑ e, (W q e : ℝ) * W q' e) : ℝ) : ℂ))
    (a₁ := g2 * |∑ e, (W q e : ℝ) * W q' e|) (a₂ := 0) (by positivity) le_rfl (fun _ ↦ by
      rw [Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
        zero_mul, add_zero]) φ
  rw [zero_mul, add_zero] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end Commutators

/-! ### The product formulas -/

section Model

variable {V E : Type*} (Λ : Lattice V E) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) [DecidableEq E]

/-- The magnetic energy `∑_p (β_p W_p + h.c.)` on the integer fluxes. -/
def magneticEnd : Module.End ℂ ((E → ℤ) →₀ ℂ) := ∑ p, loopTerm 1 Λ plaq β p

theorem magneticEnd_eq : magneticEnd Λ plaq β =
    shiftSum (Sum.elim β fun p ↦ star (β p)) fun q ↦ (withReverse Λ plaq q).2.flow := by
  rw [magneticEnd, shiftSum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [withReverse, Sum.elim_inl, Sum.elim_inr, Lattice.Path.flow_reverse, loopTerm,
    ← raise_neg]
  congr 3
  · funext e; simp
  · congr 1; funext e; simp

theorem isL2Bounded_magneticEnd :
    IsL2Bounded (fluxBasis ℤ E) (magneticEnd Λ plaq β) (2 * ∑ p, ‖β p‖) := by
  have h := isL2Bounded_shiftSum (Sum.elim β fun p ↦ star (β p))
    fun q ↦ (withReverse Λ plaq q).2.flow
  rw [← magneticEnd_eq, Fintype.sum_sum_type] at h
  simpa [two_mul] using h

/-- The magnetic energy is symmetric. -/
theorem isSymmetric_magneticEnd :
    (extendL2 (fluxBasis ℤ E) (magneticEnd Λ plaq β) :
      ℓ²(E → ℤ, ℂ) →ₗ[ℂ] ℓ²(E → ℤ, ℂ)).IsSymmetric :=
  isSymmetric_extendL2 (isL2Bounded_magneticEnd Λ plaq β) fun x y ↦ by
    simp only [magneticEnd, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦
      ((isAdjointPair_raise _).smul (β p)).basisInner_add_apply x y

/-- **The unitary group of the magnetic energy**, `e^{-itH_B}`: in the plaquette basis a product of
multiplications by phases. -/
def magneticFlow : UnitaryFlow ℓ²(E → ℤ, ℂ) :=
  UnitaryFlow.boundedFlow _ (isSymmetric_magneticEnd Λ plaq β)

variable {Λ plaq}

omit [Fintype P] in
theorem abs_flow_withReverse_le (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (q : P ⊕ P) (e : E) :
    |(withReverse Λ plaq q).2.flow e| ≤ 1 := by
  rcases q with p | p
  · exact hflow p e
  · simpa [withReverse, Lattice.Path.flow_reverse] using hflow p e

omit [Fintype P] in
theorem card_flow_withReverse_le [Fintype E] {L : ℕ}
    (hL : ∀ p, (Finset.univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card ≤ L) (q : P ⊕ P) :
    (Finset.univ.filter fun e ↦ (withReverse Λ plaq q).2.flow e ≠ 0).card ≤ L := by
  rcases q with p | p
  · exact hL p
  · simpa [withReverse, Lattice.Path.flow_reverse] using hL p

variable (Λ plaq)

variable {G : Type*} [Group G] (χ : Multiplicative ℤ →* G →* ℂˣ) {c : G →* ℂˣ}
  (hc : χ (Multiplicative.ofAdd 1) = c) [DecidableEq V] [Fintype V] [Fintype E] (g2 : ℝ)

theorem hermitianHamiltonian_eq_add :
    hermitianHamiltonian χ 1 hc Λ plaq β (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) =
      electricEnd g2 + magneticEnd Λ plaq β :=
  hermitianHamiltonian_eq χ 1 hc Λ plaq β _

omit [DecidableEq E] in
theorem electricEnd_basis (l : E → ℤ) : electricEnd g2 (fluxBasis ℤ E l) =
    (electricEnergy g2 l : ℂ) • fluxBasis ℤ E l := by
  simp [electricEnd]

omit [DecidableEq E] [Fintype E] in
theorem sum_norm_withReverse :
    ∑ q, ‖Sum.elim β (fun p ↦ star (β p)) q‖ = 2 * ∑ p, ‖β p‖ := by
  simp [Fintype.sum_sum_type, two_mul]

variable {g2} {U : UnitaryFlow ℓ²(E → ℤ, ℂ)}
  (hU : IsGeneratedBy (fluxBasis ℤ E) U
    (hermitianHamiltonian χ 1 hc Λ plaq β fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2)) (hg : 0 ≤ g2)
  (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {L : ℕ}
  (hL : ∀ p, (Finset.univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card ≤ L)

include hU hg hflow hL

/-- **The first-order Trotter error of the untruncated `U(1)` theory.** Let
`H = (g²/2) ∑_e l_e² + ∑_p (β_p W_p + h.c.)` on integer fluxes, with loops of at most `L` links, and
let `Γ = 2 ∑_p |β_p|`. For a state `ψ` of finitely many flux configurations, with electric energy
operator `H_E = (g²/2) ∑_e l_e²`, the error of `N` steps `e^{-itH_E/N} e^{-itH_B/N}` is at most
`Γ (g² L ‖ψ‖ + ‖H_E ψ‖ + 2 Γ ‖ψ‖) t² / (2 N)`. No cutoff of the fluxes appears. -/
theorem norm_lieStep_iterate_sub_le (ψ : (E → ℤ) →₀ ℂ) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (electricEnergy g2) (t / N)
        (magneticFlow Λ plaq β (t / N) y))^[N] (toL2 (fluxBasis ℤ E) ψ) -
        U t (toL2 (fluxBasis ℤ E) ψ)‖ ≤
      (2 * ∑ p, ‖β p‖) * (g2 * L * ‖toL2 (fluxBasis ℤ E) ψ‖ +
        ‖toL2 (fluxBasis ℤ E) (electricEnd g2 ψ)‖ +
        2 * (2 * ∑ p, ‖β p‖) * ‖toL2 (fluxBasis ℤ E) ψ‖) / 2 * (|t| ^ 2 / N) := by
  rw [hermitianHamiltonian_eq_add] at hU
  have h1 := fun φ ↦ norm_lie_electricEnd_le (γ := Sum.elim β fun p ↦ star (β p)) hg
    (abs_flow_withReverse_le hflow) (card_flow_withReverse_le hL) φ
  rw [← magneticEnd_eq, sum_norm_withReverse] at h1
  refine (hU.norm_lieStep_iterate_sub_le (electricEnd_basis g2) (by positivity)
    (isL2Bounded_magneticEnd Λ plaq β) (isSymmetric_magneticEnd Λ plaq β) (by positivity)
    (by positivity) h1 ψ t hN).trans_eq ?_
  ring

/-- **The second-order Trotter error of the untruncated `U(1)` theory.** In the notation of
`LGT.PureFlux.norm_lieStep_iterate_sub_le`, and with
`d = 4 g² ∑_{p p'} |β_p| |β_p'| |∑_e w_p(e) w_p'(e)|`, where `w_p(e) ∈ {-1, 0, 1}` is the flow of
the loop `p` through the link `e`, the error of `N` steps `e^{-itH_E/2N} e^{-itH_B/N} e^{-itH_E/2N}`
is at most `(d ‖ψ‖ / 12 + Γ (g⁴ L² ‖ψ‖ / 2 + 4 g² L (‖H_E ψ‖ + 2 Γ ‖ψ‖)) / 24) |t|³ / N²`. Only
loops with a common link contribute to `d`. -/
theorem norm_strangStep_iterate_sub_le (ψ : (E → ℤ) →₀ ℂ) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (electricEnergy g2) (t / N / 2) (magneticFlow Λ plaq β (t / N)
          (diagonalFlow (electricEnergy g2) (t / N / 2) y)))^[N] (toL2 (fluxBasis ℤ E) ψ) -
        U t (toL2 (fluxBasis ℤ E) ψ)‖ ≤
      (4 * g2 * (∑ p, ∑ p', ‖β p‖ * ‖β p'‖ *
          |∑ e, ((plaq p).2.flow e : ℝ) * (plaq p').2.flow e|) * ‖toL2 (fluxBasis ℤ E) ψ‖ / 12 +
        (2 * ∑ p, ‖β p‖) * (g2 ^ 2 / 2 * L ^ 2 * ‖toL2 (fluxBasis ℤ E) ψ‖ +
          4 * g2 * L * (‖toL2 (fluxBasis ℤ E) (electricEnd g2 ψ)‖ +
            2 * (2 * ∑ p, ‖β p‖) * ‖toL2 (fluxBasis ℤ E) ψ‖)) / 24) * (|t| ^ 3 / N ^ 2) := by
  rw [hermitianHamiltonian_eq_add] at hU
  have h1 := fun φ ↦ norm_lie_electricEnd_le (γ := Sum.elim β fun p ↦ star (β p)) hg
    (abs_flow_withReverse_le hflow) (card_flow_withReverse_le hL) φ
  have h3 := fun φ ↦ norm_lie_electricEnd_lie_le (γ := Sum.elim β fun p ↦ star (β p)) hg
    (abs_flow_withReverse_le hflow) (card_flow_withReverse_le hL) φ
  have h2 := isL2Bounded_lie_shiftSum_lie (γ := Sum.elim β fun p ↦ star (β p))
    (W := fun q ↦ (withReverse Λ plaq q).2.flow) hg
  rw [← magneticEnd_eq, sum_norm_withReverse] at h1 h3
  rw [← magneticEnd_eq] at h2
  refine (hU.norm_strangStep_iterate_sub_le (electricEnd_basis g2) (by positivity)
    (isL2Bounded_magneticEnd Λ plaq β) (isSymmetric_magneticEnd Λ plaq β) ⟨_, _, h1⟩ h2
    (by positivity) h3 ψ t hN).trans_eq ?_
  have h4 : ∑ q, ∑ q', ‖Sum.elim β (fun p ↦ star (β p)) q‖ *
      ‖Sum.elim β (fun p ↦ star (β p)) q'‖ *
        |∑ e, ((withReverse Λ plaq q).2.flow e : ℝ) * (withReverse Λ plaq q').2.flow e| =
      4 * ∑ p, ∑ p', ‖β p‖ * ‖β p'‖ *
        |∑ e, ((plaq p).2.flow e : ℝ) * (plaq p').2.flow e| := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, withReverse,
      Lattice.Path.flow_reverse, Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg,
      Finset.sum_neg_distrib, abs_neg, norm_star, Finset.sum_add_distrib]
    ring
  rw [h4]
  ring

end Model

end PureFlux

end LGT

end
