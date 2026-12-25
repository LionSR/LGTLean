/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Source
import LGTLean.Net.BasisInner
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The sign of the chiral condensate of the free staggered chain

Without the electric energy the spin Hamiltonian of the Schwinger model on `N` sites is the chain
`H = x Σ_n (σ⁺_n σ⁻_{n+1} + σ⁻_n σ⁺_{n+1}) + (μ/2) Σ_n (1 + (-1)^n σᶻ_n)`, and the condensate is the
expectation value of `Σ̂ = (√x / N) Σ_n (-1)^n (1 + σᶻ_n)/2` in a ground state. For an even number
of sites

`Σ̂ = (√x / N) (∂H/∂μ - N/2)`,

so the condensate is `(√x / N) (dE₀/dμ - N/2)` for the ground state energy `E₀`
(`LGT.Schwinger.condensate_eq_of_hasDerivAt`). The spin flip exchanges occupied and empty sites; it
preserves the hopping term and changes the sign of `Σ̂`. Hence the condensate is not positive in any
ground state with `μ > 0` (`LGT.Schwinger.condensate_nonpos`).

**Local fix (sign of the free condensate):** arXiv:1310.4118, lines 154–158, gives the ground state
energy `E₀ = μN/2 - Σ_q √(μ² + 4x² cos²(qπ/(N+1)))` and derives from `dE₀/dμ` the positive value
`(√x / N) Σ_q μ / √(μ² + 4x² cos²(qπ/(N+1)))`. The derivative gives the opposite sign
(`LGT.Schwinger.condensate_eq_neg_printed`), and the printed value is not taken in any ground state
(`LGT.Schwinger.condensate_ne_printed`). See
`docs/paper-gaps/bccjs13_free_condensate_sign.tex`.

The formula for `E₀` is not proved here; it is a hypothesis of
`LGT.Schwinger.condensate_eq_neg_printed` only.

## Main definitions

* `LGT.Schwinger.freeChain`, `LGT.Schwinger.condensateOp` — `H` and `Σ̂`.
* `LGT.Schwinger.expectation`, `LGT.Schwinger.IsGroundVector` — expectation values and ground
  states.
* `LGT.Schwinger.printedFreeCondensate` — the value printed in the source.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open FluxMatter

variable {L : ℕ}

/-- The value of `σᶻ`: `1` at an occupied and `-1` at an empty site. -/
def signValue (b : Bool) : ℝ :=
  if b then 1 else -1

/-- **The free staggered chain** on `N = L + 1` sites. Source: arXiv:1310.4118, `eq:H`, without the
electric energy. -/
def freeChain (L : ℕ) (x μ : ℝ) : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ) :=
  ∑ e : Fin L, (x : ℂ) • (hopEff ℂ (Fin.castSucc e) (Fin.succ e) +
      hopEff ℂ (Fin.succ e) (Fin.castSucc e)) +
    diagEnd fun occ ↦
      ((μ / 2 * ∑ n : Fin (L + 1), (1 + (-1) ^ (n : ℕ) * signValue (occ n)) : ℝ) : ℂ)

/-- **The operator of the chiral condensate**, `(√x / N) Σ_n (-1)^n (1 + σᶻ_n)/2`. Source:
arXiv:1310.4118, lines 143–145. -/
def condensateOp (L : ℕ) (x : ℝ) : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ) :=
  diagEnd fun occ ↦
    ((√x / (L + 1) * ∑ n : Fin (L + 1), (-1) ^ (n : ℕ) * ((1 + signValue (occ n)) / 2) : ℝ) : ℂ)

/-- The free chain is the effective Hamiltonian of the Schwinger model without electric energy, up
to the constant of the mass term. -/
theorem freeChain_eq_effectiveHamiltonian (x μ : ℝ) :
    freeChain L x μ =
      effectiveHamiltonian (1 : ℤ) (bccjBackground 0) (x : ℂ) (fun _ ↦ 0) (bccjMass (μ : ℂ)) +
        diagEnd fun _ ↦ ((μ / 2 * ∑ n : Fin (L + 1), (1 - (-1) ^ (n : ℕ)) : ℝ) : ℂ) := by
  have h : (diagEnd fun occ : Fin (L + 1) → Bool ↦
      ((μ / 2 * ∑ n : Fin (L + 1), (1 + (-1) ^ (n : ℕ) * signValue (occ n)) : ℝ) : ℂ)) =
      (diagEnd fun occ ↦ ∑ v, bccjMass (μ : ℂ) v * if occ v then 1 else 0) +
        diagEnd fun _ ↦ ((μ / 2 * ∑ n : Fin (L + 1), (1 - (-1) ^ (n : ℕ)) : ℝ) : ℂ) := by
    refine Finsupp.lhom_ext fun occ z ↦ ?_
    rw [LinearMap.add_apply, diagEnd_single, diagEnd_single, diagEnd_single, ← Finsupp.single_add,
      ← add_mul]
    congr 2
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    cases h : occ n <;>
      simp only [signValue, bccjMass, ite_true, Bool.false_eq_true, ite_false] <;>
      push_cast <;> ring
  have h0 : (diagEnd fun occ : Fin (L + 1) → Bool ↦
      ∑ e, (fun _ : ℤ ↦ (0 : ℂ)) (fluxIn (1 : ℤ) (bccjBackground 0) occ e)) = 0 :=
    Finsupp.lhom_ext fun occ z ↦ by simp
  rw [freeChain, effectiveHamiltonian, h, h0]
  simp only [smul_add, sum_add_distrib]
  abel

/-! ### Expectation values and ground states -/

/-- The expectation value `⟨ψ, T ψ⟩` in the occupation basis. -/
def expectation (T : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ))
    (ψ : (Fin (L + 1) → Bool) →₀ ℂ) : ℝ :=
  (basisInner Finsupp.basisSingleOne ψ (T ψ)).re

/-- A normalized vector whose energy is the lowest one among all normalized vectors. -/
def IsGroundVector (H : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ))
    (ψ : (Fin (L + 1) → Bool) →₀ ℂ) : Prop :=
  basisInner Finsupp.basisSingleOne ψ ψ = 1 ∧
    ∀ φ, basisInner Finsupp.basisSingleOne φ φ = 1 → expectation H ψ ≤ expectation H φ

theorem expectation_add (S T : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ))
    (ψ : (Fin (L + 1) → Bool) →₀ ℂ) :
    expectation (S + T) ψ = expectation S ψ + expectation T ψ := by
  rw [expectation, LinearMap.add_apply, map_add, Complex.add_re, expectation, expectation]

theorem expectation_ofReal_smul (r : ℝ) (T : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ))
    (ψ : (Fin (L + 1) → Bool) →₀ ℂ) :
    expectation ((r : ℂ) • T) ψ = r * expectation T ψ := by
  rw [expectation, LinearMap.smul_apply, map_smul, smul_eq_mul, Complex.re_ofReal_mul, expectation]

/-- The spin flip, which exchanges occupied and empty sites. -/
def spinFlip (L : ℕ) : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ) :=
  shiftEnd ℂ fun occ n ↦ !occ n

theorem spinFlip_apply (ψ : (Fin (L + 1) → Bool) →₀ ℂ) (occ : Fin (L + 1) → Bool) :
    spinFlip L ψ occ = ψ fun n ↦ !occ n := by
  have hinv : Function.Involutive fun (occ : Fin (L + 1) → Bool) n ↦ !occ n := fun o ↦ by
    funext n
    simp
  have h := Finsupp.mapDomain_apply_of_injective hinv.injective ψ fun n ↦ !occ n
  simp only [Bool.not_not] at h
  exact h

theorem basisInner_spinFlip (ψ φ : (Fin (L + 1) → Bool) →₀ ℂ) :
    basisInner Finsupp.basisSingleOne (spinFlip L ψ) (spinFlip L φ) =
      basisInner Finsupp.basisSingleOne ψ φ := by
  have hinv : Function.Involutive fun (occ : Fin (L + 1) → Bool) n ↦ !occ n := fun o ↦ by
    funext n
    simp
  rw [basisInner_eq_sum _ (subset_univ _), basisInner_eq_sum _ (subset_univ _)]
  simp only [Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, spinFlip_apply]
  exact Equiv.sum_comp (hinv.toPerm _) fun occ ↦ star (ψ occ) * φ occ

/-- The spin flip reverses a hop. -/
theorem spinFlip_mul_hopEff {x y : Fin (L + 1)} (hxy : x ≠ y) :
    spinFlip L * hopEff ℂ x y = hopEff ℂ y x * spinFlip L := by
  refine Finsupp.lhom_ext' fun occ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, hopEff_single,
    spinFlip, shiftEnd_single]
  have hc : (fun n ↦ !hopCfg x y occ n) = hopCfg y x fun n ↦ !occ n := by
    funext n
    simp only [hopCfg, Function.update_apply]
    by_cases h1 : n = x
    · subst h1
      simp [hxy]
    · by_cases h2 : n = y
      · simp [h2, hxy.symm]
      · simp [h1, h2]
  have ha : hopAmp ℂ x y occ = hopAmp ℂ y x fun n ↦ !occ n := by
    rcases hx : occ x with _ | _ <;> rcases hy : occ y with _ | _ <;> simp [hopAmp, hx, hy]
  rw [hc, ha]

/-- The staggered occupation `Σ_n (-1)^n (1 + σᶻ_n)/2` as an operator. -/
def staggeredNumber (L : ℕ) : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ) :=
  diagEnd fun occ ↦
    ((∑ n : Fin (L + 1), (-1) ^ (n : ℕ) * ((1 + signValue (occ n)) / 2) : ℝ) : ℂ)

theorem condensateOp_eq (x : ℝ) :
    condensateOp L x = ((√x / (L + 1) : ℝ) : ℂ) • staggeredNumber L := by
  rw [condensateOp, staggeredNumber, ← diagEnd_const_mul]
  congr 1
  funext occ
  push_cast
  rfl

/-- The staggering signs of an even number of sites cancel. -/
theorem sum_staggering_eq_zero (hL : Even (L + 1)) :
    ∑ n : Fin (L + 1), (-1 : ℝ) ^ (n : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ (-1 : ℝ) ^ n), neg_one_geom_sum, ite_eq_left hL]

/-- **The free chain is affine in the mass**: `H = hopping + μ (Σ_n (-1)^n (1 + σᶻ_n)/2 + N/2)` for
an even number `N` of sites. -/
theorem freeChain_eq (hL : Even (L + 1)) (x μ : ℝ) :
    freeChain L x μ = ∑ e : Fin L, (x : ℂ) • (hopEff ℂ (Fin.castSucc e) (Fin.succ e) +
      hopEff ℂ (Fin.succ e) (Fin.castSucc e)) +
        (μ : ℂ) • (staggeredNumber L + (((L + 1 : ℕ) / 2 : ℝ) : ℂ) • 1) := by
  rw [freeChain]
  congr 1
  refine Finsupp.lhom_ext fun occ z ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    staggeredNumber, diagEnd_single, diagEnd_single, Finsupp.smul_single, ← Finsupp.single_add,
    Finsupp.smul_single, smul_eq_mul, smul_eq_mul, ← add_mul, ← mul_assoc]
  congr 2
  rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 1
  have h : ∑ n : Fin (L + 1), (-1 : ℝ) ^ (n : ℕ) * ((1 + signValue (occ n)) / 2) =
      (∑ n : Fin (L + 1), (-1 : ℝ) ^ (n : ℕ) +
        ∑ n : Fin (L + 1), (-1 : ℝ) ^ (n : ℕ) * signValue (occ n)) / 2 := by
    rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun n _ ↦ by ring
  rw [h, sum_staggering_eq_zero hL, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The spin flip changes the sign of the staggered occupation. -/
theorem staggeredNumber_mul_spinFlip (hL : Even (L + 1)) :
    staggeredNumber L * spinFlip L = -(spinFlip L * staggeredNumber L) := by
  refine Finsupp.lhom_ext fun occ z ↦ ?_
  rw [LinearMap.neg_apply, mul_apply_eq_comp, mul_apply_eq_comp, spinFlip, shiftEnd_single,
    staggeredNumber, diagEnd_single, diagEnd_single, shiftEnd_single, ← Finsupp.single_neg,
    ← neg_mul, ← Complex.ofReal_neg]
  congr 3
  rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib, ← sum_staggering_eq_zero hL]
  refine sum_congr rfl fun n _ ↦ ?_
  cases h : occ n <;> simp [signValue, h]

theorem expectation_spinFlip_staggeredNumber (hL : Even (L + 1))
    (ψ : (Fin (L + 1) → Bool) →₀ ℂ) :
    expectation (staggeredNumber L) (spinFlip L ψ) = -expectation (staggeredNumber L) ψ := by
  have h := LinearMap.congr_fun (staggeredNumber_mul_spinFlip hL) ψ
  rw [LinearMap.neg_apply, mul_apply_eq_comp, mul_apply_eq_comp] at h
  rw [expectation, h, map_neg, basisInner_spinFlip, Complex.neg_re, expectation]

theorem expectation_spinFlip_hopping (x : ℝ) (ψ : (Fin (L + 1) → Bool) →₀ ℂ) :
    expectation (∑ e : Fin L, (x : ℂ) • (hopEff ℂ (Fin.castSucc e) (Fin.succ e) +
      hopEff ℂ (Fin.succ e) (Fin.castSucc e))) (spinFlip L ψ) =
    expectation (∑ e : Fin L, (x : ℂ) • (hopEff ℂ (Fin.castSucc e) (Fin.succ e) +
      hopEff ℂ (Fin.succ e) (Fin.castSucc e))) ψ := by
  set T := ∑ e : Fin L, (x : ℂ) • (hopEff ℂ (Fin.castSucc e) (Fin.succ e) +
      hopEff ℂ (Fin.succ e) (Fin.castSucc e)) with hT
  have h : T * spinFlip L = spinFlip L * T := by
    rw [hT, sum_mul, mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    have he : Fin.castSucc e ≠ Fin.succ e := Fin.castSucc_lt_succ.ne
    rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, spinFlip_mul_hopEff he,
      spinFlip_mul_hopEff he.symm, add_comm (hopEff ℂ (Fin.succ e) _ * _)]
  rw [expectation, ← mul_apply_eq_comp, h, mul_apply_eq_comp, basisInner_spinFlip, expectation]

theorem expectation_freeChain (hL : Even (L + 1)) (x μ : ℝ) {ψ : (Fin (L + 1) → Bool) →₀ ℂ}
    (hψ : basisInner Finsupp.basisSingleOne ψ ψ = 1) :
    expectation (freeChain L x μ) ψ =
      expectation (∑ e : Fin L, (x : ℂ) • (hopEff ℂ (Fin.castSucc e) (Fin.succ e) +
        hopEff ℂ (Fin.succ e) (Fin.castSucc e))) ψ +
        μ * (expectation (staggeredNumber L) ψ + (L + 1 : ℕ) / 2) := by
  have h1 : expectation (1 : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ)) ψ = 1 := by
    rw [expectation, one_apply_eq_self, hψ, Complex.one_re]
  rw [freeChain_eq hL, expectation_add, expectation_ofReal_smul, expectation_add,
    expectation_ofReal_smul, h1, mul_one]

/-! ### The condensate -/

/-- **The condensate of the free chain is not positive** in any ground state with `μ > 0`, for every
even number of sites. -/
theorem condensate_nonpos (hL : Even (L + 1)) {x μ : ℝ} (hμ : 0 < μ)
    {ψ : (Fin (L + 1) → Bool) →₀ ℂ} (hψ : IsGroundVector (freeChain L x μ) ψ) :
    expectation (condensateOp L x) ψ ≤ 0 := by
  have hF : basisInner Finsupp.basisSingleOne (spinFlip L ψ) (spinFlip L ψ) = 1 := by
    rw [basisInner_spinFlip, hψ.1]
  have h := hψ.2 _ hF
  rw [expectation_freeChain hL x μ hψ.1, expectation_freeChain hL x μ hF,
    expectation_spinFlip_hopping, expectation_spinFlip_staggeredNumber hL] at h
  rw [condensateOp_eq, expectation_ofReal_smul]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  by_contra! h0
  nlinarith [mul_pos hμ h0]

/-- **The condensate from the ground state energy**: if `E μ'` is a lower bound of the energies for
every mass `μ'`, attained in `ψ` at `μ`, then the condensate in `ψ` is `(√x / N) (dE/dμ - N/2)`.
Source: arXiv:1310.4118, line 154, where the term `N/2` is not mentioned. -/
theorem condensate_eq_of_hasDerivAt (hL : Even (L + 1)) {x μ d : ℝ} {E : ℝ → ℝ}
    (hE : ∀ μ' φ, basisInner Finsupp.basisSingleOne φ φ = 1 →
      E μ' ≤ expectation (freeChain L x μ') φ)
    {ψ : (Fin (L + 1) → Bool) →₀ ℂ} (hψ : basisInner Finsupp.basisSingleOne ψ ψ = 1)
    (hEψ : expectation (freeChain L x μ) ψ = E μ) (hd : HasDerivAt E d μ) :
    expectation (condensateOp L x) ψ = √x / (L + 1) * (d - (L + 1 : ℕ) / 2) := by
  set b := expectation (staggeredNumber L) ψ + (L + 1 : ℕ) / 2 with hb
  have hmin : IsLocalMin (fun μ' ↦ expectation (freeChain L x μ') ψ - E μ') μ :=
    Filter.Eventually.of_forall fun μ' ↦ by
      simp only [hEψ, sub_self]
      exact sub_nonneg.mpr (hE μ' ψ hψ)
  have hder : HasDerivAt (fun μ' ↦ expectation (freeChain L x μ') ψ - E μ') (b - d) μ := by
    refine HasDerivAt.fun_sub (f := fun μ' ↦ expectation (freeChain L x μ') ψ) ?_ hd
    rw [funext fun μ' ↦ expectation_freeChain hL x μ' hψ]
    exact (hasDerivAt_mul_const b).const_add _
  have h0 := hmin.hasDerivAt_eq_zero hder
  rw [condensateOp_eq, expectation_ofReal_smul]
  have h1 : expectation (staggeredNumber L) ψ = d - (L + 1 : ℕ) / 2 := by linarith
  rw [h1]

/-- The ground state energy of the free chain as given in arXiv:1310.4118, line 153, for `N = 2 k`
sites: `μ N/2 - Σ_{q=1}^{N/2} √(μ² + 4 x² cos²(q π/(N+1)))`. -/
def sourceFreeEnergy (k : ℕ) (x μ : ℝ) : ℝ :=
  μ / 2 * (2 * k) - ∑ q ∈ Icc 1 k, √(μ ^ 2 + 4 * x ^ 2 * Real.cos (q * Real.pi / (2 * k + 1)) ^ 2)

/-- The value of the condensate of the free chain printed in arXiv:1310.4118, `eq:freecond`, for
`N = 2 k` sites. -/
def printedFreeCondensate (k : ℕ) (x μ : ℝ) : ℝ :=
  √x / (2 * k) *
    ∑ q ∈ Icc 1 k, μ / √(μ ^ 2 + 4 * x ^ 2 * Real.cos (q * Real.pi / (2 * k + 1)) ^ 2)

theorem hasDerivAt_sourceFreeEnergy (k : ℕ) (x : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    HasDerivAt (sourceFreeEnergy k x) (k - ∑ q ∈ Icc 1 k,
      μ / √(μ ^ 2 + 4 * x ^ 2 * Real.cos (q * Real.pi / (2 * k + 1)) ^ 2)) μ := by
  have h1 : HasDerivAt (fun μ : ℝ ↦ μ / 2 * (2 * k)) (k : ℝ) μ := by
    have h : (fun μ : ℝ ↦ μ / 2 * (2 * k)) = fun μ : ℝ ↦ μ * (k : ℝ) := by
      funext μ
      ring
    rw [h]
    simpa using (hasDerivAt_id μ).mul_const (k : ℝ)
  refine h1.sub (HasDerivAt.fun_sum fun q _ ↦ ?_)
  have hpos : μ ^ 2 + 4 * x ^ 2 * Real.cos (q * Real.pi / (2 * k + 1)) ^ 2 ≠ 0 := by positivity
  have h2 := (((hasDerivAt_pow 2 μ).add_const
    (4 * x ^ 2 * Real.cos (q * Real.pi / (2 * k + 1)) ^ 2)).sqrt hpos)
  refine h2.congr_deriv ?_
  field_simp
  norm_num

/-- **The energy printed in the source gives the condensate with the opposite sign.** If
`E₀ = μN/2 - Σ_q √(…)` is the ground state energy of the chain of `N = 2 k` sites for all masses,
then the condensate in every ground state with `μ ≠ 0` is minus the printed value. -/
theorem condensate_eq_neg_printed {k : ℕ} (hk : L + 1 = 2 * k) {x μ : ℝ} (hμ : μ ≠ 0)
    (hE : ∀ μ' φ, basisInner Finsupp.basisSingleOne φ φ = 1 →
      sourceFreeEnergy k x μ' ≤ expectation (freeChain L x μ') φ)
    {ψ : (Fin (L + 1) → Bool) →₀ ℂ} (hψ : basisInner Finsupp.basisSingleOne ψ ψ = 1)
    (hEψ : expectation (freeChain L x μ) ψ = sourceFreeEnergy k x μ) :
    expectation (condensateOp L x) ψ = -printedFreeCondensate k x μ := by
  have hN : ((L : ℝ) + 1) = 2 * k := by exact_mod_cast hk
  rw [condensate_eq_of_hasDerivAt ⟨k, by omega⟩ hE hψ hEψ (hasDerivAt_sourceFreeEnergy k x hμ),
    printedFreeCondensate, hk, hN]
  push_cast
  ring

/-- **The printed value of the condensate is not taken in any ground state** of the free chain with
`x > 0`, `μ > 0` and an even number of sites. -/
theorem condensate_ne_printed {k : ℕ} (hk : L + 1 = 2 * k) {x μ : ℝ} (hx : 0 < x) (hμ : 0 < μ)
    {ψ : (Fin (L + 1) → Bool) →₀ ℂ} (hψ : IsGroundVector (freeChain L x μ) ψ) :
    expectation (condensateOp L x) ψ ≠ printedFreeCondensate k x μ := by
  refine ((condensate_nonpos ⟨k, by omega⟩ hμ hψ).trans_lt ?_).ne
  have hk0 : 0 < k := by omega
  rw [printedFreeCondensate]
  refine mul_pos (by positivity) (sum_pos (fun q _ ↦ by positivity) ⟨1, by simp; omega⟩)

end Schwinger

end LGT

end
