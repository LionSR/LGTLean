/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.StrongCoupling
import LGTLean.Net.ProductFormula.ChargeSteps

/-!
# Trotter errors of the untruncated `U(1)` theory

For the pure `U(1)` theory on a finite lattice of any kind, with all integer fluxes,
`H = (g²/2) ∑_e l_e² + ∑_p (β_p W_p + h.c.)`, this file bounds the error of the product formulas
over the electric and the magnetic energy (`LGT.PureFlux.norm_lieStep_iterate_sub_le`,
`LGT.PureFlux.norm_strangStep_iterate_sub_le`). Compact QED is the case `β_p = -1 / (2 g²)`, with
`L = 4` links around a plaquette.

The electric energy is unbounded, and every bound in terms of its norm diverges with a cutoff of the
fluxes. The bounds here have no cutoff. They hold for every state `ψ` in the domain of the electric
energy, in terms of the norms `‖l_e ψ‖` and `‖l_e² ψ‖` of the flux and of its square on each link,
and of `χ_e = 2 ∑_{p ∋ e} |β_p|`, the constant that also bounds the leakage of the flux of the link
`e`. The constants are sums over the links: for a state with bounded flux moments on each link the
error is proportional to the number of links.

They are the case of integer charges with a quadratic energy of the theorems in
`LGTLean/Net/ProductFormula/ChargeSteps.lean`.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace PureFlux

open AbelianFlux

variable {V E : Type*} (Λ : Lattice V E) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ)

/-- **The unitary group of the magnetic energy**, `e^{-itH_B}` with
`H_B = ∑_p (β_p W_p + h.c.)`: in the plaquette basis a product of multiplications by phases. -/
def magneticFlow [Finite E] [DecidableEq E] : UnitaryFlow ℓ²(E → ℤ, ℂ) :=
  UnitaryFlow.boundedFlow (extendL2 (fluxBasis ℤ E) (∑ p, loopTerm 1 Λ plaq β p))
    (isSymmetric_extendL2 (C := ∑ p, 2 * ‖β p‖)
      (IsL2Bounded.sum _ fun p _ ↦ ((isAdjointPair_raise _).smul (β p)).isL2Bounded_add_two
        (norm_nonneg _) fun _ ↦ by simp)
      fun x y ↦ by
        simp only [LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ ↦
          ((isAdjointPair_raise _).smul (β p)).basisInner_add_apply x y)

variable {Λ plaq β} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

omit [Fintype P] [DecidableEq V] [Fintype V] [Fintype E] in
/-- **The fluxes are charges of the loops.** -/
theorem chargeSteps [Fintype P] (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) :
    ChargeSteps (fluxBasis ℤ E) (loopTerm 1 Λ plaq β) (fun e l ↦ l e)
      fun e ↦ Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0 :=
  chargeSteps_of_isHeight_natAbs fun e n ↦ isHeight 1 Λ plaq β (η := fun l ↦ (l - n).natAbs)
    (fun l ↦ by omega) (fun l ↦ by omega) hflow e

omit [DecidableEq V] [Fintype V] [Fintype E] [Fintype P] in
/-- The loops commute. -/
theorem commute_loopTerm (p p' : P) :
    Commute (loopTerm (1 : ℤ) Λ plaq β p) (loopTerm (1 : ℤ) Λ plaq β p') := by
  have h1 : ∀ w w' : E → ℤ, Commute (raise (𝕜 := ℂ) w) (raise w') := fun w w' ↦ by
    rw [Commute, SemiconjBy, raise_mul_raise, raise_mul_raise, add_comm]
  simp only [loopTerm, ← raise_neg]
  exact (((h1 _ _).smul_right _).add_right ((h1 _ _).smul_right _)).smul_left _ |>.add_left
    ((((h1 _ _).smul_right _).add_right ((h1 _ _).smul_right _)).smul_left _)

variable {g2 : ℝ}

omit [DecidableEq E] in
private theorem centralDiff_sq_le (hg : 0 ≤ g2) (e : E) (l : E → ℤ) :
    centralDiff (fun n ↦ g2 / 2 * (n : ℝ) ^ 2) (l e) ^ 2 ≤ 2 * g2 * |electricEnergy g2 l| + 0 := by
  have h1 : g2 / 2 * (l e : ℝ) ^ 2 ≤ electricEnergy g2 l :=
    Finset.single_le_sum (f := fun e ↦ g2 / 2 * (l e : ℝ) ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ e)
  rw [centralDiff_mul_sq]
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (mul_nonneg zero_le_two hg)
  calc _ = 2 * g2 * (g2 / 2 * (l e : ℝ) ^ 2) := by ring
    _ ≤ _ := by linarith

omit [DecidableEq E] in
/-- The moments in terms of the flux of a link. -/
private theorem moment_eq (hg : 0 ≤ g2) (e : E)
    (x : (diagonalFlow (electricEnergy (E := E) g2)).generatorGraph) :
    ChargeSteps.moment (fluxBasis ℤ E) (electricEnergy g2) (fun e l ↦ l e)
        (fun _ n ↦ g2 / 2 * (n : ℝ) ^ 2) e x =
      g2 * ‖graphMul (fluxBasis ℤ E) (electricEnergy g2) (fun l ↦ (l e : ℝ)) x‖ ∧
    ChargeSteps.moment₂ (fluxBasis ℤ E) (electricEnergy g2) (fun e l ↦ l e)
        (fun _ n ↦ g2 / 2 * (n : ℝ) ^ 2) e x =
      g2 ^ 2 * ‖graphMul (fluxBasis ℤ E) (electricEnergy g2) (fun l ↦ (l e : ℝ) ^ 2) x‖ := by
  have hα : (0 : ℝ) ≤ 2 * g2 := by positivity
  rcases hg.eq_or_lt with rfl | hg
  · -- without electric energy both sides vanish
    have h2 : graphMul (fluxBasis ℤ E) (electricEnergy 0) (fun _ ↦ (0 : ℝ)) x = 0 := by
      ext k
      rw [graphMul_apply le_rfl le_rfl (by simp)]
      simp
    simp [ChargeSteps.moment, ChargeSteps.moment₂, centralDiff, h2]
  · have h1 : ∀ l : E → ℤ, |(l e : ℝ) ^ 2| ≤ 2 / g2 * |electricEnergy g2 l| + 0 := fun l ↦ by
      have h2 := centralDiff_sq_le hg.le e l
      rw [centralDiff_mul_sq] at h2
      rw [abs_of_nonneg (sq_nonneg _), add_zero, div_mul_eq_mul_div, le_div_iff₀ hg]
      nlinarith
    have h3 : ∀ l : E → ℤ, |(l e : ℝ)| ≤ 2 / g2 * |electricEnergy g2 l| + 1 := fun l ↦ by
      have h2 := h1 l
      rw [abs_pow, add_zero] at h2
      nlinarith [sq_nonneg (|(l e : ℝ)| - 1), abs_nonneg (l e : ℝ)]
    have h4 := graphMul_const_mul (b := fluxBasis ℤ E) (by positivity) zero_le_one h3 g2 x
    have h5 := graphMul_const_mul (b := fluxBasis ℤ E) (by positivity) le_rfl h1 (g2 ^ 2) x
    constructor
    · rw [ChargeSteps.moment]
      simp only [centralDiff_mul_sq, mul_div_cancel₀ g2 (two_ne_zero' ℝ)]
      rw [h4, norm_smul, Complex.norm_real, Real.norm_of_nonneg hg.le]
    · rw [ChargeSteps.moment₂]
      simp only [centralDiff_mul_sq, mul_div_cancel₀ g2 (two_ne_zero' ℝ), mul_pow]
      rw [h5, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg g2)]

variable (Λ plaq β g2) in
private theorem isDiagonalAddTerms_electric {G : Type*} [Group G] (χ : Multiplicative ℤ →* G →* ℂˣ)
    {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd 1) = c) :
    IsDiagonalAddTerms (fluxBasis ℤ E)
      (hermitianHamiltonian χ 1 hc Λ plaq β fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) (electricEnergy g2)
      (loopTerm 1 Λ plaq β) fun p ↦ 2 * ‖β p‖ :=
  isDiagonalAddTerms χ 1 hc Λ plaq β _

variable {G : Type*} [Group G] (χ : Multiplicative ℤ →* G →* ℂˣ) {c : G →* ℂˣ}
  (hc : χ (Multiplicative.ofAdd 1) = c) {U : UnitaryFlow ℓ²(E → ℤ, ℂ)}
  (hU : IsGeneratedBy (fluxBasis ℤ E) U
    (hermitianHamiltonian χ 1 hc Λ plaq β fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2)) (hg : 0 ≤ g2)
  (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)

include hU hg hflow

/-- **The first-order Trotter error of the untruncated `U(1)` theory.** Let
`H = (g²/2) ∑_e l_e² + ∑_p (β_p W_p + h.c.)` on integer fluxes, let
`χ_e = 2 ∑_{p ∋ e} |β_p|`, and let `x` be in the domain of the electric energy. The error of `N`
steps `e^{-itH_E/N} e^{-itH_B/N}` is at most
`g² ∑_e χ_e (‖l_e x‖ + (1/2 + χ_e |t|) ‖x‖) t² / (2 N)`. No cutoff of the fluxes appears, and the
constant is a sum over the links. -/
theorem norm_lieStep_iterate_sub_le
    (x : (diagonalFlow (electricEnergy (E := E) g2)).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (electricEnergy g2) (t / N)
        (magneticFlow Λ plaq β (t / N) y))^[N] x.val.1 - U t x.val.1‖ ≤
      g2 * (∑ e, (2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) *
        (‖graphMul (fluxBasis ℤ E) (electricEnergy g2) (fun l ↦ (l e : ℝ)) x‖ +
          (1 / 2 + (2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) * |t|) * ‖x.val.1‖)) / 2 *
        (|t| ^ 2 / N) := by
  refine ((chargeSteps hflow).norm_lieStep_iterate_sub_le
    (isDiagonalAddTerms_electric Λ plaq β g2 χ hc) (F := fun _ n ↦ g2 / 2 * (n : ℝ) ^ 2)
    (fun _ ↦ rfl)
    (σ := fun _ ↦ g2 / 2)
    (fun _ n ↦ by rw [halfSecondDiff_mul_sq, abs_of_nonneg (by positivity)])
    (α := 2 * g2) (A := 0) (by positivity) le_rfl (centralDiff_sq_le hg) hU x t hN).trans_eq ?_
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 := (moment_eq hg e x).1
  rw [← Finset.mul_sum]
  refine (congrArg (fun a ↦ _ * (a + _)) h1).trans ?_
  ring

/-- **The second-order Trotter error of the untruncated `U(1)` theory.** In the notation of
`LGT.PureFlux.norm_lieStep_iterate_sub_le`, let the loops pass through at most `L` links, and let
the loops with a link in common with a given one have total norm `∑ 2 |β_p|` at most `γ`. The error
of `N` steps `e^{-itH_E/2N} e^{-itH_B/N} e^{-itH_E/2N}` is at most

`(γ g² / 6 ∑_e χ_e (‖l_e x‖ + (1 + 2 χ_e |t|) ‖x‖) +
  L g⁴ / 24 ∑_e χ_e (‖l_e² x‖ + (1 + 2 χ_e |t|) ‖l_e x‖ +
    (1/4 + 2 χ_e |t| + (χ_e t)²) ‖x‖)) |t|³ / N²`. -/
theorem norm_strangStep_iterate_sub_le {L : ℕ}
    (hL : ∀ p, (Finset.univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ p, ∑ p' with ∃ e, (plaq p).2.flow e ≠ 0 ∧ (plaq p').2.flow e ≠ 0, 2 * ‖β p'‖ ≤ γ)
    (x : (diagonalFlow (electricEnergy (E := E) g2)).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (electricEnergy g2) (t / N / 2) (magneticFlow Λ plaq β (t / N)
          (diagonalFlow (electricEnergy g2) (t / N / 2) y)))^[N] x.val.1 - U t x.val.1‖ ≤
      (γ * g2 / 6 * (∑ e, (2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) *
          (‖graphMul (fluxBasis ℤ E) (electricEnergy g2) (fun l ↦ (l e : ℝ)) x‖ +
            (1 + 2 * (2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) * |t|) * ‖x.val.1‖)) +
        L * g2 ^ 2 / 24 * ∑ e, (2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) *
          (‖graphMul (fluxBasis ℤ E) (electricEnergy g2) (fun l ↦ (l e : ℝ) ^ 2) x‖ +
            (1 + 2 * (2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) * |t|) *
              ‖graphMul (fluxBasis ℤ E) (electricEnergy g2) (fun l ↦ (l e : ℝ)) x‖ +
            (1 / 4 + 2 * (2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) * |t| +
              ((2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) * |t|) ^ 2) * ‖x.val.1‖)) *
        (|t| ^ 3 / N ^ 2) := by
  classical
  refine ((chargeSteps hflow).norm_strangStep_iterate_sub_le
    (isDiagonalAddTerms_electric Λ plaq β g2 χ hc) (F := fun _ n ↦ g2 / 2 * (n : ℝ) ^ 2)
    (fun _ ↦ rfl)
    (σ := fun _ ↦ g2 / 2)
    (fun _ n ↦ by rw [halfSecondDiff_mul_sq, abs_of_nonneg (by positivity)])
    (α := 2 * g2) (A := 0) (by positivity) le_rfl (centralDiff_sq_le hg) hU (L := L)
    (s := L * (g2 / 2)) (fun p ↦ by simpa using hL p) (fun p ↦ ?_) (by positivity)
    (rel := fun p ↦ Finset.univ.filter fun p' ↦
      ∃ e, (plaq p).2.flow e ≠ 0 ∧ (plaq p').2.flow e ≠ 0) (fun p p' h ↦
      ⟨commute_loopTerm p' p, fun e he he' ↦ h ?_⟩) hγ hγ0 x t hN).trans_eq ?_
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by simpa using hL p : (Finset.univ.filter fun e ↦ p ∈
      Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ L)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he' ⊢
    exact ⟨e, he, he'⟩
  · congr 1
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [← Finset.mul_sum]
    obtain ⟨h1, h2⟩ := moment_eq hg e x
    rw [h1, h2]
    ring

end PureFlux

end LGT

end
