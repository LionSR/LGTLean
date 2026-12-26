/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNetPropagation
import LGTLean.Net.LocalProductFormula
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The average over the evolution of a term with integer spectrum

Let `N` be a self-adjoint element of a C*-algebra with integer spectrum, `e^{2 π i N} = 1`, and let
`h` be an element. With `h(θ) = e^{iθN} h e^{-iθN}` the average and the potential

`h̄ = (1/2π) ∫_0^{2π} h(θ) dθ`,  `A = (1/2π) ∫_0^{2π} i (θ - π) h(θ) dθ` (up to the sign)

satisfy `[N, h̄] = 0` and `[N, A] = h - h̄` (`ManyBody.lie_orbitPotential`), with `‖h̄‖ ≤ ‖h‖` and
`‖A‖ ≤ π ‖h‖`. In a Hamiltonian that contains `Γ N` with a large `Γ` the part `h - h̄` is then the
commutator of `A` with the Hamiltonian, up to terms without the factor `Γ`, and by an integration by
parts it changes the evolution of an observable only by `O(1/Γ)`
(`ManyBody.norm_conjEvolution_add_sub_le_of_lie`).

For a sum `N = Σ_x M_x` of commuting local terms the average and the potential of a local term are
local, whatever the number of the terms `M_x`: only those that meet the region of `h` contribute to
`h(θ)` (`ManyBody.LocalNet.conjEvolution_sum_mem`).

This is the first step of the renormalization in the theory of prethermalization, D. Abanin,
W. De Roeck, W. W. Ho and F. Huveneers, arXiv:1509.05386, for a part of the Hamiltonian with integer
spectrum. Only this step is carried out here.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main definitions

* `ManyBody.orbitAverage`, `ManyBody.orbitPotential` — `h̄` and `A`.

## Main results

* `ManyBody.lie_orbitPotential` — `[N, A] = h - h̄`.
* `ManyBody.norm_conjEvolution_add_sub_le_of_lie` — **the change of an evolution by a term that is a
  commutator with the Hamiltonian**.
* `ManyBody.LocalNet.conjEvolution_sum_mem` — the locality.
-/

open MeasureTheory Set
open scoped Real Interval

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

theorem continuous_conjEvolution (H A : 𝒜) : Continuous fun s ↦ conjEvolution H s A :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_conjEvolution_const H A s).continuousAt

theorem conjEvolution_add (H : 𝒜) (t : ℝ) (A B : 𝒜) :
    conjEvolution H t (A + B) = conjEvolution H t A + conjEvolution H t B := by
  simp only [conjEvolution, mul_add, add_mul]

theorem conjEvolution_smul (H : 𝒜) (t : ℝ) (z : ℂ) (A : 𝒜) :
    conjEvolution H t (z • A) = z • conjEvolution H t A := by
  simp only [conjEvolution, mul_smul_comm, smul_mul_assoc]

/-! ### A large term in the Hamiltonian -/

/-- **The dynamics with a large term.** Let `W` be a perturbation of `H₀` with
`[H₀, A] = Γ W + R`, `Γ > 0`. If `‖[R, B_u]‖ + ‖[W, [A, B_u]]‖ ≤ C` for
`B_u = e^{iuH₀} B e^{-iuH₀}`,
`0 ≤ u ≤ t`, then the evolutions of `B` under `H₀ + W` and under `H₀` differ after the time `t` by
at most `(‖[A, B]‖ + ‖[A, B_t]‖ + C t)/Γ`. -/
theorem norm_conjEvolution_add_sub_le_of_lie {H₀ W A R B : 𝒜} {Γ t C : ℝ} (hΓ : 0 < Γ)
    (hH : IsSelfAdjoint (H₀ + W)) (hA : ⁅H₀, A⁆ = (Γ : ℂ) • W + R) (ht : 0 ≤ t)
    (hC : ∀ u ∈ Icc 0 t, ‖⁅R, conjEvolution H₀ u B⁆‖ + ‖⁅W, ⁅A, conjEvolution H₀ u B⁆⁆‖ ≤ C) :
    ‖conjEvolution (H₀ + W) t B - conjEvolution H₀ t B‖ ≤
      (‖⁅A, B⁆‖ + ‖⁅A, conjEvolution H₀ t B⁆‖ + C * t) / Γ := by
  -- `X u = Γ B_u - [A, B_u]`
  set X : ℝ → 𝒜 := fun u ↦ (Γ : ℂ) • conjEvolution H₀ u B - ⁅A, conjEvolution H₀ u B⁆ with hX
  have hX' : ∀ u, HasDerivAt X ((Γ : ℂ) • (Complex.I • ⁅H₀, conjEvolution H₀ u B⁆) -
      ⁅A, Complex.I • ⁅H₀, conjEvolution H₀ u B⁆⁆) u := fun u ↦ by
    have h1 := hasDerivAt_conjEvolution_const H₀ B u
    refine (h1.const_smul (Γ : ℂ)).sub ?_
    simp only [Ring.lie_def] at h1 ⊢
    exact (h1.const_mul A).sub (h1.mul_const A)
  have hF : ∀ s, HasDerivAt (fun s ↦ conjEvolution (H₀ + W) s (X (t - s)))
      (conjEvolution (H₀ + W) s (-Complex.I • (⁅R, conjEvolution H₀ (t - s) B⁆ +
        ⁅W, ⁅A, conjEvolution H₀ (t - s) B⁆⁆))) s := fun s ↦ by
    have h1 := (hX' (t - s)).scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    refine (hasDerivAt_conjEvolution (H₀ + W) h1).congr_deriv ?_
    congr 1
    have hR : R = ⁅H₀, A⁆ - (Γ : ℂ) • W := by rw [hA, add_sub_cancel_left]
    simp only [hX, hR, Ring.lie_def, zero_sub, neg_smul, one_smul, Function.comp_apply]
    simp only [mul_sub, sub_mul, mul_add, add_mul, smul_sub, smul_add, mul_smul_comm,
      smul_mul_assoc, ← mul_assoc]
    simp only [smul_comm (Γ : ℂ) Complex.I]
    abel
  have h1 : ‖conjEvolution (H₀ + W) t (X (t - t)) - conjEvolution (H₀ + W) 0 (X (t - 0))‖ ≤
      C * (t - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
      (f := fun s ↦ conjEvolution (H₀ + W) s (X (t - s))) (fun s _ ↦ (hF s).hasDerivWithinAt)
      (fun s hs ↦ ?_) t ⟨ht, le_rfl⟩
    rw [norm_conjEvolution hH, neg_smul, norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact (norm_add_le _ _).trans (hC _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  rw [sub_self, sub_zero, conjEvolution_zero] at h1
  have h2 : (Γ : ℂ) • (conjEvolution (H₀ + W) t B - conjEvolution H₀ t B) =
      (conjEvolution (H₀ + W) t (X 0) - X t) +
        (conjEvolution (H₀ + W) t ⁅A, B⁆ - ⁅A, conjEvolution H₀ t B⁆) := by
    simp only [hX, conjEvolution_zero, conjEvolution_sub, conjEvolution_smul, smul_sub]
    abel
  rw [le_div_iff₀ hΓ, mul_comm, ← Real.norm_of_nonneg hΓ.le, ← Complex.norm_real, ← norm_smul, h2]
  refine (norm_add_le _ _).trans ?_
  have h3 := norm_sub_le (conjEvolution (H₀ + W) t ⁅A, B⁆) ⁅A, conjEvolution H₀ t B⁆
  rw [norm_conjEvolution hH] at h3
  linarith

/-! ### The average -/

variable {N : 𝒜}

/-- **The average** `(1/2π) ∫₀^{2π} e^{iθN} h e^{-iθN} dθ` of `h` over the evolution of `N`. -/
def orbitAverage (N h : 𝒜) : 𝒜 := ((2 * π : ℝ)⁻¹ : ℂ) • ∫ θ in (0 : ℝ)..2 * π, conjEvolution N θ h

/-- The operator `(i/2π) ∫₀^{2π} (θ - π) e^{iθN} h e^{-iθN} dθ`, whose commutator with `N` is `h`
minus its average. -/
def orbitPotential (N h : 𝒜) : 𝒜 :=
  (((2 * π : ℝ)⁻¹ : ℂ) * Complex.I) • ∫ θ in (0 : ℝ)..2 * π, ((θ - π : ℝ) : ℂ) • conjEvolution N θ h

theorem conjEvolution_two_pi (hN : NormedSpace.exp (((2 * π : ℝ) : ℂ) • (Complex.I • N)) = 1)
    (h : 𝒜) : conjEvolution N (2 * π) h = h := by
  have h1 := exp_mul_exp_neg N (2 * π)
  rw [hN, one_mul] at h1
  rw [conjEvolution, hN, h1, one_mul, mul_one]

private theorem integral_lie (N : 𝒜) {f : ℝ → 𝒜} (hf : Continuous f) :
    ⁅N, ∫ θ in (0 : ℝ)..2 * π, f θ⁆ = ∫ θ in (0 : ℝ)..2 * π, ⁅N, f θ⁆ := by
  simp only [Ring.lie_def]
  have h1 : Continuous fun θ ↦ N * f θ := continuous_const.mul hf
  have h2 : Continuous fun θ ↦ f θ * N := hf.mul continuous_const
  have h3 := (ContinuousLinearMap.mul ℝ 𝒜 N).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 (2 * π))
  have h4 := ((ContinuousLinearMap.mul ℝ 𝒜).flip N).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 (2 * π))
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h3 h4
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    h3, h4]

/-- **The average commutes with `N`.** -/
theorem commute_orbitAverage (hN : NormedSpace.exp (((2 * π : ℝ) : ℂ) • (Complex.I • N)) = 1)
    (h : 𝒜) : Commute N (orbitAverage N h) := by
  have hc := continuous_conjEvolution N h
  have hc' : Continuous fun θ ↦ Complex.I • ⁅N, conjEvolution N θ h⁆ := by
    simp only [Ring.lie_def]
    fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_conjEvolution_const N h θ) (hc'.intervalIntegrable 0 (2 * π))
  rw [conjEvolution_two_pi hN, conjEvolution_zero, sub_self, intervalIntegral.integral_smul,
    ← integral_lie N hc, smul_eq_zero_iff_right Complex.I_ne_zero, Ring.lie_def, sub_eq_zero] at h1
  exact Commute.smul_right h1 _

/-- **An operator is its average plus a commutator with `N`.** -/
theorem lie_orbitPotential (hN : NormedSpace.exp (((2 * π : ℝ) : ℂ) • (Complex.I • N)) = 1)
    (h : 𝒜) : ⁅N, orbitPotential N h⁆ = h - orbitAverage N h := by
  have hc := continuous_conjEvolution N h
  have hs : Continuous fun θ : ℝ ↦ ((θ - π : ℝ) : ℂ) := by fun_prop
  have hc' : Continuous fun θ : ℝ ↦ ((θ - π : ℝ) : ℂ) • (Complex.I • ⁅N, conjEvolution N θ h⁆) := by
    simp only [Ring.lie_def]
    fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (f := fun θ : ℝ ↦ ((θ - π : ℝ) : ℂ) • conjEvolution N θ h)
    (f' := fun θ : ℝ ↦ ((θ - π : ℝ) : ℂ) • (Complex.I • ⁅N, conjEvolution N θ h⁆) +
      (1 : ℂ) • conjEvolution N θ h)
    (fun θ _ ↦ (HasDerivAt.ofReal_comp ((hasDerivAt_id θ).sub_const π)).smul
      (hasDerivAt_conjEvolution_const N h θ))
    ((hc'.add (by simpa using hc)).intervalIntegrable 0 (2 * π))
  rw [intervalIntegral.integral_add (hc'.intervalIntegrable _ _)
    ((by simpa using hc : Continuous fun θ ↦ (1 : ℂ) • conjEvolution N θ h).intervalIntegrable _ _),
    conjEvolution_two_pi hN, conjEvolution_zero] at h1
  have h2 : ⁅N, ∫ θ in (0 : ℝ)..2 * π, ((θ - π : ℝ) : ℂ) • conjEvolution N θ h⁆ =
      ∫ θ in (0 : ℝ)..2 * π, ((θ - π : ℝ) : ℂ) • ⁅N, conjEvolution N θ h⁆ := by
    have h3 : Continuous fun θ : ℝ ↦ ((θ - π : ℝ) : ℂ) • conjEvolution N θ h := hs.smul hc
    rw [integral_lie N h3]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  have h3 : ∫ θ in (0 : ℝ)..2 * π, ((θ - π : ℝ) : ℂ) • (Complex.I • ⁅N, conjEvolution N θ h⁆) =
      Complex.I • ⁅N, ∫ θ in (0 : ℝ)..2 * π, ((θ - π : ℝ) : ℂ) • conjEvolution N θ h⁆ := by
    rw [h2, ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun θ _ ↦ smul_comm _ _ _
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h4 : ⁅N, orbitPotential N h⁆ = ((2 * π : ℝ)⁻¹ : ℂ) •
      (Complex.I • ⁅N, ∫ θ in (0 : ℝ)..2 * π, ((θ - π : ℝ) : ℂ) • conjEvolution N θ h⁆) := by
    rw [orbitPotential, smul_smul]
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [h4, ← h3, eq_sub_of_add_eq h1, orbitAverage, smul_sub]
  congr 1
  · rw [← sub_smul, smul_smul, inv_mul_eq_one₀ hπ |>.2, one_smul]
    push_cast
    ring
  · simp

theorem norm_orbitAverage_le (hN : IsSelfAdjoint N) (h : 𝒜) : ‖orbitAverage N h‖ ≤ ‖h‖ := by
  have h1 : ‖∫ θ in (0 : ℝ)..2 * π, conjEvolution N θ h‖ ≤ ‖h‖ * |2 * π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ (norm_conjEvolution hN θ h).le
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
  rw [orbitAverage, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le,
    inv_mul_le_iff₀ Real.two_pi_pos]
  linarith

theorem norm_orbitPotential_le (hN : IsSelfAdjoint N) (h : 𝒜) :
    ‖orbitPotential N h‖ ≤ π * ‖h‖ := by
  have h1 : ‖∫ θ in (0 : ℝ)..2 * π, ((θ - π : ℝ) : ℂ) • conjEvolution N θ h‖ ≤
      π * ‖h‖ * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
    rw [uIoc_of_le Real.two_pi_pos.le] at hθ
    rw [norm_smul, Complex.norm_real, norm_conjEvolution hN, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      (norm_nonneg h)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
  rw [orbitPotential, norm_smul, norm_mul, norm_inv, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg Real.two_pi_pos.le, inv_mul_le_iff₀ Real.two_pi_pos]
  linarith

theorem star_conjEvolution (hN : IsSelfAdjoint N) (θ : ℝ) (h : 𝒜) :
    star (conjEvolution N θ h) = conjEvolution N θ (star h) := by
  have h1 := star_exp_neg hN θ
  have h2 := star_exp_neg hN (-θ)
  rw [Complex.ofReal_neg, neg_neg] at h2
  rw [conjEvolution, conjEvolution, star_mul, star_mul, h1, h2, mul_assoc]

theorem isSelfAdjoint_orbitAverage (hN : IsSelfAdjoint N) {h : 𝒜} (hh : IsSelfAdjoint h) :
    IsSelfAdjoint (orbitAverage N h) := by
  have h1 : star (∫ θ in (0 : ℝ)..2 * π, conjEvolution N θ h) =
      ∫ θ in (0 : ℝ)..2 * π, conjEvolution N θ h := by
    have h2 := (starL' ℝ (A := 𝒜) : 𝒜 →L[ℝ] 𝒜).intervalIntegral_comp_comm
      ((continuous_conjEvolution N h).intervalIntegrable (μ := volume) 0 (2 * π))
    refine h2.symm.trans (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    exact (star_conjEvolution hN θ h).trans (by rw [hh.star_eq])
  rw [IsSelfAdjoint, orbitAverage, star_smul, h1]
  congr 1
  rw [← Complex.ofReal_inv]
  exact Complex.conj_ofReal _

/-- An element that commutes with `N` is its own average. -/
theorem orbitAverage_of_commute {h : 𝒜} (hc : Commute N h) : orbitAverage N h = h := by
  have h1 : ∀ θ : ℝ, conjEvolution N θ h = h := fun θ ↦ by
    have h2 : Commute (NormedSpace.exp ((θ : ℂ) • (Complex.I • N))) h :=
      ((hc.smul_left Complex.I).smul_left (θ : ℂ)).exp_left
    rw [conjEvolution, h2.eq, mul_assoc, exp_mul_exp_neg, mul_one]
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  simp only [orbitAverage, h1, intervalIntegral.integral_const, sub_zero]
  rw [← Complex.coe_smul, smul_smul, inv_mul_cancel₀ hπ, one_smul]

/-- An element that commutes with `N` does not see the evolution in a commutator. -/
theorem lie_orbitPotential_of_commute {D : 𝒜} (hD : Commute N D) (h : 𝒜) :
    ⁅D, orbitPotential N h⁆ = orbitPotential N ⁅D, h⁆ := by
  have hc : Continuous fun θ : ℝ ↦ ((θ - π : ℝ) : ℂ) • conjEvolution N θ h :=
    (by fun_prop : Continuous fun θ : ℝ ↦ ((θ - π : ℝ) : ℂ)).smul (continuous_conjEvolution N h)
  have h1 : ∀ θ : ℝ, conjEvolution N θ D = D := fun θ ↦ by
    have h2 : Commute (NormedSpace.exp ((θ : ℂ) • (Complex.I • N))) D :=
      ((hD.smul_left Complex.I).smul_left (θ : ℂ)).exp_left
    rw [conjEvolution, h2.eq, mul_assoc, exp_mul_exp_neg, mul_one]
  have h3 : ⁅D, orbitPotential N h⁆ = (((2 * π : ℝ)⁻¹ : ℂ) * Complex.I) •
      ⁅D, ∫ θ in (0 : ℝ)..2 * π, ((θ - π : ℝ) : ℂ) • conjEvolution N θ h⁆ := by
    rw [orbitPotential]
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [h3, integral_lie D hc, orbitPotential]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [conjEvolution_lie, h1]
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-! ### Locality -/

/-- The integral of a continuous function with values in a closed subspace. -/
theorem integral_mem_of_isClosed {S : Subalgebra ℂ 𝒜} (hS : IsClosed (S : Set 𝒜)) {f : ℝ → 𝒜}
    (hf : Continuous f) (h : ∀ θ, f θ ∈ S) : ∫ θ in (0 : ℝ)..2 * π, f θ ∈ S := by
  have h1 : (⨍ θ in Ioc 0 (2 * π), f θ) ∈ (S : Set 𝒜) := by
    refine Convex.set_average_mem ?_ hS (by simp [Real.pi_pos]) measure_Ioc_lt_top.ne
      (Filter.Eventually.of_forall h) (hf.integrableOn_Ioc)
    exact (S.toSubmodule.restrictScalars ℝ).convex
  rw [setAverage_eq] at h1
  have h2 : ∫ θ in (0 : ℝ)..2 * π, f θ =
      ((2 * π : ℝ) : ℂ) • ((volume.real (Ioc 0 (2 * π)))⁻¹ • ∫ θ in Ioc 0 (2 * π), f θ) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, Real.volume_real_Ioc_of_le
      Real.two_pi_pos.le, sub_zero, Complex.coe_smul, smul_smul,
      mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [h2]
  exact S.smul_mem h1 _

theorem orbitAverage_mem {S : Subalgebra ℂ 𝒜} (hS : IsClosed (S : Set 𝒜)) {h : 𝒜}
    (hh : ∀ θ, conjEvolution N θ h ∈ S) : orbitAverage N h ∈ S :=
  S.smul_mem (integral_mem_of_isClosed hS (continuous_conjEvolution N h) hh) _

theorem orbitPotential_mem {S : Subalgebra ℂ 𝒜} (hS : IsClosed (S : Set 𝒜)) {h : 𝒜}
    (hh : ∀ θ, conjEvolution N θ h ∈ S) : orbitPotential N h ∈ S :=
  S.smul_mem (integral_mem_of_isClosed hS
    ((by fun_prop : Continuous fun θ : ℝ ↦ ((θ - π : ℝ) : ℂ)).smul (continuous_conjEvolution N h))
    fun θ ↦ S.smul_mem (hh θ) _) _

theorem conjEvolution_mem {S : Subalgebra ℂ 𝒜} (hS : IsClosed (S : Set 𝒜)) {H A : 𝒜}
    (hH : H ∈ S) (hA : A ∈ S) (t : ℝ) : conjEvolution H t A ∈ S := by
  let : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℂ _
  have h : ∀ z : ℂ, NormedSpace.exp (z • (Complex.I • H)) ∈ S := fun z ↦
    NormedSpace.exp_mem hS (S.smul_mem (S.smul_mem hH _) _)
  exact mul_mem (mul_mem (h _) hA) (h _)

/-- **A sum of commuting local terms spreads an operator to the terms that meet its region only.**
Let the `N_x ∈ 𝔄.region (T x)` commute with one another and let `A ∈ 𝔄.region Y`. If the region `Z`
contains `Y` and all `T x` that meet `Y`, then `e^{iθN} A e^{-iθN}` is localized in `Z`,
`N = Γ Σ_x N_x`. -/
theorem LocalNet.conjEvolution_sum_mem {V I : Type*} [Fintype I] {𝔄 : LocalNet ℂ V 𝒜}
    {M : I → 𝒜} {T : I → Finset V} (hM : ∀ x, M x ∈ 𝔄.region (T x))
    (hc : ∀ x y, Commute (M x) (M y)) {Y Z : Finset V} (hZ : IsClosed (𝔄.region Z : Set 𝒜))
    (hYZ : Y ⊆ Z) (hT : ∀ x, ¬Disjoint (T x) Y → T x ⊆ Z) {A : 𝒜} (hA : A ∈ 𝔄.region Y) (z : ℂ)
    (θ : ℝ) : conjEvolution (z • ∑ x, M x) θ A ∈ 𝔄.region Z := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ ¬Disjoint (T x) Y) M, smul_add,
    conjEvolution_add_eq fun s ↦ commute_conjEvolution_of_commute ?_ ?_ s]
  · refine conjEvolution_mem hZ ((𝔄.region Z).smul_mem (sum_mem fun x hx ↦ ?_) z)
      (𝔄.mem_region_of_subset hYZ hA) θ
    exact 𝔄.mem_region_of_subset (hT x (Finset.mem_filter.1 hx).2) (hM x)
  · exact ((Commute.sum_right _ _ _ fun x _ ↦ Commute.sum_left _ _ _ fun y _ ↦ hc y x).smul_right
      z).smul_left z
  · refine (Commute.sum_left _ _ _ fun x hx ↦ ?_).smul_left z
    exact 𝔄.commute_of_disjoint (not_not.1 (Finset.mem_filter.1 hx).2) (hM x) hA

end ManyBody
