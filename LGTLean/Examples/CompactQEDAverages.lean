/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDGram
import LGTLean.Examples.CompactQEDMagnetic
import LGTLean.Net.ExponentialFamily

/-!
# The derivatives of the averages of the periodic Gaussian states

The averages `⟨f⟩` over the integer vectors `N` of sum zero with the weight
`e^{2πiΣ_p ε_p N_p} e^{-πΣ_k |N_k|² γ_k}` (`LGT.CompactQED.electricMean`) and the dual averages
`⟨f⟩'` over the integer vectors modulo the constant ones with the weight
`e^{-πΣ_k |M_k - ε_k|² / γ_k}` (`LGT.CompactQED.dualMean`) are differentiated in the parameters.
Along every differentiable curve of positive parameters, with the derivative `γ'`:

* `d⟨f⟩ = -π Σ_k γ'_k (⟨f |N_k|²⟩ - ⟨f⟩ ⟨|N_k|²⟩)` for every `f` with polynomial growth
  (`LGT.CompactQED.hasDerivAt_electricMean`);
* for the magnetic average `⟨Π_{p ∈ C} (-1)^{N_p} cosh(π Σ_k r_k Re(N_k β_k))⟩` of a set `C` of
  plaquettes, `β_k = L⁻¹ Σ_{p ∈ C} e^{-ik·p}`, the same term and in addition
  `π Σ_k r'_k ⟨Π (-1)^{N_p} Re(N_k β_k) sinh(…)⟩`
  (`LGT.CompactQED.hasDerivAt_electricMean_signCosh`);
* `d⟨f⟩' = π Σ_k (γ'_k / γ_k²) (⟨f |M_k - ε_k|²⟩' - ⟨f⟩' ⟨|M_k - ε_k|²⟩')`
  (`LGT.CompactQED.hasDerivAt_dualMean`).

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 848–898, where the derivatives
are used without a statement of their own.
-/

open Finset Complex LGT.SquareTorus LGT.ConstrainedTheta ManyBody ManyBody.ExpFamily
open scoped Real ComplexConjugate Topology

noncomputable section

open ManyBody.GaussianSum (ZeroSum)

namespace LGT

namespace CompactQED

variable {L : ℕ} [NeZero L]

/-! ### The weights as an exponential family -/

/-- The squared modes of an integer vector, for the momenta other than zero. -/
def modeWeight (k : Momentum L) (N : ZeroSum (ZMod L × ZMod L)) : ℝ :=
  ‖SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k‖ ^ 2

/-- The linear forms `Re(N_k β_k)`, `β_k = L⁻¹ Σ_{p ∈ C} e^{-ik·p}`. Source: arXiv:2006.10038v2,
line 878, for one plaquette. -/
def loopForm (C : Finset (ZMod L × ZMod L)) (k : ZMod L × ZMod L) (N : ZMod L × ZMod L → ℤ) : ℝ :=
  (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * loopCoeff 1 C k).re

theorem modeWeight_nonneg (k : Momentum L) (N : ZeroSum (ZMod L × ZMod L)) : 0 ≤ modeWeight k N :=
  sq_nonneg _

theorem sum_modeWeight (γ : ZMod L × ZMod L → ℝ) (N : ZeroSum (ZMod L × ZMod L)) :
    ∑ k : Momentum L, γ k * modeWeight k N = ∑ k ∈ univ.erase 0,
      ‖SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k‖ ^ 2 * γ k := by
  rw [← sum_modes]
  exact sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The sums over the integer vectors converge. -/
theorem summable_exp_modeWeight {r : ℝ} (hr : 0 < r) :
    Summable fun N : ZeroSum (ZMod L × ZMod L) ↦
      Real.exp (-(r * ∑ k : Momentum L, modeWeight k N)) := by
  have h := summable_high (isFrame_hartley (L := L)) (γ := coeff fun _ ↦ r / π)
    (fun _ ↦ div_pos hr Real.pi_pos) fun p ↦ (((0 : ZMod L × ZMod L → ℝ) p : ℝ) : ℂ)
  refine h.norm.congr fun N ↦ ?_
  rw [high_ofReal fun _ ↦ rfl, weight, norm_mul]
  have h1 := sum_modeWeight (fun _ ↦ r / π) N
  rw [← h1, ← mul_sum]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, ofReal_zero, mul_zero, Complex.exp_zero,
    norm_one, one_mul, norm_real, Real.norm_eq_abs, Real.abs_exp]
  congr 1
  field_simp

theorem weight_eq_amp (γ ε : ZMod L × ZMod L → ℝ) (N : ZeroSum (ZMod L × ZMod L)) :
    weight γ ε N = cexp (2 * π * I * ∑ p, ε p * (N : ZMod L × ZMod L → ℤ) p) *
      amp modeWeight (fun k : Momentum L ↦ ((π * γ k : ℝ) : ℂ)) N := by
  rw [weight, ofReal_exp, ← sum_modeWeight, amp]
  congr 2
  push_cast
  rw [neg_mul, mul_sum]
  simp only [mul_assoc]

theorem modeWeight_isPolyBounded (k : Momentum L) :
    IsPolyBounded (fun N ↦ ∑ k : Momentum L, modeWeight k N) fun N ↦ (modeWeight k N : ℂ) :=
  isPolyBounded_ofReal (C := 1) fun N ↦ by
    have h := single_le_sum (f := fun k : Momentum L ↦ modeWeight k N)
      (fun k _ ↦ modeWeight_nonneg k N) (mem_univ k)
    rw [abs_of_nonneg (modeWeight_nonneg k N)]
    linarith

/-- The functions of polynomial growth on the integer vectors of sum zero. -/
def HasPolyGrowth (f : (ZMod L × ZMod L → ℤ) → ℂ) : Prop :=
  IsPolyBounded (fun N : ZeroSum (ZMod L × ZMod L) ↦ ∑ k : Momentum L, modeWeight k N) fun N ↦ f N

theorem hasPolyGrowth_one : HasPolyGrowth fun _ : ZMod L × ZMod L → ℤ ↦ 1 :=
  isPolyBounded_of_norm_le (C := 1) fun _ ↦ by simp

theorem hasPolyGrowth_norm_mode_sq {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    HasPolyGrowth fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) :=
  modeWeight_isPolyBounded ⟨k, hk⟩

/-- The phase of the static charges. -/
def chargePhase (ε : ZMod L × ZMod L → ℝ) (N : ZeroSum (ZMod L × ZMod L)) : ℂ :=
  cexp (2 * π * I * ∑ p, ε p * (N : ZMod L × ZMod L → ℤ) p)

theorem norm_chargePhase (ε : ZMod L × ZMod L → ℝ) (N : ZeroSum (ZMod L × ZMod L)) :
    ‖chargePhase ε N‖ = 1 := by
  rw [chargePhase, ← norm_exp_ofReal_mul_I (2 * π * ∑ p, ε p * (N : ZMod L × ZMod L → ℤ) p)]
  congr 2
  push_cast
  ring

theorem chargePhase_mul_isPolyBounded (ε : ZMod L × ZMod L → ℝ)
    {f : (ZMod L × ZMod L → ℤ) → ℂ} (hf : HasPolyGrowth f) :
    IsPolyBounded (fun N : ZeroSum (ZMod L × ZMod L) ↦ ∑ k : Momentum L, modeWeight k N)
      fun N ↦ chargePhase ε N * f N :=
  (isPolyBounded_of_norm_le fun N ↦ (norm_chargePhase ε N).le).mul hf

theorem isAdmissible_modeWeight {γ : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < γ k) :
    IsAdmissible (fun N ↦ ∑ k : Momentum L, modeWeight k N) modeWeight
      fun k : Momentum L ↦ ((π * γ k : ℝ) : ℂ) :=
  isAdmissible_of_pos modeWeight_nonneg fun k ↦ by
    rw [ofReal_re]
    exact mul_pos Real.pi_pos (h0 k k.property)

/-- The sums in the averages converge. -/
theorem summable_weight_mul {γ : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) {f : (ZMod L × ZMod L → ℤ) → ℂ} (hf : HasPolyGrowth f) :
    Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ weight γ ε N * f N := by
  have h := (summable_norm_coeff (fun N ↦ sum_nonneg fun k _ ↦ modeWeight_nonneg k N)
    (fun _ ↦ summable_exp_modeWeight) (chargePhase_mul_isPolyBounded ε hf)
      (isAdmissible_modeWeight h0)).of_norm
  refine h.congr fun N ↦ ?_
  rw [weight_eq_amp, chargePhase]
  ring

theorem tsum_weight_ne_zero {γ : ZMod L × ZMod L → ℝ} (hγ : ∀ k, γ (-k) = γ k)
    (h0 : ∀ k ≠ 0, 0 < γ k) (ε : ZMod L × ZMod L → ℝ) :
    ∑' N : ZeroSum (ZMod L × ZMod L), weight γ ε N ≠ 0 := by
  obtain ⟨c, hc, h1⟩ := exists_sums hγ h0
  have h2 := (h1 fun p ↦ (ε p : ℂ)).1
  simp only [high_ofReal hγ, low_ofReal hγ, ← ofReal_tsum] at h2
  rw [h2]
  exact mul_ne_zero (ofReal_ne_zero.mpr hc.ne')
    (ofReal_ne_zero.mpr (tsum_dualWeight_pos hγ h0 _).ne')

/-- The derivative of a sum over the integer vectors along a curve of parameters. -/
theorem hasDerivAt_tsum_weight {γ : ℝ → ZMod L × ZMod L → ℝ} {γ' : ZMod L × ZMod L → ℝ} {t : ℝ}
    (h0 : ∀ k ≠ 0, 0 < γ t k) (hd : ∀ k ≠ 0, HasDerivAt (fun s ↦ γ s k) (γ' k) t)
    (ε : ZMod L × ZMod L → ℝ) {f : (ZMod L × ZMod L → ℤ) → ℂ} (hf : HasPolyGrowth f) :
    HasDerivAt (fun s ↦ ∑' N : ZeroSum (ZMod L × ZMod L), weight (γ s) ε N * f N)
      (-π * ∑ k ∈ univ.erase 0, γ' k * ∑' N : ZeroSum (ZMod L × ZMod L), weight (γ t) ε N *
        (f N * ((‖SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)))
            t := by
  have h := hasDerivAt_tsum (fun N ↦ sum_nonneg fun k _ ↦ modeWeight_nonneg k N)
    (fun _ ↦ summable_exp_modeWeight) modeWeight_isPolyBounded (chargePhase_mul_isPolyBounded ε hf)
    (y := fun s (k : Momentum L) ↦ ((π * γ s k : ℝ) : ℂ)) (a := fun k ↦ ((π * γ' k : ℝ) : ℂ))
    (t := t) (isAdmissible_modeWeight h0)
    fun k ↦ ((hd k k.property).const_mul π).ofReal_comp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s ↦ tsum_congr fun N ↦ ?_)
  · rw [← sum_modes, neg_mul, mul_sum]
    refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
    rw [ofReal_mul, mul_assoc]
    refine congrArg _ (congrArg _ (tsum_congr fun N ↦ ?_))
    rw [weight_eq_amp, chargePhase, modeWeight]
    ring
  · rw [weight_eq_amp, chargePhase]
    ring

/-- The quotient rule for averages. -/
theorem _root_.HasDerivAt.average {A B : ℝ → ℂ} {A' B' : ℂ} {t : ℝ} (hA : HasDerivAt A A' t)
    (hB : HasDerivAt B B' t) (h : B t ≠ 0) :
    HasDerivAt (fun s ↦ A s / B s) (A' / B t - A t / B t * (B' / B t)) t :=
  (hA.div hB h).congr_deriv (by field_simp)

/-- **The derivative of an average** along a curve of parameters:
`d⟨f⟩ = -π Σ_k γ'_k (⟨f |N_k|²⟩ - ⟨f⟩ ⟨|N_k|²⟩)`. -/
theorem hasDerivAt_electricMean {γ : ℝ → ZMod L × ZMod L → ℝ} {γ' : ZMod L × ZMod L → ℝ} {t : ℝ}
    (hγ : ∀ k, γ t (-k) = γ t k) (h0 : ∀ k ≠ 0, 0 < γ t k)
    (hd : ∀ k ≠ 0, HasDerivAt (fun s ↦ γ s k) (γ' k) t) (ε : ZMod L × ZMod L → ℝ)
    {f : (ZMod L × ZMod L → ℤ) → ℂ} (hf : HasPolyGrowth f) :
    HasDerivAt (fun s ↦ electricMean (γ s) ε f)
      (-π * ∑ k ∈ univ.erase 0, γ' k *
        (electricMean (γ t) ε (fun N ↦ f N * ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ)
            : ℂ)) -
          electricMean (γ t) ε f *
            electricMean (γ t) ε fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) :
                ℂ))) t := by
  have h1 := hasDerivAt_tsum_weight h0 hd ε hf
  have h2 := hasDerivAt_tsum_weight h0 hd ε hasPolyGrowth_one
  simp only [mul_one, one_mul] at h2
  refine (h1.average h2 (tsum_weight_ne_zero hγ h0 ε)).congr_deriv ?_
  simp only [electricMean]
  rw [mul_div_assoc, mul_div_assoc, sum_div, sum_div, mul_left_comm, ← mul_sub, mul_sum,
    ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  ring

/-! ### The magnetic average -/

/-- The sign and the hyperbolic sine `Π_{p ∈ C} (-1)^{N_p} sinh(π Σ_k Re(N_k b_k))`. Source:
arXiv:2006.10038v2, line 878. -/
def signSinh (C : Finset (ZMod L × ZMod L)) (b : ZMod L × ZMod L → ℂ)
    (N : ZMod L × ZMod L → ℤ) : ℂ :=
  (∏ p ∈ C, (-1 : ℂ) ^ N p) *
    Real.sinh (π * ∑ k ∈ univ.erase 0, (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * b k).re)

theorem loopCoeff_eq (r : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L))
    (k : ZMod L × ZMod L) : loopCoeff r C k = r k * loopCoeff 1 C k := by
  simp only [loopCoeff, Pi.one_apply, ofReal_one]
  ring

theorem re_mode_mul_loopCoeff (r : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L))
    (k : ZMod L × ZMod L) (N : ZMod L × ZMod L → ℤ) :
    (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * loopCoeff r C k).re = r k * loopForm C k N := by
  rw [loopCoeff_eq, mul_left_comm, re_ofReal_mul, loopForm]

/-- The linear forms are bounded by the quadratic form. -/
theorem exists_loopForm_sq_le (C : Finset (ZMod L × ZMod L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : Momentum L) (N : ZeroSum (ZMod L × ZMod L)),
      loopForm C k N ^ 2 ≤ B * ∑ k : Momentum L, modeWeight k N := by
  refine ⟨∑ k : Momentum L, ‖loopCoeff 1 C k‖ ^ 2, sum_nonneg fun _ _ ↦ sq_nonneg _,
    fun k N ↦ ?_⟩
  have h1 : loopForm C k N ^ 2 ≤ modeWeight k N * ‖loopCoeff 1 C k‖ ^ 2 := by
    rw [modeWeight, ← mul_pow, ← norm_mul, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2
  have h2 := single_le_sum (f := fun k : Momentum L ↦ modeWeight k N)
    (fun k _ ↦ modeWeight_nonneg k N) (mem_univ k)
  have h3 := single_le_sum (f := fun k : Momentum L ↦ ‖loopCoeff 1 C k‖ ^ 2)
    (fun k _ ↦ sq_nonneg _) (mem_univ k)
  rw [mul_comm] at h1
  exact h1.trans (mul_le_mul h3 h2 (modeWeight_nonneg k N) (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem hasPolyGrowth_loopForm (C : Finset (ZMod L × ZMod L)) (k : Momentum L) :
    HasPolyGrowth fun N ↦ (loopForm C k N : ℂ) := by
  obtain ⟨B, hB, h⟩ := exists_loopForm_sq_le C
  refine isPolyBounded_ofReal (C := B + 1) fun N ↦ ?_
  have h1 := h k N
  have h2 : 0 ≤ ∑ k : Momentum L, modeWeight k N := sum_nonneg fun k _ ↦ modeWeight_nonneg k N
  nlinarith [abs_nonneg (loopForm C k N), sq_abs (loopForm C k N),
    sq_nonneg (|loopForm C k N| - 1)]

/-- The functions in the exponent: the squared modes and the linear forms. -/
def formWeight (C : Finset (ZMod L × ZMod L)) :
    Momentum L ⊕ Momentum L → ZeroSum (ZMod L × ZMod L) → ℝ :=
  Sum.elim modeWeight fun k N ↦ loopForm C k N

/-- The parameters `(π γ, -π σ r)`. -/
def formParam (γ r : ZMod L × ZMod L → ℝ) (σ : ℝ) : Momentum L ⊕ Momentum L → ℂ :=
  Sum.elim (fun k ↦ ((π * γ k : ℝ) : ℂ)) fun k ↦ ((-(π * σ * r k) : ℝ) : ℂ)

theorem amp_formWeight (C : Finset (ZMod L × ZMod L)) (γ r : ZMod L × ZMod L → ℝ) (σ : ℝ)
    (N : ZeroSum (ZMod L × ZMod L)) : amp (formWeight C) (formParam γ r σ) N =
      amp modeWeight (fun k : Momentum L ↦ ((π * γ k : ℝ) : ℂ)) N *
        Real.exp (σ * (π * ∑ k ∈ univ.erase 0,
          (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k * loopCoeff r C k).re))
              := by
  simp only [re_mode_mul_loopCoeff]
  rw [← sum_modes fun k ↦ r k * loopForm C k N, amp, amp, ofReal_exp, ← Complex.exp_add,
    Fintype.sum_sum_type, neg_add]
  congr 2
  simp only [formParam, formWeight, Sum.elim_inr]
  push_cast
  rw [mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

theorem isAdmissible_formWeight (C : Finset (ZMod L × ZMod L)) {γ : ZMod L × ZMod L → ℝ}
    (h0 : ∀ k ≠ 0, 0 < γ k) (r : ZMod L × ZMod L → ℝ) (σ : ℝ) :
    IsAdmissible (fun N ↦ ∑ k : Momentum L, modeWeight k N) (formWeight C) (formParam γ r σ) := by
  obtain ⟨B, hB, h⟩ := exists_loopForm_sq_le C
  refine isAdmissible_sum modeWeight_nonneg hB h fun k ↦ ?_
  rw [formParam, Sum.elim_inl, ofReal_re]
  exact mul_pos Real.pi_pos (h0 k k.property)

omit [NeZero L] in
/-- The sign of a set of plaquettes. -/
theorem norm_sign (C : Finset (ZMod L × ZMod L)) (N : ZMod L × ZMod L → ℤ) :
    ‖∏ p ∈ C, (-1 : ℂ) ^ N p‖ = 1 := by
  simp [norm_prod]

/-- The functions `f(N) Π_{p ∈ C} (-1)^{N_p}` and the exponential of a linear form are summable
against the weight. -/
theorem summable_weight_mul_exp {γ : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε r : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L)) (σ : ℝ)
    {f : (ZMod L × ZMod L → ℤ) → ℂ} (hf : HasPolyGrowth f) :
    Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ weight γ ε N * (f N *
      Real.exp (σ * (π * ∑ k ∈ univ.erase 0,
        (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k * loopCoeff r C k).re)))
            := by
  have h := (summable_norm_coeff (fun N ↦ sum_nonneg fun k _ ↦ modeWeight_nonneg k N)
    (fun _ ↦ summable_exp_modeWeight) (chargePhase_mul_isPolyBounded ε hf)
      (isAdmissible_formWeight C h0 r σ)).of_norm
  refine h.congr fun N ↦ ?_
  rw [weight_eq_amp, chargePhase, amp_formWeight]
  ring

/-- The derivative of the sums with the exponential of a linear form. -/
theorem hasDerivAt_tsum_weight_exp {γ r : ℝ → ZMod L × ZMod L → ℝ}
    {γ' r' : ZMod L × ZMod L → ℝ} {t : ℝ} (h0 : ∀ k ≠ 0, 0 < γ t k)
    (hd : ∀ k ≠ 0, HasDerivAt (fun s ↦ γ s k) (γ' k) t)
    (hr : ∀ k ≠ 0, HasDerivAt (fun s ↦ r s k) (r' k) t) (ε : ZMod L × ZMod L → ℝ)
    (C : Finset (ZMod L × ZMod L)) (σ : ℝ) {f : (ZMod L × ZMod L → ℤ) → ℂ}
    (hf : HasPolyGrowth f) :
    HasDerivAt (fun s ↦ ∑' N : ZeroSum (ZMod L × ZMod L), weight (γ s) ε N * (f N *
        Real.exp (σ * (π * ∑ k ∈ univ.erase 0,
          (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k * loopCoeff (r s) C
              k).re))))
      (-π * ∑ k ∈ univ.erase 0, γ' k * ∑' N : ZeroSum (ZMod L × ZMod L), weight (γ t) ε N *
          (f N * ((‖SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)
              *
            Real.exp (σ * (π * ∑ k ∈ univ.erase 0,
              (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k * loopCoeff (r t) C
                  k).re))) +
        π * ∑ k ∈ univ.erase 0, r' k * ∑' N : ZeroSum (ZMod L × ZMod L), weight (γ t) ε N *
          (f N * loopForm C k N * (σ * Real.exp (σ * (π * ∑ k ∈ univ.erase 0,
            (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k *
              loopCoeff (r t) C k).re))))) t := by
  have h := hasDerivAt_tsum (fun N ↦ sum_nonneg fun k _ ↦ modeWeight_nonneg k N)
    (fun _ ↦ summable_exp_modeWeight) (w := formWeight C) (by
      rintro (k | k)
      · exact modeWeight_isPolyBounded k
      · exact hasPolyGrowth_loopForm C k)
    (chargePhase_mul_isPolyBounded ε hf)
    (y := fun s ↦ formParam (γ s) (r s) σ) (a := formParam γ' r' σ)
    (t := t) (isAdmissible_formWeight C h0 (r t) σ) (by
      rintro (k | k)
      · exact ((hd k k.property).const_mul π).ofReal_comp
      · exact ((hr k k.property).const_mul (π * σ)).neg.ofReal_comp)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s ↦ tsum_congr fun N ↦ ?_)
  · rw [Fintype.sum_sum_type, neg_add, ← sum_modes, ← sum_modes, neg_mul, mul_sum, mul_sum]
    congr 1
    · refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
      simp only [formParam, Sum.elim_inl]
      rw [ofReal_mul, mul_assoc]
      refine congrArg _ (congrArg _ (tsum_congr fun N ↦ ?_))
      have h1 := amp_formWeight C (γ t) (r t) σ N
      rw [formParam] at h1
      rw [h1, weight_eq_amp, chargePhase, formWeight, Sum.elim_inl, modeWeight]
      ring
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [formParam, Sum.elim_inr]
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun N ↦ ?_
      have h1 := amp_formWeight C (γ t) (r t) σ N
      rw [formParam] at h1
      rw [h1, weight_eq_amp, chargePhase, formWeight, Sum.elim_inr]
      push_cast
      ring
  · rw [weight_eq_amp, chargePhase, amp_formWeight]
    ring

theorem hasPolyGrowth_sign_mul (C : Finset (ZMod L × ZMod L)) {f : (ZMod L × ZMod L → ℤ) → ℂ}
    (hf : HasPolyGrowth f) : HasPolyGrowth fun N ↦ (∏ p ∈ C, (-1 : ℂ) ^ N p) * f N :=
  IsPolyBounded.mul (u := fun N : ZeroSum (ZMod L × ZMod L) ↦
    ∏ p ∈ C, (-1 : ℂ) ^ (N : ZMod L × ZMod L → ℤ) p)
    (isPolyBounded_of_norm_le fun N ↦ (norm_sign C N).le) hf

/-- The averages with the hyperbolic functions, as sums of exponentials. -/
theorem tsum_weight_mul_signCosh {γ : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε r : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L))
    {f : (ZMod L × ZMod L → ℤ) → ℂ} (hf : HasPolyGrowth f) :
    ∑' N : ZeroSum (ZMod L × ZMod L), weight γ ε N * (signCosh C (loopCoeff r C) N * f N) =
      ∑ σ ∈ ({1, -1} : Finset ℝ), 1 / 2 * ∑' N : ZeroSum (ZMod L × ZMod L), weight γ ε N *
        ((∏ p ∈ C, (-1 : ℂ) ^ (N : ZMod L × ZMod L → ℤ) p) * f N *
          Real.exp (σ * (π * ∑ k ∈ univ.erase 0,
            (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k * loopCoeff r C
                k).re))) := by
  have h := fun σ ↦ summable_weight_mul_exp h0 ε r C σ (hasPolyGrowth_sign_mul C hf)
  rw [sum_pair (by norm_num), ← mul_add, ← (h 1).tsum_add (h (-1)), ← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  rw [signCosh, Real.cosh_eq, one_mul, neg_one_mul]
  push_cast
  ring

theorem tsum_weight_mul_signSinh {γ : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε r : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L))
    {f : (ZMod L × ZMod L → ℤ) → ℂ} (hf : HasPolyGrowth f) :
    ∑' N : ZeroSum (ZMod L × ZMod L), weight γ ε N * (signSinh C (loopCoeff r C) N * f N) =
      ∑ σ ∈ ({1, -1} : Finset ℝ), 1 / 2 * ∑' N : ZeroSum (ZMod L × ZMod L), weight γ ε N *
        ((∏ p ∈ C, (-1 : ℂ) ^ (N : ZMod L × ZMod L → ℤ) p) * f N *
          (σ * Real.exp (σ * (π * ∑ k ∈ univ.erase 0,
            (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k * loopCoeff r C
                k).re)))) := by
  have h := fun σ : ℝ ↦ ((summable_weight_mul_exp h0 ε r C σ
    (hasPolyGrowth_sign_mul C hf)).mul_left (σ : ℂ)).congr
      (g := fun N : ZeroSum (ZMod L × ZMod L) ↦ weight γ ε N *
        ((∏ p ∈ C, (-1 : ℂ) ^ (N : ZMod L × ZMod L → ℤ) p) * f N *
          (σ * Real.exp (σ * (π * ∑ k ∈ univ.erase 0,
            (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k *
              loopCoeff r C k).re))))) fun N ↦ by
      ring
  rw [sum_pair (by norm_num), ← mul_add, ← (h 1).tsum_add (h (-1)), ← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  rw [signSinh, Real.sinh_eq, one_mul, neg_one_mul]
  push_cast
  ring

theorem half_sum_exchange {K : Type*} (s : Finset ℝ) (T : Finset K) (a b : K → ℝ)
    (A B : ℝ → K → ℂ) :
    ∑ σ ∈ s, (1 / 2 : ℂ) * (-π * ∑ k ∈ T, a k * A σ k + π * ∑ k ∈ T, b k * B σ k) =
      -π * ∑ k ∈ T, a k * ∑ σ ∈ s, 1 / 2 * A σ k + π * ∑ k ∈ T, b k * ∑ σ ∈ s, 1 / 2 * B σ k := by
  simp only [mul_add, mul_sum, sum_add_distrib]
  congr 1 <;>
  · rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun σ _ ↦ by ring

/-- The derivative of the numerator of the magnetic average. -/
theorem hasDerivAt_tsum_weight_signCosh {γ r : ℝ → ZMod L × ZMod L → ℝ}
    {γ' r' : ZMod L × ZMod L → ℝ} {t : ℝ}
    (h0 : ∀ k ≠ 0, 0 < γ t k) (hd : ∀ k ≠ 0, HasDerivAt (fun s ↦ γ s k) (γ' k) t)
    (hr : ∀ k ≠ 0, HasDerivAt (fun s ↦ r s k) (r' k) t) (ε : ZMod L × ZMod L → ℝ)
    (C : Finset (ZMod L × ZMod L)) :
    HasDerivAt (fun s ↦ ∑' N : ZeroSum (ZMod L × ZMod L),
        weight (γ s) ε N * signCosh C (loopCoeff (r s) C) N)
      (-π * ∑ k ∈ univ.erase 0, γ' k * ∑' N : ZeroSum (ZMod L × ZMod L), weight (γ t) ε N *
          (signCosh C (loopCoeff (r t) C) N *
            ((‖SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)) +
        π * ∑ k ∈ univ.erase 0, r' k * ∑' N : ZeroSum (ZMod L × ZMod L), weight (γ t) ε N *
          (signSinh C (loopCoeff (r t) C) N * loopForm C k N)) t := by
  have h1 := HasDerivAt.fun_sum (u := ({1, -1} : Finset ℝ)) fun σ _ ↦
    (hasDerivAt_tsum_weight_exp h0 hd hr ε C σ
      (hasPolyGrowth_sign_mul C hasPolyGrowth_one)).const_mul (1 / 2 : ℂ)
  have hpos : ∀ᶠ s in 𝓝 t, ∀ k ≠ 0, 0 < γ s k := by
    refine Filter.eventually_all.mpr fun k ↦ ?_
    by_cases hk : k = 0
    · exact .of_forall fun s h ↦ absurd hk h
    · exact ((hd k hk).continuousAt.eventually_const_lt (h0 k hk)).mono fun s h _ ↦ h
  have h2 : (fun s ↦ ∑' N : ZeroSum (ZMod L × ZMod L),
      weight (γ s) ε N * signCosh C (loopCoeff (r s) C) N) =ᶠ[𝓝 t] _ := hpos.mono fun s hs ↦ by
    have h := tsum_weight_mul_signCosh hs ε (r s) C hasPolyGrowth_one
    simp only [mul_one] at h
    exact h
  simp only [mul_one] at h1
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [half_sum_exchange]
  congr 2
  · refine sum_congr rfl fun k hk ↦ congrArg _ ?_
    exact (tsum_weight_mul_signCosh h0 ε (r t) C
      (hasPolyGrowth_norm_mode_sq (mem_erase.mp hk).1)).symm
  · refine sum_congr rfl fun k hk ↦ congrArg _ ?_
    exact (tsum_weight_mul_signSinh h0 ε (r t) C
      (hasPolyGrowth_loopForm C ⟨k, (mem_erase.mp hk).1⟩)).symm

theorem average_exchange {K : Type*} (T : Finset K) (a b : K → ℝ) (A B D : K → ℂ) (Z S : ℂ) :
    (-π * ∑ k ∈ T, a k * A k + π * ∑ k ∈ T, b k * B k) / S - Z / S * (-π * ∑ k ∈ T, a k * D k / S) =
      -π * ∑ k ∈ T, a k * (A k / S - Z / S * (D k / S)) + π * ∑ k ∈ T, b k * (B k / S) := by
  simp only [mul_sub, sum_sub_distrib, add_div, mul_div_assoc, sum_div]
  rw [mul_left_comm (Z / S), mul_sum _ _ (Z / S)]
  simp only [mul_left_comm (Z / S)]
  ring

/-- **The derivative of the magnetic average** along a curve of the parameters `γ` and `r`:
`d⟨c⟩ = -π Σ_k γ'_k (⟨c |N_k|²⟩ - ⟨c⟩ ⟨|N_k|²⟩) + π Σ_k r'_k ⟨s Re(N_k β_k)⟩`, where `c` and `s` are
`Π (-1)^{N_p}` times the hyperbolic cosine and sine of `π Σ_k r_k Re(N_k β_k)`. -/
theorem hasDerivAt_electricMean_signCosh {γ r : ℝ → ZMod L × ZMod L → ℝ}
    {γ' r' : ZMod L × ZMod L → ℝ} {t : ℝ} (hγ : ∀ k, γ t (-k) = γ t k)
    (h0 : ∀ k ≠ 0, 0 < γ t k) (hd : ∀ k ≠ 0, HasDerivAt (fun s ↦ γ s k) (γ' k) t)
    (hr : ∀ k ≠ 0, HasDerivAt (fun s ↦ r s k) (r' k) t) (ε : ZMod L × ZMod L → ℝ)
    (C : Finset (ZMod L × ZMod L)) :
    HasDerivAt (fun s ↦ electricMean (γ s) ε (signCosh C (loopCoeff (r s) C)))
      (-π * ∑ k ∈ univ.erase 0, γ' k *
          (electricMean (γ t) ε (fun N ↦ signCosh C (loopCoeff (r t) C) N *
              ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)) -
            electricMean (γ t) ε (signCosh C (loopCoeff (r t) C)) *
              electricMean (γ t) ε fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) :
                  ℂ)) +
        π * ∑ k ∈ univ.erase 0, r' k * electricMean (γ t) ε fun N ↦
          signSinh C (loopCoeff (r t) C) N * loopForm C k N) t := by
  have h1 := hasDerivAt_tsum_weight_signCosh h0 hd hr ε C
  have h2 := hasDerivAt_tsum_weight h0 hd ε hasPolyGrowth_one
  have hS := tsum_weight_ne_zero hγ h0 ε
  simp only [mul_one, one_mul] at h2
  have h3 := h1.average h2 hS
  rw [mul_div_assoc, sum_div, average_exchange] at h3
  exact h3

/-! ### The dual averages -/

/-- The squared modes of `M - ε`. -/
def dualModeWeight (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) (M : Based (0 : ZMod L × ZMod L)) :
    ℝ :=
  ‖SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k‖ ^ 2

theorem dualModeWeight_nonneg (ε : ZMod L × ZMod L → ℝ) (k : Momentum L)
    (M : Based (0 : ZMod L × ZMod L)) : 0 ≤ dualModeWeight ε k M :=
  sq_nonneg _

theorem dualWeight_eq_exp (γ ε : ZMod L × ZMod L → ℝ) (M : Based (0 : ZMod L × ZMod L)) :
    dualWeight γ ε M = Real.exp (-∑ k : Momentum L, π / γ k * dualModeWeight ε k M) := by
  rw [dualWeight, ← sum_modes (fun k ↦
    ‖SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k‖ ^ 2 / γ k), neg_mul,
        mul_sum]
  congr 2
  exact sum_congr rfl fun k _ ↦ by rw [dualModeWeight]; ring

theorem summable_exp_dualModeWeight (ε : ZMod L × ZMod L → ℝ) {r : ℝ} (hr : 0 < r) :
    Summable fun M : Based (0 : ZMod L × ZMod L) ↦
      Real.exp (-(r * ∑ k : Momentum L, dualModeWeight ε k M)) := by
  refine (summable_dualWeight (γ := fun _ ↦ π / r) (fun _ ↦ rfl)
    (fun _ _ ↦ div_pos Real.pi_pos hr) ε).congr fun M ↦ ?_
  rw [dualWeight_eq_exp, mul_sum]
  have := Real.pi_pos
  congr 2
  exact sum_congr rfl fun k _ ↦ by field_simp

theorem dualWeight_eq_amp (γ ε : ZMod L × ZMod L → ℝ) (M : Based (0 : ZMod L × ZMod L)) :
    (dualWeight γ ε M : ℂ) =
      amp (dualModeWeight ε) (fun k : Momentum L ↦ ((π / γ k : ℝ) : ℂ)) M := by
  rw [dualWeight_eq_exp, ofReal_exp, amp]
  push_cast
  rfl

theorem dualModeWeight_isPolyBounded (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) :
    IsPolyBounded (fun M ↦ ∑ k : Momentum L, dualModeWeight ε k M)
      fun M ↦ (dualModeWeight ε k M : ℂ) :=
  isPolyBounded_ofReal (C := 1) fun M ↦ by
    have h := single_le_sum (f := fun k : Momentum L ↦ dualModeWeight ε k M)
      (fun k _ ↦ dualModeWeight_nonneg ε k M) (mem_univ k)
    rw [abs_of_nonneg (dualModeWeight_nonneg ε k M)]
    linarith

theorem isAdmissible_dualModeWeight {γ : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) :
    IsAdmissible (fun M ↦ ∑ k : Momentum L, dualModeWeight ε k M) (dualModeWeight ε)
      fun k : Momentum L ↦ ((π / γ k : ℝ) : ℂ) :=
  isAdmissible_of_pos (dualModeWeight_nonneg ε) fun k ↦ by
    rw [ofReal_re]
    exact div_pos Real.pi_pos (h0 k k.property)

/-- The derivative of a dual sum along a curve of parameters. -/
theorem hasDerivAt_tsum_dualWeight {γ : ℝ → ZMod L × ZMod L → ℝ} {γ' : ZMod L × ZMod L → ℝ} {t : ℝ}
    (h0 : ∀ k ≠ 0, 0 < γ t k) (hd : ∀ k ≠ 0, HasDerivAt (fun s ↦ γ s k) (γ' k) t)
    (ε : ZMod L × ZMod L → ℝ) {f : Based (0 : ZMod L × ZMod L) → ℝ}
    (hf : IsPolyBounded (fun M ↦ ∑ k : Momentum L, dualModeWeight ε k M) fun M ↦ (f M : ℂ)) :
    HasDerivAt (fun s ↦ ∑' M : Based (0 : ZMod L × ZMod L), dualWeight (γ s) ε M * f M)
      (π * ∑ k ∈ univ.erase 0, γ' k / γ t k ^ 2 *
        ∑' M : Based (0 : ZMod L × ZMod L), dualWeight (γ t) ε M *
          (f M * ‖SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k‖ ^ 2)) t
              := by
  have h := hasDerivAt_tsum (fun M ↦ sum_nonneg fun k _ ↦ dualModeWeight_nonneg ε k M)
    (fun _ ↦ summable_exp_dualModeWeight ε) (dualModeWeight_isPolyBounded ε) hf
    (y := fun s (k : Momentum L) ↦ ((π / γ s k : ℝ) : ℂ))
    (a := fun k ↦ ((-(π * γ' k / γ t k ^ 2) : ℝ) : ℂ)) (t := t) (isAdmissible_dualModeWeight h0 ε)
    fun k ↦ (((hd k k.property).fun_inv (h0 k k.property).ne').const_mul π).ofReal_comp.congr_deriv
      (by congr 1; ring)
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun s ↦ ?_)
  · rw [Complex.reCLM_apply, ← ofReal_re (π * _)]
    congr 1
    rw [← sum_modes (fun k ↦ γ' k / γ t k ^ 2 * ∑' M : Based (0 : ZMod L × ZMod L),
      dualWeight (γ t) ε M *
        (f M * ‖SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k‖ ^ 2)),
            mul_sum,
      ofReal_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have h1 : ∑' M : Based (0 : ZMod L × ZMod L), (f M : ℂ) * dualModeWeight ε k M *
        amp (dualModeWeight ε) (fun k : Momentum L ↦ ((π / γ t k : ℝ) : ℂ)) M =
        ((∑' M : Based (0 : ZMod L × ZMod L), dualWeight (γ t) ε M *
          (f M * ‖SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k‖ ^ 2) : ℝ)
              : ℂ) := by
      rw [ofReal_tsum]
      refine tsum_congr fun M ↦ ?_
      rw [← dualWeight_eq_amp, dualModeWeight]
      push_cast
      ring
    rw [h1, ← ofReal_mul, ← ofReal_neg]
    congr 1
    ring
  · rw [Function.comp_apply, Complex.reCLM_apply]
    beta_reduce
    rw [← ofReal_re (∑' M : Based (0 : ZMod L × ZMod L), _), ofReal_tsum]
    refine congrArg _ (tsum_congr fun M ↦ ?_)
    rw [ofReal_mul, dualWeight_eq_amp, mul_comm]

/-- **The derivative of a dual average** along a curve of parameters:
`d⟨f⟩' = π Σ_k (γ'_k / γ_k²) (⟨f |M_k - ε_k|²⟩' - ⟨f⟩' ⟨|M_k - ε_k|²⟩')`. -/
theorem hasDerivAt_dualMean {γ : ℝ → ZMod L × ZMod L → ℝ} {γ' : ZMod L × ZMod L → ℝ} {t : ℝ}
    (hγ : ∀ k, γ t (-k) = γ t k) (h0 : ∀ k ≠ 0, 0 < γ t k)
    (hd : ∀ k ≠ 0, HasDerivAt (fun s ↦ γ s k) (γ' k) t) (ε : ZMod L × ZMod L → ℝ)
    {f : (ZMod L × ZMod L → ℤ) → ℝ}
    (hf : IsPolyBounded (fun M ↦ ∑ k : Momentum L, dualModeWeight ε k M)
      fun M : Based (0 : ZMod L × ZMod L) ↦ (f M : ℂ)) :
    HasDerivAt (fun s ↦ dualMean (γ s) ε f)
      (π * ∑ k ∈ univ.erase 0, γ' k / γ t k ^ 2 *
        (dualMean (γ t) ε (fun M ↦ f M * ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2) -
          dualMean (γ t) ε f *
            dualMean (γ t) ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2)) t := by
  have h1 := hasDerivAt_tsum_dualWeight h0 hd ε hf
  have h2 := hasDerivAt_tsum_dualWeight h0 hd ε (f := fun _ ↦ 1)
    (isPolyBounded_of_norm_le (C := 1) fun _ ↦ by simp)
  simp only [mul_one, one_mul] at h2
  have hS := (tsum_dualWeight_pos hγ h0 ε).ne'
  refine (h1.div h2 hS).congr_deriv ?_
  simp only [dualMean]
  set S := ∑' M : Based (0 : ZMod L × ZMod L), dualWeight (γ t) ε M
  have h3 : ∀ a b c : ℝ, (a * S - b * c) / S ^ 2 = a / S - b / S * (c / S) := fun a b c ↦ by
    field_simp
  rw [h3, mul_div_assoc, mul_div_assoc, sum_div, sum_div, mul_left_comm, ← mul_sub, mul_sum,
    ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  ring

end CompactQED

end LGT

end
