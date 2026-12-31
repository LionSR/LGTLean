/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDDualMoments
import LGTLean.Examples.CompactQEDOperator

/-!
# The periodic Gaussian states in the basis of the electric field

The periodic Gaussian state of compact QED on the `L × L` torus with the parameters
`z_k = γ_k^R + iγ_k^I` and the static charges `ε` is, up to a factor that does not depend on the
configuration, the vector of `ℓ²(ℤ^P / ℤ(1, …, 1))`

`Φ_z(n) = exp(-(π/2) Σ_{k ≠ 0} |(n + ε)_k|² / z_k)` (`LGT.CompactQED.gaussianState`),

whose values are the Fourier coefficients of the Gaussian on the vectors of sum zero
(`LGT.CompactQED.integral_gaussian_mul_character`). The vector is differentiable in the norm of `ℓ²`
along curves of parameters (`LGT.CompactQED.hasDerivAt_gaussianState`); the derivative in `γ_k^R` is
`LGT.CompactQED.tangentVec`, that in `γ_k^I` is `i` times it. The Gram matrix of the projected
tangent vectors is the one of the source (`LGT.CompactQED.tangentGram_eq_gram`), and the projected
tangent vectors of a set of representatives of the momenta modulo the sign are linearly independent
(`LGT.CompactQED.linearIndependent_orthPart_tangentVec`), as the source states without proof.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 180–222 and 489–497.
-/

open Finset Complex LGT.SquareTorus LGT.ConstrainedTheta ManyBody ManyBody.ExpFamily
open scoped Real ComplexConjugate InnerProductSpace lp

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} [NeZero L]

/-! ### The squared modes of a height class -/

theorem mode_add_const (x : ZMod L × ZMod L → ℂ) (a : ℂ) {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    SquareTorus.fourier (fun p ↦ x p + a) k = SquareTorus.fourier x k := by
  simp only [SquareTorus.fourier, mul_add, sum_add_distrib, ← sum_mul, sum_wave_right, ite_eq_right
      hk, zero_mul,
    add_zero]

/-- The squared modes `|(n + ε)_k|²`, `k ≠ 0`, of a height class. -/
def heightWeight (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) : Heights L ℤ → ℝ :=
  Quotient.lift
    (fun n : ZMod L × ZMod L → ℤ ↦ ‖SquareTorus.fourier (fun p ↦ (n p : ℂ) + ε p) k‖ ^ 2) (by
    intro n m h
    obtain ⟨a, ha⟩ := QuotientAddGroup.leftRel_apply.mp h
    have h1 : ∀ p, m p = n p + a := fun p ↦ by
      have := congrFun ha p
      simp only [Pi.constAddMonoidHom_apply, Pi.add_apply, Pi.neg_apply] at this
      linarith [show a = -n p + m p from this]
    have h2 : (fun p ↦ (m p : ℂ) + ε p) = fun p ↦ ((n p : ℂ) + ε p) + (a : ℂ) := by
      funext p
      rw [h1]
      push_cast
      ring
    change ‖SquareTorus.fourier (fun p ↦ (n p : ℂ) + ε p) k‖ ^ 2 = ‖SquareTorus.fourier (fun p ↦ (m
        p : ℂ) + ε p) k‖ ^ 2
    rw [h2, mode_add_const _ _ k.property])

theorem heightWeight_mk (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) (n : ZMod L × ZMod L → ℤ) :
    heightWeight ε k (Heights.mk n) = ‖SquareTorus.fourier (fun p ↦ (n p : ℂ) + ε p) k‖ ^ 2 :=
  rfl

theorem heightWeight_nonneg (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) (q : Heights L ℤ) :
    0 ≤ heightWeight ε k q := by
  induction q using QuotientAddGroup.induction_on with
  | H n => exact sq_nonneg _

/-- The height classes and the integer vectors that vanish at the origin, with the sign of the
source. -/
def heightsEquiv : Based (0 : ZMod L × ZMod L) ≃ Heights L ℤ :=
  Equiv.ofBijective (fun M ↦ Heights.mk (-(M : ZMod L × ZMod L → ℤ))) (by
    constructor
    · intro M M' h
      obtain ⟨a, ha⟩ := QuotientAddGroup.eq.mp h
      have h1 : ∀ p, a = (M : ZMod L × ZMod L → ℤ) p - (M' : ZMod L × ZMod L → ℤ) p := fun p ↦ by
        have := congrFun ha p
        simp only [Pi.constAddMonoidHom_apply, Pi.add_apply, Pi.neg_apply, neg_neg] at this
        linarith [show a = _ from this]
      have h2 := h1 0
      rw [M.property, M'.property, sub_zero] at h2
      refine Subtype.ext (funext fun p ↦ ?_)
      have := h1 p
      omega
    · intro q
      induction q using QuotientAddGroup.induction_on with
      | H n =>
        refine ⟨⟨fun p ↦ n 0 - n p, by simp⟩, QuotientAddGroup.eq.mpr ⟨n 0, funext fun p ↦ ?_⟩⟩
        simp)

theorem heightWeight_heightsEquiv (ε : ZMod L × ZMod L → ℝ) (k : Momentum L)
    (M : Based (0 : ZMod L × ZMod L)) :
    heightWeight ε k (heightsEquiv M) = dualModeWeight ε k M := by
  change ‖SquareTorus.fourier (fun p ↦ (((-(M : ZMod L × ZMod L → ℤ)) p : ℤ) : ℂ) + ε p) k‖ ^ 2 = _
  have h : SquareTorus.fourier (fun p ↦ (((-(M : ZMod L × ZMod L → ℤ)) p : ℤ) : ℂ) + ε p) k =
      -SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k := by
    simp only [SquareTorus.fourier, ← mul_neg, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun p _ ↦ ?_)
    rw [Pi.neg_apply]
    push_cast
    ring
  rw [h, norm_neg, dualModeWeight]

theorem heightWeight_neg (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) (q : Heights L ℤ) :
    heightWeight ε k.neg q = heightWeight ε k q := by
  obtain ⟨M, rfl⟩ := heightsEquiv.surjective q
  rw [heightWeight_heightsEquiv, heightWeight_heightsEquiv, dualModeWeight, dualModeWeight,
    Momentum.neg, norm_mode_sub_neg]

theorem summable_exp_heightWeight (ε : ZMod L × ZMod L → ℝ) {r : ℝ} (hr : 0 < r) :
    Summable fun q : Heights L ℤ ↦ Real.exp (-(r * ∑ k : Momentum L, heightWeight ε k q)) := by
  rw [← heightsEquiv.summable_iff]
  refine (summable_exp_dualModeWeight ε hr).congr fun M ↦ ?_
  simp only [Function.comp_apply, heightWeight_heightsEquiv]

theorem sum_heightWeight_nonneg (ε : ZMod L × ZMod L → ℝ) (q : Heights L ℤ) :
    0 ≤ ∑ k : Momentum L, heightWeight ε k q :=
  sum_nonneg fun k _ ↦ heightWeight_nonneg ε k q

theorem heightWeight_isPolyBounded (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) :
    IsPolyBounded (fun q ↦ ∑ k : Momentum L, heightWeight ε k q)
      fun q ↦ (heightWeight ε k q : ℂ) :=
  isPolyBounded_ofReal (C := 1) fun q ↦ by
    have h := single_le_sum (f := fun k : Momentum L ↦ heightWeight ε k q)
      (fun k _ ↦ heightWeight_nonneg ε k q) (mem_univ k)
    rw [abs_of_nonneg (heightWeight_nonneg ε k q)]
    linarith

/-! ### The states -/

/-- The complex parameter `z_k = γ_k^R + i γ_k^I`. Source: arXiv:2006.10038v2, lines 190–195. -/
def zParam (g h : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  g k + I * h k

/-- The coefficients `π/(2 z_k)` of the squared modes. -/
def stateParam (g h : ZMod L × ZMod L → ℝ) (k : Momentum L) : ℂ :=
  π / 2 * (zParam g h k)⁻¹

/-- The vectors `u(n) exp(-(π/2) Σ_{k ≠ 0} |(n + ε)_k|² / z_k)` of `ℓ²`. -/
def stateVec (g h ε : ZMod L × ZMod L → ℝ) (u : Heights L ℤ → ℂ) : ℓ²(Heights L ℤ, ℂ) :=
  vec (heightWeight ε) u (stateParam g h)

/-- **The periodic Gaussian state in the basis of the electric field**,
`Φ_z(n) = exp(-(π/2) Σ_{k ≠ 0} |(n + ε)_k|² / z_k)`. Source: arXiv:2006.10038v2, lines 180–222, in
the Fourier basis (`LGT.CompactQED.integral_gaussian_mul_character`). -/
def gaussianState (g h ε : ZMod L × ZMod L → ℝ) : ℓ²(Heights L ℤ, ℂ) :=
  stateVec g h ε fun _ ↦ 1

/-- **The tangent vector** `∂Φ_z/∂γ_k^R = (π/2) m_k z_k⁻² |(n + ε)_k|² Φ_z(n)`, where `γ_k = γ_{-k}`
is one variable. Source: arXiv:2006.10038v2, line 489. -/
def tangentVec (g h ε : ZMod L × ZMod L → ℝ) (k : Momentum L) : ℓ²(Heights L ℤ, ℂ) :=
  (π / 2 * mult (k : ZMod L × ZMod L) * (zParam g h k ^ 2)⁻¹ : ℂ) •
    stateVec g h ε fun q ↦ (heightWeight ε k q : ℂ)

variable {g h : ZMod L × ZMod L → ℝ}

omit [NeZero L] in
theorem zParam_ne_zero {k : ZMod L × ZMod L} (hk : 0 < g k) : zParam g h k ≠ 0 := fun e ↦ by
  have h1 : (zParam g h k).re = g k := by simp [zParam]
  rw [e, zero_re] at h1
  exact hk.ne h1

/-- `2 Re(π/(2 z_k)) = π/γ_k`. -/
theorem two_mul_re_stateParam (h0 : ∀ k ≠ 0, 0 < g k) (k : Momentum L) :
    2 * (stateParam g h k).re = π / total g h k := by
  have hk := h0 k k.property
  have h1 : stateParam g h k = ((π / 2 : ℝ) : ℂ) * (zParam g h k)⁻¹ := by
    rw [stateParam]
    push_cast
    rfl
  have h2 : normSq (zParam g h k) = g k ^ 2 + h k ^ 2 := by
    simp [zParam, normSq_apply]
    ring
  have h3 : (zParam g h k).re = g k := by simp [zParam]
  rw [h1, re_ofReal_mul, inv_re, h2, h3, total]
  have : 0 < g k ^ 2 + h k ^ 2 := by positivity
  field_simp

theorem isAdmissible_stateParam (h0 : ∀ k ≠ 0, 0 < g k) (ε : ZMod L × ZMod L → ℝ) :
    IsAdmissible (fun q ↦ ∑ k : Momentum L, heightWeight ε k q) (heightWeight ε)
      (stateParam g h) :=
  isAdmissible_of_pos (heightWeight_nonneg ε) fun k ↦ by
    have h1 := two_mul_re_stateParam (h := h) h0 k
    have h2 : 0 < π / total g h k := div_pos Real.pi_pos (total_pos h0 k k.property)
    linarith

/-- The functions of polynomial growth on the height classes. -/
abbrev HeightPoly (ε : ZMod L × ZMod L → ℝ) (u : Heights L ℤ → ℂ) : Prop :=
  IsPolyBounded (fun q ↦ ∑ k : Momentum L, heightWeight ε k q) u

theorem heightPoly_one (ε : ZMod L × ZMod L → ℝ) : HeightPoly ε fun _ ↦ 1 :=
  isPolyBounded_of_norm_le (C := 1) fun _ ↦ by simp

theorem stateVec_apply (h0 : ∀ k ≠ 0, 0 < g k) (ε : ZMod L × ZMod L → ℝ) {u : Heights L ℤ → ℂ}
    (hu : HeightPoly ε u) (q : Heights L ℤ) :
    stateVec g h ε u q = u q * amp (heightWeight ε) (stateParam g h) q :=
  vec_apply (sum_heightWeight_nonneg ε) (fun _ ↦ summable_exp_heightWeight ε) hu
    (isAdmissible_stateParam h0 ε) q

/-- The scalar products are sums over the integer vectors modulo the constant ones with the dual
weight. -/
theorem inner_stateVec (h0 : ∀ k ≠ 0, 0 < g k) (ε : ZMod L × ZMod L → ℝ) {u v : Heights L ℤ → ℂ}
    (hu : HeightPoly ε u) (hv : HeightPoly ε v) :
    ⟪stateVec g h ε u, stateVec g h ε v⟫_ℂ = ∑' M : Based (0 : ZMod L × ZMod L),
      conj (u (heightsEquiv M)) * v (heightsEquiv M) * (dualWeight (total g h) ε M : ℂ) := by
  rw [stateVec, stateVec, inner_vec (sum_heightWeight_nonneg ε)
    (fun _ ↦ summable_exp_heightWeight ε) hu hv (isAdmissible_stateParam h0 ε),
    ← heightsEquiv.tsum_eq]
  refine tsum_congr fun M ↦ ?_
  simp only [heightWeight_heightsEquiv, two_mul_re_stateParam h0, dualWeight_eq_exp]

/-- The derivative of the vectors along a curve of parameters, in the norm of `ℓ²`. -/
theorem hasDerivAt_stateVec {g h : ℝ → ZMod L × ZMod L → ℝ} {g' h' : ZMod L × ZMod L → ℝ} {t : ℝ}
    (h0 : ∀ k ≠ 0, 0 < g t k) (hdg : ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t)
    (hdh : ∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' k) t) (ε : ZMod L × ZMod L → ℝ)
    {u : Heights L ℤ → ℂ} (hu : HeightPoly ε u) :
    HasDerivAt (fun s ↦ stateVec (g s) (h s) ε u)
      (∑ k : Momentum L, (π / 2 * (g' k + I * h' k) * (zParam (g t) (h t) k ^ 2)⁻¹ : ℂ) •
        stateVec (g t) (h t) ε fun q ↦ u q * heightWeight ε k q) t := by
  have h1 := hasDerivAt_vec (sum_heightWeight_nonneg ε) (fun _ ↦ summable_exp_heightWeight ε)
    (heightWeight_isPolyBounded ε) hu (y := fun s ↦ stateParam (g s) (h s))
    (isAdmissible_stateParam h0 ε) (a := fun k ↦
      π / 2 * (-(g' k + I * h' k) / zParam (g t) (h t) k ^ 2)) fun k ↦
      ((((hdg k k.property).ofReal_comp).fun_add
        ((hdh k k.property).ofReal_comp.const_mul I)).fun_inv
          (zParam_ne_zero (h0 k k.property))).const_mul _
  refine h1.congr_deriv ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← neg_smul]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-! ### The scalar products of the tangent vectors -/

theorem heightPoly_weight (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) :
    HeightPoly ε fun q ↦ (heightWeight ε k q : ℂ) :=
  heightWeight_isPolyBounded ε k

section Moments

variable (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k) (h0 : ∀ k ≠ 0, 0 < g k)
include hg hh h0

/-- The square of the norm of the state. -/
def stateNorm (g h ε : ZMod L × ZMod L → ℝ) : ℝ :=
  ∑' M : Based (0 : ZMod L × ZMod L), dualWeight (total g h) ε M

theorem stateNorm_pos (ε : ZMod L × ZMod L → ℝ) : 0 < stateNorm g h ε :=
  tsum_dualWeight_pos (total_neg hg hh) (total_pos h0) ε

/-- The scalar product of two vectors with real prefactors is a dual average. -/
theorem inner_stateVec_eq_dualMean (ε : ZMod L × ZMod L → ℝ) {u v : Heights L ℤ → ℂ}
    (hu : HeightPoly ε u) (hv : HeightPoly ε v) {f : (ZMod L × ZMod L → ℤ) → ℝ}
    (hf : ∀ M : Based (0 : ZMod L × ZMod L),
      conj (u (heightsEquiv M)) * v (heightsEquiv M) = f M) :
    ⟪stateVec g h ε u, stateVec g h ε v⟫_ℂ =
      ((stateNorm g h ε * dualMean (total g h) ε f : ℝ) : ℂ) := by
  rw [inner_stateVec h0 ε hu hv, dualMean, stateNorm,
    mul_div_cancel₀ _ (tsum_dualWeight_pos (total_neg hg hh) (total_pos h0) ε).ne', ofReal_tsum]
  refine tsum_congr fun M ↦ ?_
  rw [hf, ← ofReal_mul, mul_comm]

omit hg hh in
theorem inner_gaussianState_self (ε : ZMod L × ZMod L → ℝ) :
    ⟪gaussianState g h ε, gaussianState g h ε⟫_ℂ = (stateNorm g h ε : ℂ) := by
  rw [gaussianState, inner_stateVec h0 ε (heightPoly_one ε) (heightPoly_one ε), stateNorm,
    ofReal_tsum]
  simp

omit hg hh in
theorem norm_gaussianState_sq (ε : ZMod L × ZMod L → ℝ) :
    ‖gaussianState g h ε‖ ^ 2 = stateNorm g h ε := by
  have h1 := inner_gaussianState_self (h := h) h0 ε
  rw [inner_self_eq_norm_sq_to_K] at h1
  simp only [coe_algebraMap, ← ofReal_pow] at h1
  exact ofReal_injective h1

theorem gaussianState_ne_zero (ε : ZMod L × ZMod L → ℝ) : gaussianState g h ε ≠ 0 := fun e ↦ by
  have h1 := norm_gaussianState_sq (h := h) h0 ε
  rw [e, norm_zero] at h1
  have := stateNorm_pos hg hh h0 ε
  simp at h1
  linarith

theorem inner_weight_state (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) :
    ⟪stateVec g h ε fun q ↦ (heightWeight ε k q : ℂ), gaussianState g h ε⟫_ℂ =
      ((stateNorm g h ε * dualSq (total g h) ε k : ℝ) : ℂ) :=
  inner_stateVec_eq_dualMean hg hh h0 ε (heightPoly_weight ε k) (heightPoly_one ε) fun M ↦ by
    rw [heightWeight_heightsEquiv, conj_ofReal, mul_one]
    rfl

theorem inner_state_weight (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) :
    ⟪gaussianState g h ε, stateVec g h ε fun q ↦ (heightWeight ε k q : ℂ)⟫_ℂ =
      ((stateNorm g h ε * dualSq (total g h) ε k : ℝ) : ℂ) :=
  inner_stateVec_eq_dualMean hg hh h0 ε (heightPoly_one ε) (heightPoly_weight ε k) fun M ↦ by
    rw [heightWeight_heightsEquiv, map_one, one_mul]
    rfl

theorem inner_weight_weight (ε : ZMod L × ZMod L → ℝ) (k k' : Momentum L) :
    ⟪stateVec g h ε fun q ↦ (heightWeight ε k q : ℂ),
        stateVec g h ε fun q ↦ (heightWeight ε k' q : ℂ)⟫_ℂ =
      ((stateNorm g h ε * dualSqMul (total g h) ε k k' : ℝ) : ℂ) :=
  inner_stateVec_eq_dualMean hg hh h0 ε (heightPoly_weight ε k) (heightPoly_weight ε k')
    fun M ↦ by
      rw [heightWeight_heightsEquiv, heightWeight_heightsEquiv, conj_ofReal, ← ofReal_mul]
      rfl

/-- **The Gram matrix of the projected tangent vectors** in terms of the dual averages. -/
theorem tangentGram_eq_dual (ε : ZMod L × ZMod L → ℝ) {ι : Type*} (ρ : ι → Momentum L) (i j : ι) :
    tangentGram (gaussianState g h ε) (fun i ↦ tangentVec g h ε (ρ i)) i j =
      π ^ 2 / 4 * mult (ρ i : ZMod L × ZMod L) * mult (ρ j : ZMod L × ZMod L) *
        (conj (zParam g h (ρ i)) ^ 2)⁻¹ * (zParam g h (ρ j) ^ 2)⁻¹ *
        ((dualSqMul (total g h) ε (ρ i) (ρ j) -
          dualSq (total g h) ε (ρ i) * dualSq (total g h) ε (ρ j) : ℝ) : ℂ) := by
  have hZ := ofReal_ne_zero.mpr (stateNorm_pos hg hh h0 ε).ne'
  have hn := gaussianState_ne_zero hg hh h0 ε
  have hnn := norm_gaussianState_sq (h := h) h0 ε
  rw [tangentGram, Matrix.of_apply, inner_orthPart_orthPart hn, orthPart_apply, hnn]
  simp only [inner_sub_left, inner_smul_left, tangentVec, inner_smul_right,
    inner_state_weight hg hh h0, inner_weight_weight hg hh h0, map_mul, conj_ofReal, map_div₀,
    map_inv₀, map_pow, map_ofNat]
  push_cast
  field_simp
  ring

theorem dual_eq_gram (ε : ZMod L × ZMod L → ℝ) (k k' : Momentum L) :
    π ^ 2 / 4 * mult (k : ZMod L × ZMod L) * mult (k' : ZMod L × ZMod L) *
        (conj (zParam g h k) ^ 2)⁻¹ * (zParam g h k' ^ 2)⁻¹ *
        ((dualSqMul (total g h) ε k k' -
          dualSq (total g h) ε k * dualSq (total g h) ε k' : ℝ) : ℂ) = gram g h ε k k' := by
  have hγ := total_neg hg hh
  have hp := total_pos (h := h) h0
  rw [gram_eq hg hh h0 ε k.property k'.property]
  have e1 : meanSq g h ε k = _ := electricMean_norm_mode_sq hγ hp ε k.property
  have e2 : meanSq g h ε k' = _ := electricMean_norm_mode_sq hγ hp ε k'.property
  have e3 : meanSqMul g h ε k k' = _ :=
    electricMean_norm_mode_sq_mul hγ hp ε k.property k'.property
  have e4 : (dualMean (total g h) ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2) =
    dualSq (total g h) ε k := rfl
  have e5 : (dualMean (total g h) ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k'‖ ^ 2)
      =
    dualSq (total g h) ε k' := rfl
  rw [e4] at e1
  rw [e5] at e2
  have hk := ofReal_ne_zero.mpr (h0 k k.property).ne'
  have hk' := ofReal_ne_zero.mpr (h0 k' k'.property).ne'
  have hm := ofReal_ne_zero.mpr (mult_ne_zero (k : ZMod L × ZMod L))
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : ∀ l : Momentum L, conj (zParam g h l) = g l - I * h l := fun l ↦ by
    simp only [zParam, map_add, map_mul, conj_ofReal, conj_I]
    ring
  have hz : ∀ l : Momentum L, (g l : ℂ) - I * h l ≠ 0 := fun l ↦ by
    rw [← hc]
    exact (map_ne_zero _).mpr (zParam_ne_zero (h0 l l.property))
  have hz' : ∀ l : Momentum L, (g l : ℂ) + I * h l ≠ 0 := fun l ↦
    zParam_ne_zero (h0 l l.property)
  have ht : ∀ l : Momentum L, (total g h l : ℂ) =
      (g l + I * h l) * (g l - I * h l) / g l := fun l ↦ by
    have := ofReal_ne_zero.mpr (h0 l l.property).ne'
    rw [total]
    push_cast
    field_simp
    linear_combination (h l : ℂ) ^ 2 * I_sq
  have hb : (1 - (h k / g k : ℂ) ^ 2) * (1 - (h k' / g k' : ℂ) ^ 2) +
      4 * (h k / g k) * (h k' / g k') + 2 * I * (h k / g k) * (1 - (h k' / g k') ^ 2) -
      2 * I * (1 - (h k / g k) ^ 2) * (h k' / g k') =
      ((g k + I * h k) / g k) ^ 2 * ((g k' - I * h k') / g k') ^ 2 := by
    field_simp
    ring_nf
    simp only [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring,
      show I ^ 4 = 1 by rw [show 4 = 2 * 2 by norm_num, pow_mul, I_sq]; norm_num]
    ring
  have hd : (1 / g k + h k ^ 2 / g k ^ 3 : ℂ) = (g k + I * h k) * (g k - I * h k) / g k ^ 3 := by
    field_simp
    linear_combination (h k : ℂ) ^ 2 * I_sq
  have z1 := hz k
  have z2 := hz k'
  have z3 := hz' k
  have z4 := hz' k'
  rw [hb, gramDiag, hd, e1, e2, e3, hc]
  by_cases hkk : (k' : ZMod L × ZMod L) = k ∨ (k' : ZMod L × ZMod L) = -k
  · have hkk' : (k : ZMod L × ZMod L) = k' ∨ (k : ZMod L × ZMod L) = -k' := by
      rcases hkk with e | e
      · exact .inl e.symm
      · exact .inr (by rw [e, neg_neg])
    have q1 : g k' = g k := by rcases hkk with e | e <;> simp [e, hg]
    have q2 : h k' = h k := by rcases hkk with e | e <;> simp [e, hh]
    have q3 : mult (k' : ZMod L × ZMod L) = mult (k : ZMod L × ZMod L) := by
      rcases hkk with e | e <;> simp [e, mult_neg]
    have q4 : dualSq (total g h) ε k' = dualSq (total g h) ε k := by
      rcases hkk with e | e <;> simp only [e, dualSq, norm_mode_sub_neg]
    have q5 : total g h k' = total g h k := by rw [total, total, q1, q2]
    rw [ite_eq_left hkk, ite_eq_left hkk', q5, zParam, q1, q2, q3, q4]
    push_cast
    rw [ht]
    generalize (g k + I * h k : ℂ) = Z at z3 ⊢
    generalize (g k - I * h k : ℂ) = Z' at z1 ⊢
    field_simp
    ring
  · have hkk' : ¬((k : ZMod L × ZMod L) = k' ∨ (k : ZMod L × ZMod L) = -k') := by
      rintro (e | e)
      · exact hkk (.inl e.symm)
      · exact hkk (.inr (by rw [e, neg_neg]))
    rw [ite_eq_right hkk, ite_eq_right hkk', zParam]
    push_cast
    rw [ht, ht]
    generalize (g k + I * h k : ℂ) = Z at z3 ⊢
    generalize (g k - I * h k : ℂ) = Z' at z1 ⊢
    generalize (g k' + I * h k' : ℂ) = W at z4 ⊢
    generalize (g k' - I * h k' : ℂ) = W' at z2 ⊢
    field_simp
    ring

/-- **The Gram matrix of the state in the electric basis is the one of the periodic Gaussian** on
the plaquette angles (`LGT.CompactQED.gram`), computed in `LGT.CompactQED.gram_eq`. -/
theorem tangentGram_eq_gram (ε : ZMod L × ZMod L → ℝ) {ι : Type*} (ρ : ι → Momentum L) (i j : ι) :
    tangentGram (gaussianState g h ε) (fun i ↦ tangentVec g h ε (ρ i)) i j =
      gram g h ε (ρ i) (ρ j) :=
  (tangentGram_eq_dual hg hh h0 ε ρ i j).trans (dual_eq_gram hg hh h0 ε (ρ i) (ρ j))

end Moments

/-! ### Linear independence -/

/-- The momenta `ρ_i` represent the classes `{k, -k}`, `k ≠ 0`, once each. Source:
arXiv:2006.10038v2, `defkr`, lines 198–205, the set `𝒦`. -/
def IsHalfSystem {ι : Type*} (ρ : ι → Momentum L) : Prop :=
  ∀ k : Momentum L, ∃! i, k = ρ i ∨ k = (ρ i).neg

theorem Momentum.neg_neg (k : Momentum L) : k.neg.neg = k :=
  Subtype.ext (_root_.neg_neg _)

/-- There is a set of representatives. -/
theorem exists_isHalfSystem :
    ∃ s : Finset (Momentum L), IsHalfSystem fun k : s ↦ (k : Momentum L) := by
  classical
  let S : Setoid (Momentum L) :=
    ⟨fun k l ↦ l = k ∨ l = k.neg, fun k ↦ .inl rfl, by
      rintro k l (e | e)
      · exact .inl e.symm
      · exact .inr (by rw [e, Momentum.neg_neg]), by
      rintro k l m (e | e) (e' | e')
      · exact .inl (by rw [e', e])
      · exact .inr (by rw [e', e])
      · exact .inr (by rw [e', e])
      · exact .inl (by rw [e', e, Momentum.neg_neg])⟩
  refine ⟨univ.image fun q : Quotient S ↦ q.out, fun k ↦ ?_⟩
  refine ⟨⟨(⟦k⟧ : Quotient S).out, mem_image_of_mem _ (mem_univ _)⟩, Quotient.mk_out k, ?_⟩
  rintro ⟨l, hl⟩ h
  obtain ⟨q, -, rfl⟩ := mem_image.mp hl
  refine Subtype.ext (congrArg Quotient.out ?_)
  rw [← Quotient.out_eq q]
  exact Quotient.sound h

theorem mode_single (q k : ZMod L × ZMod L) :
    SquareTorus.fourier (fun p ↦ ((Pi.single q 1 : ZMod L × ZMod L → ℤ) p : ℂ)) k =
        (L : ℂ)⁻¹ * wave k q := by
  simp [SquareTorus.fourier, Pi.single_apply]

/-- A linear combination of the squared modes that is constant on the integer vectors is zero. -/
theorem eq_zero_of_sum_mul_norm_mode_sq_eq {ι : Type*} [Fintype ι] {ρ : ι → Momentum L}
    (hρ : IsHalfSystem ρ) (ε : ZMod L × ZMod L → ℝ) {d : ι → ℂ} {β : ℂ}
    (hd : ∀ n : ZMod L × ZMod L → ℤ,
      ∑ i, d i * ((‖SquareTorus.fourier (fun p ↦ (n p : ℂ) + ε p) (ρ i)‖ ^ 2 : ℝ) : ℂ) = β) : d = 0
          := by
  classical
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h1 : ∀ q : ZMod L × ZMod L,
      ∑ i, d i * (wave (ρ i).val q + conj (wave (ρ i).val q)) = 0 := fun q ↦ by
    let u : ZMod L × ZMod L → ℤ := Pi.single 0 1
    let v : ZMod L × ZMod L → ℤ := Pi.single q 1
    have h2 : ∀ i, d i * ((‖SquareTorus.fourier (fun p ↦ ((u + v) p : ℂ) + ε p) (ρ i)‖ ^ 2 : ℝ) : ℂ)
        -
        d i * ((‖SquareTorus.fourier (fun p ↦ (u p : ℂ) + ε p) (ρ i)‖ ^ 2 : ℝ) : ℂ) -
        d i * ((‖SquareTorus.fourier (fun p ↦ (v p : ℂ) + ε p) (ρ i)‖ ^ 2 : ℝ) : ℂ) +
        d i * ((‖SquareTorus.fourier (fun p ↦ (((0 : ZMod L × ZMod L → ℤ) p : ℤ) : ℂ) + ε p) (ρ i)‖
            ^ 2 : ℝ) : ℂ) =
        ((L : ℂ) ^ 2)⁻¹ * (d i * (wave (ρ i).val q + conj (wave (ρ i).val q))) := fun i ↦ by
      have ma : ∀ x y : ZMod L × ZMod L → ℂ, SquareTorus.fourier (fun p ↦ x p + y p) (ρ i) =
          SquareTorus.fourier x (ρ i) + SquareTorus.fourier y (ρ i) := fun x y ↦ by
        simp only [SquareTorus.fourier, mul_add, sum_add_distrib]
      have e1 : (fun p ↦ (((u + v) p : ℤ) : ℂ) + ε p) =
          fun p ↦ (fun p ↦ (u p : ℂ) + v p) p + ε p := by
        funext p
        simp
      rw [e1, ma _ fun p ↦ (ε p : ℂ), ma _ fun p ↦ (ε p : ℂ), ma _ fun p ↦ (ε p : ℂ),
        ma _ fun p ↦ (ε p : ℂ), ma (fun p ↦ (u p : ℂ)) fun p ↦ (v p : ℂ), mode_single, mode_single,
        wave_zero_right]
      have e2 : SquareTorus.fourier (fun p ↦ (((0 : ZMod L × ZMod L → ℤ) p : ℤ) : ℂ)) (ρ i) = 0 :=
          by simp [SquareTorus.fourier]
      rw [e2]
      simp only [← normSq_eq_norm_sq, ← mul_conj, map_add, map_mul, map_inv₀, map_natCast, map_one,
        map_zero]
      field_simp
      ring
    have h3 := sum_congr rfl fun i (_ : i ∈ univ) ↦ h2 i
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hd, hd, hd, hd, ← mul_sum] at h3
    simpa [hL] using h3.symm
  funext j
  have h2 : ∑ q, conj (wave (ρ j).val q) *
      ∑ i, d i * (wave (ρ i).val q + conj (wave (ρ i).val q)) = 0 := by
    simp only [h1, mul_zero, sum_const_zero]
  simp only [mul_sum] at h2
  rw [sum_comm] at h2
  have h3 : ∀ i, ∑ q, conj (wave (ρ j).val q) *
      (d i * (wave (ρ i).val q + conj (wave (ρ i).val q))) =
      d i * ((if (ρ i : ZMod L × ZMod L) = ρ j then (L : ℂ) ^ 2 else 0) +
        if -(ρ i : ZMod L × ZMod L) = ρ j then (L : ℂ) ^ 2 else 0) := fun i ↦ by
    rw [← sum_wave_mul_conj, ← sum_wave_mul_conj, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [wave_neg_left]
    ring
  rw [sum_congr rfl fun i _ ↦ h3 i, sum_eq_single j] at h2
  · rw [ite_eq_left rfl] at h2
    refine (mul_eq_zero.mp h2).resolve_right ?_
    split_ifs
    · rw [← two_mul]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hL)
    · simpa using hL
  · intro i _ hij
    have h4 := (hρ (ρ j)).unique (y₁ := i) (y₂ := j)
    have h5 : ¬(ρ i : ZMod L × ZMod L) = ρ j := fun e ↦
      hij (h4 (.inl (Subtype.ext e.symm)) (.inl rfl))
    have h6 : ¬-(ρ i : ZMod L × ZMod L) = ρ j := fun e ↦
      hij (h4 (.inr (Subtype.ext e.symm)) (.inl rfl))
    rw [ite_eq_right h5, ite_eq_right h6, add_zero, mul_zero]
  · exact fun h ↦ absurd (mem_univ j) h

/-- **The projected tangent vectors are linearly independent** if one momentum of each class
`{k, -k}` is taken. Source: arXiv:2006.10038v2, line 496, stated without proof. -/
theorem linearIndependent_orthPart_tangentVec {g h : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < g k)
    (ε : ZMod L × ZMod L → ℝ) {ι : Type*} [Finite ι] {ρ : ι → Momentum L}
    (hρ : IsHalfSystem ρ) : LinearIndependent ℂ fun i ↦
      orthPart (gaussianState g h ε) (tangentVec g h ε (ρ i)) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [← map_smul, ← map_sum] at hc
  rw [orthPart_apply, sub_eq_zero] at hc
  generalize (((‖gaussianState g h ε‖ ^ 2)⁻¹ : ℝ) : ℂ) * _ = β at hc
  let a : ι → ℂ := fun i ↦ π / 2 * mult (ρ i : ZMod L × ZMod L) * (zParam g h (ρ i) ^ 2)⁻¹
  have ha : ∀ i, a i ≠ 0 := fun i ↦ mul_ne_zero (mul_ne_zero
    (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
    (ofReal_ne_zero.mpr (mult_ne_zero _)))
      (inv_ne_zero (pow_ne_zero 2 (zParam_ne_zero (h0 _ (ρ i).property))))
  have h1 : (fun i ↦ c i * a i) = 0 := by
    refine eq_zero_of_sum_mul_norm_mode_sq_eq hρ ε (β := β) fun n ↦ ?_
    have h2 := congrArg (evalAt (Heights.mk n)) hc
    simp only [map_sum, map_smul, tangentVec, gaussianState, evalAt_apply] at h2
    simp only [stateVec_apply h0 ε (heightPoly_weight ε _), stateVec_apply h0 ε (heightPoly_one ε),
      smul_eq_mul, one_mul, ← mul_assoc, ← sum_mul] at h2
    have h3 := mul_right_cancel₀ (exp_ne_zero _) h2
    rw [← h3]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [a, heightWeight_mk]
    ring
  intro i
  exact (mul_eq_zero.mp (congrFun h1 i)).resolve_right (ha i)

/-! ### The Fourier coefficients of the periodic Gaussian -/

theorem sum_mul_ofCoords (x : ZMod L × ZMod L → ℝ) (t : Momentum L → ℝ) :
    ∑ p, x p * ofCoords t p =
      ∑ k : Momentum L, (∑ p, hartley (k : ZMod L × ZMod L) p * x p) * t k := by
  simp only [ofCoords, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- **The Fourier coefficients of the Gaussian**: the integral of the Gaussian on the vectors of
sum zero against the character `e^{-i Σ_p n_p x_p}` is the value of the state `Φ_z` at `n`, up to
the factor `Π_{k ≠ 0} (2π²/z_k)^{1/2}`, which does not depend on `n`. These integrals are, up to a
constant, the Fourier coefficients of the sum of the translates of the Gaussian by `2πN`, the
periodic Gaussian state. Source: arXiv:2006.10038v2, lines 180–222. -/
theorem integral_gaussian_mul_character {g h : ZMod L × ZMod L → ℝ} (hg : ∀ k, g (-k) = g k)
    (hh : ∀ k, h (-k) = h k) (h0 : ∀ k ≠ 0, 0 < g k) (ε : ZMod L × ZMod L → ℝ)
    (n : ZMod L × ZMod L → ℤ) :
    ∫ t : Momentum L → ℝ, gaussian g h ε (ofCoords t) * cexp (-I * ∑ p, n p * ofCoords t p) =
      (∏ k : Momentum L, (2 * π ^ 2 / zParam g h k : ℂ) ^ (1 / 2 : ℂ)) *
        gaussianState g h ε (Heights.mk n) := by
  let x : ZMod L × ZMod L → ℝ := fun p ↦ n p + ε p
  let y : Momentum L → ℝ := fun k ↦ ∑ p, hartley (k : ZMod L × ZMod L) p * x p
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz := fun k : Momentum L ↦ zParam_ne_zero (h := h) (h0 k k.property)
  have h1 : ∀ t, gaussian g h ε (ofCoords t) * cexp (-I * ∑ p, n p * ofCoords t p) =
      cexp (-∑ k : Momentum L, zParam g h k / (2 * π) * (t k : ℂ) ^ 2 +
        ∑ k : Momentum L, -I * y k * t k) := fun t ↦ by
    rw [gaussian_ofCoords hg hh, ← Complex.exp_add]
    congr 1
    have h2 := congrArg ((↑) : ℝ → ℂ) (sum_mul_ofCoords x t)
    have h3 : ∑ k : Momentum L, -I * y k * t k = -I * ((∑ p, x p * ofCoords t p : ℝ) : ℂ) := by
      rw [h2, ofReal_sum, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [ofReal_mul, mul_assoc]
    have h4 : -(1 / (2 * π)) * ∑ k : Momentum L, (g k + I * h k) * (t k : ℂ) ^ 2 =
        -∑ k : Momentum L, zParam g h k / (2 * π) * (t k : ℂ) ^ 2 := by
      rw [neg_mul, mul_sum]
      refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
      rw [zParam]
      ring
    rw [h3, h4]
    have h5 : ∑ p, x p * ofCoords t p = ∑ p, n p * ofCoords t p + ∑ p, ε p * ofCoords t p := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun p _ ↦ add_mul _ _ _
    rw [h5]
    push_cast
    ring
  have hb : ∀ k : Momentum L, 0 < (zParam g h k / (2 * π)).re := fun k ↦ by
    have : zParam g h k / (2 * π) = (((2 * π)⁻¹ : ℝ) : ℂ) * zParam g h k := by
      push_cast
      ring
    rw [this, re_ofReal_mul]
    have h2 : (zParam g h k).re = g k := by simp [zParam]
    rw [h2]
    have := h0 k k.property
    positivity
  simp only [h1]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hb, prod_mul_distrib, gaussianState,
    stateVec_apply h0 ε (heightPoly_one ε), one_mul, amp, ← Complex.exp_sum]
  congr 1
  · refine prod_congr rfl fun k _ ↦ ?_
    congr 1
    field_simp
  · congr 1
    have h2 : ∀ k : Momentum L, stateParam g h k * (heightWeight ε k (Heights.mk n) : ℂ) =
        stateParam g h k * (((y k : ℂ) ^ 2 + (y k.neg : ℂ) ^ 2) / 2) := fun k ↦ by
      have h3 := norm_mode_sq x k
      rw [heightWeight_mk]
      have h4 : (fun p ↦ (x p : ℂ)) = fun p ↦ (n p : ℂ) + ε p := by
        funext p
        simp [x]
      rw [← h4, h3]
      simp only [y, Momentum.neg]
      push_cast
      rfl
    rw [sum_congr rfl fun k _ ↦ h2 k]
    have h3 := sum_even (c := fun k ↦ π / 2 * (zParam g h k)⁻¹)
      (fun k ↦ by simp only [zParam, hg, hh]) fun k ↦ (y k : ℂ) ^ 2
    simp only [stateParam]
    rw [h3, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have := hz k
    field_simp
    linear_combination 4 * (y k : ℂ) ^ 2 * I_sq

end CompactQED

end LGT

end
