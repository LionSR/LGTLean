/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDState

/-!
# The energy of the periodic Gaussian states

The periodic Gaussian states of compact QED on the `L × L` torus lie in the domain of the
self-adjoint Hamiltonian in the plaquette variables (`LGT.CompactQED.gaussianElt`), and their energy
is the printed function of the parameters (`LGT.CompactQED.energy_gaussianElt`):

`E = E_C + (e²/4π) Σ_k γ_k s_k - (e²/2) Σ_k γ_k² s_k ⟨|N_k|²⟩
  + (1/e²) Σ_p (1 - e^{-(π/4L²) Σ_{k ≠ 0} 1/γ_k^R} ⟨(-1)^{N_p} cosh(π Σ_k Re(N_k b_k^p))⟩)`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, `varenergy`, lines 295–303.
-/

open Finset Complex LGT.SquareTorus LGT.ConstrainedTheta ManyBody ManyBody.ExpFamily
open scoped Real ComplexConjugate InnerProductSpace lp

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} [NeZero L]

/-! ### The electric energy in the Fourier modes -/

theorem sum_mul_laplacian (f x : ZMod L × ZMod L → ℂ) :
    ∑ v, f v * -laplacian x v = ∑ v, -laplacian f v * x v := by
  have h1 := sum_left fun v ↦ f v * x (v.1 + 1, v.2)
  have h2 := sum_right fun v ↦ f v * x (v.1 - 1, v.2)
  have h3 := sum_down fun v ↦ f v * x (v.1, v.2 + 1)
  have h4 := sum_down fun v ↦ f (v.1, v.2 + 1) * x v
  simp only [sub_add_cancel, add_sub_cancel_right, Prod.mk.eta] at h1 h2 h3 h4
  simp only [laplacian, neg_add, neg_sub, mul_add, mul_sub, add_mul, sub_mul, sum_add_distrib,
    sum_sub_distrib]
  linear_combination h1 + h2 + h3 - h4

theorem mode_neg_laplacian (x : ZMod L × ZMod L → ℂ) (k : ZMod L × ZMod L) :
    SquareTorus.fourier (fun v ↦ -laplacian x v) k = symbol k * SquareTorus.fourier x k := by
  rw [SquareTorus.fourier, sum_mul_laplacian, SquareTorus.fourier, mul_left_comm, mul_sum _ _
      (symbol k : ℂ)]
  refine congrArg _ (sum_congr rfl fun v _ ↦ ?_)
  rw [neg_laplacian_wave, mul_assoc]

/-- The electric energy of a real height function in the Fourier modes. -/
theorem sum_sq_curl_eq (x : ZMod L × ZMod L → ℝ) :
    ∑ e, curl x e ^ 2 =
      ∑ k ∈ univ.erase 0, symbol k * ‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 := by
  have h1 : ∑ e, curl x e ^ 2 = ∑ v, x v * -laplacian x v := by
    simp only [sq]
    rw [sum_curl_mul]
    simp only [rot_curl]
  have h2 : ∀ v, ((-laplacian x v : ℝ) : ℂ) = -laplacian (fun p ↦ (x p : ℂ)) v := fun v ↦ by
    simp only [laplacian]
    push_cast
    ring
  have h3 : ∑ v, -laplacian (fun p ↦ (x p : ℂ)) v = 0 := by
    have := sum_mul_laplacian (fun _ ↦ (1 : ℂ)) fun p ↦ (x p : ℂ)
    simpa [laplacian] using this
  apply ofReal_injective
  rw [h1, ofReal_sum]
  simp only [ofReal_mul, h2]
  rw [← sum_dot_mul_dot _ h3]
  have h4 := sum_mode_mul_mode_neg (c := fun _ ↦ 1) (fun _ ↦ rfl) (fun p ↦ (x p : ℂ))
    fun v ↦ -laplacian (fun p ↦ (x p : ℂ)) v
  simp only [one_mul] at h4
  rw [← h4, ofReal_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mode_neg_laplacian, mode_neg_laplacian, symbol_neg, ofReal_mul, ← mode_mul_mode_neg_ofReal]
  ring

theorem transversalEnergy_eq_sum (ε : ZMod L × ZMod L → ℝ) (q : Heights L ℤ) :
    transversalEnergy ε q =
      ∑ k : Momentum L, symbol (k : ZMod L × ZMod L) * heightWeight ε k q := by
  induction q using QuotientAddGroup.induction_on with
  | H n =>
    have h := sum_sq_curl_eq fun p ↦ (n p : ℝ) + ε p
    rw [← sum_modes] at h
    simp only [ofReal_add, ofReal_intCast] at h
    refine Eq.trans ?_ h
    refine sum_congr rfl fun e _ ↦ congrArg (· ^ 2) ?_
    obtain ⟨v, b⟩ := e
    cases b
    · change ((n v - n (v.1, v.2 - 1) : ℤ) : ℝ) + (ε v - ε (v.1, v.2 - 1)) = n v + ε v - _
      push_cast
      ring
    · change ((n (v.1 - 1, v.2) - n v : ℤ) : ℝ) + (ε (v.1 - 1, v.2) - ε v) = _ - (n v + ε v)
      push_cast
      ring

theorem electricEnergy_eq_sum (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ) (q : Heights L ℤ) :
    (electricEnergy e EC ε q : ℂ) = EC * 1 + ∑ k : Momentum L,
      (e ^ 2 / 2 * symbol (k : ZMod L × ZMod L) : ℂ) * heightWeight ε k q := by
  rw [electricEnergy, transversalEnergy_eq_sum]
  push_cast
  rw [mul_sum, mul_one]
  exact congrArg _ (sum_congr rfl fun k _ ↦ by ring)

theorem heightPoly_electricEnergy (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    HeightPoly ε fun q ↦ (electricEnergy e EC ε q : ℂ) := by
  refine isPolyBounded_ofReal (C := |EC| + ∑ k : Momentum L,
    |e ^ 2 / 2 * symbol (k : ZMod L × ZMod L)|) fun q ↦ ?_
  have h1 : electricEnergy e EC ε q = EC + ∑ k : Momentum L,
      e ^ 2 / 2 * symbol (k : ZMod L × ZMod L) * heightWeight ε k q := by
    rw [electricEnergy, transversalEnergy_eq_sum, mul_sum]
    simp only [mul_assoc]
  have hW := sum_heightWeight_nonneg ε q
  have h2 : ∀ k : Momentum L, |e ^ 2 / 2 * symbol (k : ZMod L × ZMod L) * heightWeight ε k q| ≤
      |e ^ 2 / 2 * symbol (k : ZMod L × ZMod L)| * (1 + ∑ k : Momentum L, heightWeight ε k q) :=
    fun k ↦ by
      rw [abs_mul, abs_of_nonneg (heightWeight_nonneg ε k q)]
      have := single_le_sum (f := fun k : Momentum L ↦ heightWeight ε k q)
        (fun k _ ↦ heightWeight_nonneg ε k q) (mem_univ k)
      exact mul_le_mul_of_nonneg_left (this.trans (by linarith)) (abs_nonneg _)
  rw [h1, add_mul, sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun k _ ↦ h2 k)))
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

/-! ### The magnetic energy -/

omit [NeZero L] in
theorem summable_conj_mul_shift (x : ℓ²(Heights L ℤ, ℂ)) (δ : Heights L ℤ) :
    Summable fun q ↦ conj (x q) * x (q + δ) := by
  have h1 : Summable fun q ↦ ‖x q‖ ^ 2 := by
    have := lp.summable_inner (𝕜 := ℂ) x x
    refine this.norm.congr fun q ↦ ?_
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have h2 : Summable fun q ↦ ‖x (q + δ)‖ ^ 2 := (Equiv.addRight δ).summable_iff.mpr h1
  refine Summable.of_norm_bounded ((h1.add h2).mul_left (1 / 2)) fun q ↦ ?_
  rw [norm_mul, norm_conj]
  linarith [sq_nonneg (‖x q‖ - ‖x (q + δ)‖)]

/-- The magnetic energy of a vector, in terms of its overlaps with its translates. -/
theorem re_inner_magnetic (e : ℝ) (x : ℓ²(Heights L ℤ, ℂ)) :
    (⟪x, extendL2 (heightBasis L) (∑ p, magneticTerm e p) x⟫_ℂ).re =
      (e ^ 2)⁻¹ * ∑ p, (‖x‖ ^ 2 - (∑' q, conj (x q) * x (q + plaquetteStep p)).re) := by
  have h0 : Summable fun q ↦ conj (x q) * x q := by
    simpa using summable_conj_mul_shift x 0
  have hp := fun δ ↦ summable_conj_mul_shift x δ
  have hm : ∀ δ, Summable fun q ↦ conj (x q) * x (q - δ) := fun δ ↦ by
    simpa only [sub_eq_add_neg] using hp (-δ)
  have hconj : ∀ δ, ∑' q, conj (x q) * x (q - δ) = conj (∑' q, conj (x q) * x (q + δ)) :=
    fun δ ↦ by
      rw [conj_tsum, ← (Equiv.addRight δ).tsum_eq]
      refine tsum_congr fun q ↦ ?_
      rw [Equiv.coe_addRight, add_sub_cancel_right, map_mul, Complex.conj_conj, mul_comm]
  have hn : ∑' q, conj (x q) * x q = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := lp.inner_eq_tsum (𝕜 := ℂ) x x
    rw [inner_self_eq_norm_sq_to_K] at h1
    rw [ofReal_pow]
    refine Eq.trans (tsum_congr fun q ↦ ?_) h1.symm
    rw [RCLike.inner_apply, mul_comm]
  have h1 : ⟪x, extendL2 (heightBasis L) (∑ p, magneticTerm e p) x⟫_ℂ =
      (((e ^ 2)⁻¹ : ℝ) : ℂ) * ∑ p, (((‖x‖ ^ 2 : ℝ) : ℂ) - 1 / 2 *
        (conj (∑' q, conj (x q) * x (q + plaquetteStep p)) +
          ∑' q, conj (x q) * x (q + plaquetteStep p))) := by
    have h2 : ∀ p, ((‖x‖ ^ 2 : ℝ) : ℂ) - 1 / 2 *
        (conj (∑' q, conj (x q) * x (q + plaquetteStep p)) +
          ∑' q, conj (x q) * x (q + plaquetteStep p)) =
        ∑' q, (conj (x q) * x q - 1 / 2 * (conj (x q) * x (q - plaquetteStep p) +
          conj (x q) * x (q + plaquetteStep p))) := fun p ↦ by
      rw [h0.tsum_sub (((hm _).add (hp _)).mul_left _), tsum_mul_left, (hm _).tsum_add (hp _),
        hconj, hn]
    rw [lp.inner_eq_tsum, sum_congr rfl fun p _ ↦ h2 p, ← Summable.tsum_finsetSum fun p _ ↦
      h0.sub (((hm _).add (hp _)).mul_left _), ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [RCLike.inner_apply, extendL2_magneticTerm_apply, mul_assoc, sum_mul]
    refine congrArg _ (sum_congr rfl fun p _ ↦ ?_)
    ring
  rw [h1, re_ofReal_mul, re_sum]
  refine congrArg _ (sum_congr rfl fun p _ ↦ ?_)
  rw [sub_re, ofReal_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul,
    add_re, conj_re]
  ring

variable {g h : ZMod L × ZMod L → ℝ}

theorem loopCoeff_singleton (r : ZMod L × ZMod L → ℝ) (p k : ZMod L × ZMod L) :
    loopCoeff r {p} k = 2 * r k * conj (halfMode {p} k) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  simp only [loopCoeff, halfMode, sum_singleton, map_mul, map_div₀, map_one, map_natCast,
    map_ofNat]
  field_simp

theorem norm_halfMode_singleton (p k : ZMod L × ZMod L) :
    ‖halfMode {p} k‖ ^ 2 = 1 / (4 * L ^ 2) := by
  rw [halfMode, sum_singleton, norm_mul, wave, AddChar.norm_apply, mul_one, norm_div, norm_one,
    norm_mul, norm_natCast, Complex.norm_two]
  ring

/-- The exponent of one mode in the overlap of the state with its translate. -/
theorem overlap_exponent (a A b : ℂ) :
    conj a * ((‖A + b‖ ^ 2 : ℝ) : ℂ) + a * ((‖A - b‖ ^ 2 : ℝ) : ℂ) =
      ((2 * a.re * (‖A‖ ^ 2 + ‖b‖ ^ 2) : ℝ) : ℂ) -
        I * ((4 * a.im * (A * conj b).re : ℝ) : ℂ) := by
  simp only [← normSq_eq_norm_sq, normSq_apply]
  apply Complex.ext <;> simp <;> ring

theorem im_stateParam (h0 : ∀ k ≠ 0, 0 < g k) (k : Momentum L) :
    2 * (stateParam g h k).im =
      -(π * ((total g h k)⁻¹ * (h / g) k)) := by
  have hk := h0 k k.property
  have h1 : stateParam g h k = ((π / 2 : ℝ) : ℂ) * (zParam g h k)⁻¹ := by
    rw [stateParam]
    push_cast
    rfl
  have h2 : normSq (zParam g h k) = g k ^ 2 + h k ^ 2 := by
    simp [zParam, normSq_apply]
    ring
  have h3 : (zParam g h k).im = h k := by simp [zParam]
  rw [h1, im_ofReal_mul, inv_im, h2, h3, total, Pi.div_apply]
  have : 0 < g k ^ 2 + h k ^ 2 := by positivity
  field_simp

theorem heightsEquiv_add_plaquetteStep (ε : ZMod L × ZMod L → ℝ) (k : Momentum L)
    (M : Based (0 : ZMod L × ZMod L)) (p : ZMod L × ZMod L) :
    heightWeight ε k (heightsEquiv M + plaquetteStep p) =
      ‖(SquareTorus.fourier (fun q ↦ ((M : ZMod L × ZMod L → ℤ) q : ℂ) - ε q) k - halfMode {p} k) -
        halfMode {p} k‖ ^ 2 := by
  have h0 : heightsEquiv M + plaquetteStep p =
      Heights.mk (-(M : ZMod L × ZMod L → ℤ) + Pi.single p 1) := rfl
  have h1 : SquareTorus.fourier (fun q ↦
      (((-(M : ZMod L × ZMod L → ℤ) + Pi.single p 1 : ZMod L × ZMod L → ℤ) q : ℤ) : ℂ) + ε q) k =
      -(SquareTorus.fourier (fun q ↦ ((M : ZMod L × ZMod L → ℤ) q : ℂ) - ε q) k -
        SquareTorus.fourier (fun q ↦ ((Pi.single p 1 : ZMod L × ZMod L → ℤ) q : ℂ)) k) := by
    simp only [SquareTorus.fourier, ← mul_sub, ← sum_sub_distrib, ← mul_neg, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun q _ ↦ ?_)
    rw [Pi.add_apply, Pi.neg_apply]
    push_cast
    ring
  have h2 : (L : ℂ)⁻¹ * wave (k : ZMod L × ZMod L) p = halfMode {p} k + halfMode {p} k := by
    rw [halfMode, sum_singleton]
    ring
  rw [h0, heightWeight_mk, h1, norm_neg, mode_single, h2, sub_sub]

/-- The exponent of one mode in the overlap of the state with its translate, in the notation of the
source. -/
theorem overlap_mode (h0 : ∀ k ≠ 0, 0 < g k) (p : ZMod L × ZMod L) (k : Momentum L) (A : ℂ) :
    -(conj (stateParam g h k) * ((‖A + halfMode {p} k‖ ^ 2 : ℝ) : ℂ) +
        stateParam g h k * ((‖A - halfMode {p} k‖ ^ 2 : ℝ) : ℂ)) =
      ((-(π / (4 * L ^ 2)) * (g k)⁻¹ + -π * ((‖A‖ ^ 2 -
        1 / 4 * ‖loopCoeff (h / g) {p} (k : ZMod L × ZMod L)‖ ^ 2) / total g h k) : ℝ) : ℂ) +
        -I * ((π * ((total g h k)⁻¹ * (A * loopCoeff (h / g) {p} k).re) : ℝ) : ℂ) := by
  have e1 := two_mul_re_stateParam (h := h) h0 k
  have e2 := im_stateParam (h := h) h0 k
  have e3 := norm_halfMode_singleton p (k : ZMod L × ZMod L)
  have e4 : (A * loopCoeff (h / g) {p} k).re =
      2 * (h / g) k * (A * conj (halfMode {p} (k : ZMod L × ZMod L))).re := by
    rw [loopCoeff_singleton, ← re_ofReal_mul]
    push_cast
    ring_nf
  have e5 : ‖loopCoeff (h / g) {p} (k : ZMod L × ZMod L)‖ ^ 2 =
      (h / g) k ^ 2 / L ^ 2 := by
    rw [loopCoeff_singleton, norm_mul, norm_mul, Complex.norm_two, norm_real, norm_conj, mul_pow,
      mul_pow, e3, Real.norm_eq_abs, sq_abs]
    ring
  have e6 : (g k)⁻¹ = (1 + (h / g) k ^ 2) / total g h k := by
    have hk := h0 k k.property
    have : g k ^ 2 + h k ^ 2 ≠ 0 := by positivity
    rw [total, Pi.div_apply]
    field_simp
  have r1 : 2 * (stateParam g h k).re * (‖A‖ ^ 2 + ‖halfMode {p} (k : ZMod L × ZMod L)‖ ^ 2) =
      -(-(π / (4 * L ^ 2)) * (g k)⁻¹ + -π * ((‖A‖ ^ 2 -
        1 / 4 * ‖loopCoeff (h / g) {p} (k : ZMod L × ZMod L)‖ ^ 2) / total g h k)) := by
    rw [e1, e3, e5, e6]
    ring
  have r2 : 4 * (stateParam g h k).im * (A * conj (halfMode {p} (k : ZMod L × ZMod L))).re =
      -(π * ((total g h k)⁻¹ * (A * loopCoeff (h / g) {p} k).re)) := by
    rw [e4]
    linear_combination 2 * (A * conj (halfMode {p} (k : ZMod L × ZMod L))).re * e2
  rw [overlap_exponent, r1, r2, ofReal_neg, ofReal_neg]
  ring

/-- The sum of the exponents over the modes. -/
theorem overlap_exponents (h0 : ∀ k ≠ 0, 0 < g k) (p : ZMod L × ZMod L)
    (A : ZMod L × ZMod L → ℂ) :
    -(∑ k : Momentum L, conj (stateParam g h k) * ((‖A k + halfMode {p} k‖ ^ 2 : ℝ) : ℂ) +
        ∑ k : Momentum L, stateParam g h k * ((‖A k - halfMode {p} k‖ ^ 2 : ℝ) : ℂ)) =
      ((-(π / (4 * L ^ 2)) * ∑ k ∈ univ.erase 0, (g k)⁻¹ +
        shiftedForm (total g h) (loopCoeff (h / g) {p}) A : ℝ) : ℂ) +
        -I * angle (total g h) (loopCoeff (h / g) {p}) A := by
  rw [← sum_add_distrib, ← sum_neg_distrib, sum_congr rfl fun k _ ↦ overlap_mode h0 p k (A k),
    sum_add_distrib, ← mul_sum, ← ofReal_sum, ← ofReal_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, shiftedForm, angle, ← sum_modes, ← sum_modes, ← sum_modes]

/-- The overlap of the state with its translate, term by term. -/
theorem conj_gaussianState_mul (h0 : ∀ k ≠ 0, 0 < g k) (ε : ZMod L × ZMod L → ℝ)
    (p : ZMod L × ZMod L) (M : Based (0 : ZMod L × ZMod L)) :
    conj (gaussianState g h ε (heightsEquiv M)) *
        gaussianState g h ε (heightsEquiv M + plaquetteStep p) =
      ((shiftFactor g * Real.exp (shiftedForm (total g h) (loopCoeff (h / g) {p}) fun k ↦
          SquareTorus.fourier (fun q ↦ ((M : ZMod L × ZMod L → ℤ) q : ℂ) - ε q) k - halfMode {p} k)
              : ℝ) : ℂ) *
        cexp (-I * angle (total g h) (loopCoeff (h / g) {p}) fun k ↦
          SquareTorus.fourier (fun q ↦ ((M : ZMod L × ZMod L → ℤ) q : ℂ) - ε q) k - halfMode {p} k)
              := by
  have h3 := overlap_exponents (h := h) h0 p fun k ↦
    SquareTorus.fourier (fun q ↦ ((M : ZMod L × ZMod L → ℤ) q : ℂ) - ε q) k - halfMode {p} k
  rw [shiftFactor, ← Real.exp_add, ofReal_exp, ← Complex.exp_add, ← h3, gaussianState,
    stateVec_apply h0 ε (heightPoly_one ε), stateVec_apply h0 ε (heightPoly_one ε),
    one_mul, one_mul, amp, amp, ← Complex.exp_conj, ← Complex.exp_add, map_neg, map_sum, ← neg_add]
  refine congrArg _ (congrArg _ (congrArg₂ _ (sum_congr rfl fun k _ ↦ ?_)
    (sum_congr rfl fun k _ ↦ ?_)))
  · rw [heightWeight_heightsEquiv, dualModeWeight, sub_add_cancel, map_mul, conj_ofReal]
  · rw [heightsEquiv_add_plaquetteStep]

section Energy

variable (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k) (h0 : ∀ k ≠ 0, 0 < g k)
include hg hh h0

/-- **The overlap of the state with its translate** is the printed average of the hyperbolic cosine.
Source: arXiv:2006.10038v2, `maginfinitesum`. -/
theorem re_overlap (ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L) :
    (((∑' q, conj (gaussianState g h ε q) * gaussianState g h ε (q + plaquetteStep p)).re : ℝ) :
      ℂ) = stateNorm g h ε * (shiftFactor g * coshMean g h ε p) := by
  have hγ := total_neg hg hh
  have hp := total_pos (h := h) h0
  have hZ := (tsum_dualWeight_pos hγ hp ε).ne'
  have hs := (heightsEquiv (L := L)).summable_iff.mpr
    (summable_conj_mul_shift (gaussianState g h ε) (plaquetteStep p))
  have h5 : (∑' q, conj (gaussianState g h ε q) *
      gaussianState g h ε (q + plaquetteStep p)).re = ∑' M : Based (0 : ZMod L × ZMod L),
        (conj (gaussianState g h ε (heightsEquiv M)) *
          gaussianState g h ε (heightsEquiv M + plaquetteStep p)).re := by
    rw [← heightsEquiv.tsum_eq]
    exact (Complex.hasSum_re hs.hasSum).tsum_eq.symm
  rw [h5, coshMean, electricMean_signCosh hγ hp (fun k ↦ by simp only [Pi.div_apply, hg, hh]),
    shiftedMean_eq, ← ofReal_mul, ← ofReal_mul, mul_left_comm, stateNorm, mul_div_cancel₀ _ hZ]
  refine congrArg _ (Eq.trans (tsum_congr fun M ↦ ?_) tsum_mul_left)
  rw [conj_gaussianState_mul h0, re_ofReal_mul, mul_assoc,
    show ∀ x : ℝ, (-I * x : ℂ) = ((-x : ℝ) : ℂ) * I from fun x ↦ by push_cast; ring,
    exp_ofReal_mul_I_re, Real.cos_neg]

/-- **The magnetic energy of the state** is the printed one. -/
theorem inner_magnetic_gaussianState (e : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    (((⟪gaussianState g h ε, extendL2 (heightBasis L) (∑ p, magneticTerm e p)
      (gaussianState g h ε)⟫_ℂ).re : ℝ) : ℂ) = stateNorm g h ε * magneticPart e g h ε := by
  have h1 : ∑ p, ((‖gaussianState g h ε‖ ^ 2 - (∑' q, conj (gaussianState g h ε q) *
      gaussianState g h ε (q + plaquetteStep p)).re : ℝ) : ℂ) =
      stateNorm g h ε * ∑ p, (1 - shiftFactor g * coshMean g h ε p) := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [ofReal_sub, re_overlap hg hh h0, norm_gaussianState_sq h0]
    ring
  rw [re_inner_magnetic, ofReal_mul, ofReal_sum, h1, magneticPart]
  push_cast
  ring

/-! ### The state in the domain, and its energy -/

omit hg hh in
/-- The electric Hamiltonian on the state, in terms of the vectors with the squared modes. -/
theorem stateVec_electricEnergy (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    stateVec g h ε (fun q ↦ (electricEnergy e EC ε q : ℂ)) = (EC : ℂ) • gaussianState g h ε +
      ∑ k : Momentum L, (e ^ 2 / 2 * symbol (k : ZMod L × ZMod L) : ℂ) •
        stateVec g h ε fun q ↦ (heightWeight ε k q : ℂ) := by
  refine lp.ext (funext fun q ↦ ?_)
  have h1 : ∀ x : ℓ²(Heights L ℤ, ℂ), x q = evalAt q x := fun _ ↦ rfl
  rw [stateVec_apply h0 ε (heightPoly_electricEnergy e EC ε), electricEnergy_eq_sum, h1]
  simp only [map_add, map_smul, map_sum, gaussianState, evalAt_apply,
    stateVec_apply h0 ε (heightPoly_weight ε _), stateVec_apply h0 ε (heightPoly_one ε),
    smul_eq_mul, add_mul, sum_mul, mul_assoc]

omit hg hh in
theorem gaussianState_mem_domain (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    gaussianState g h ε ∈ (hamiltonianL2 e EC ε).domain :=
  mem_domain_hamiltonianL2 (y := stateVec g h ε fun q ↦ (electricEnergy e EC ε q : ℂ)) fun q ↦ by
    rw [gaussianState, stateVec_apply h0 ε (heightPoly_electricEnergy e EC ε),
      stateVec_apply h0 ε (heightPoly_one ε), one_mul]

/-- The state as an element of the domain of the Hamiltonian. -/
def gaussianElt (e EC : ℝ) (g h ε : ZMod L × ZMod L → ℝ) (h0 : ∀ k ≠ 0, 0 < g k) :
    (hamiltonianL2 e EC ε).domain :=
  ⟨gaussianState g h ε, gaussianState_mem_domain h0 e EC ε⟩

omit hg hh in
theorem hamiltonianL2_gaussianElt (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    hamiltonianL2 e EC ε (gaussianElt e EC g h ε h0) =
      stateVec g h ε (fun q ↦ (electricEnergy e EC ε q : ℂ)) +
        extendL2 (heightBasis L) (∑ p, magneticTerm e p) (gaussianState g h ε) := by
  refine lp.ext (funext fun q ↦ ?_)
  refine (hamiltonianL2_apply e EC ε _ q).trans ?_
  rw [← extendL2_magneticTerm_apply, lp.coeFn_add, Pi.add_apply,
    stateVec_apply h0 ε (heightPoly_electricEnergy e EC ε)]
  change _ * gaussianState g h ε q + _ = _
  rw [gaussianState, stateVec_apply h0 ε (heightPoly_one ε), one_mul]
  rfl

/-- The electric part of the variational energy in the dual averages. -/
theorem electricPart_eq (e : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    electricPart e g h ε = ((∑ k : Momentum L,
      e ^ 2 / 2 * symbol (k : ZMod L × ZMod L) * dualSq (total g h) ε k : ℝ) : ℂ) := by
  rw [electricPart, ofReal_sum, ← sum_modes, ← sum_modes, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := ofReal_ne_zero.mpr (total_pos (h := h) h0 k k.property).ne'
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have e1 : meanSq g h ε k = ((1 / (2 * π * total g h k) -
      1 / total g h k ^ 2 * dualSq (total g h) ε k : ℝ) : ℂ) :=
    electricMean_norm_mode_sq (total_neg hg hh) (total_pos h0) ε k.property
  rw [e1]
  push_cast
  field_simp
  ring

/-- **The energy of the periodic Gaussian state** in the self-adjoint Hamiltonian of compact QED
with static charges is the printed function of the variational parameters. Source:
arXiv:2006.10038v2, `varenergy`, lines 295–303. -/
theorem energy_gaussianElt (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    (energy (hamiltonianL2 e EC ε) (gaussianElt e EC g h ε h0) : ℂ) = varEnergy e EC g h ε := by
  have hZ := ofReal_ne_zero.mpr (stateNorm_pos hg hh h0 ε).ne'
  have h1 : ⟪gaussianState g h ε, stateVec g h ε (fun q ↦ (electricEnergy e EC ε q : ℂ))⟫_ℂ =
      ((stateNorm g h ε * (EC + ∑ k : Momentum L, e ^ 2 / 2 * symbol (k : ZMod L × ZMod L) *
        dualSq (total g h) ε k) : ℝ) : ℂ) := by
    rw [stateVec_electricEnergy h0, inner_add_right, inner_smul_right, inner_sum,
      inner_gaussianState_self h0]
    simp only [inner_smul_right, inner_state_weight hg hh h0]
    push_cast
    rw [mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ ↦ by ring
  rw [energy, hamiltonianL2_gaussianElt]
  change (((⟪gaussianState g h ε, _⟫_ℂ).re / ‖gaussianState g h ε‖ ^ 2 : ℝ) : ℂ) = _
  rw [inner_add_right, add_re, h1, ofReal_re, norm_gaussianState_sq h0, ofReal_div, ofReal_add,
    inner_magnetic_gaussianState hg hh h0, varEnergy, electricPart_eq hg hh h0, div_eq_iff hZ]
  push_cast
  ring

end Energy

end CompactQED

end LGT

end
