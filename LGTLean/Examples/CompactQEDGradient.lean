/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDAverages
import LGTLean.Examples.CompactQEDTorus

/-!
# The gradient of the variational energy of the periodic Gaussian states

The energy of the periodic Gaussian state with the parameters `γ_k = γ_k^R + iγ_k^I` in compact QED
on the `L × L` torus is the printed function of the parameters (`LGT.CompactQED.electricPart`,
`LGT.CompactQED.magneticPart`, `LGT.CompactQED.varEnergy`). Its derivative is computed along every
differentiable curve of the parameters (`LGT.CompactQED.hasDerivAt_varEnergy`), and the partial
derivatives in the common parameter of `k` and `-k` are the printed gradients:

* `LGT.CompactQED.hasDerivAt_electricPart_re`, `LGT.CompactQED.hasDerivAt_electricPart_im`;
* `LGT.CompactQED.hasDerivAt_magneticPart_re`, `LGT.CompactQED.hasDerivAt_magneticPart_im`.

In this file `g`, `h` are the functions `γ^R`, `γ^I` and `e` is the coupling constant. The averages
in the gradients are the ones over the integer vectors of sum zero.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, `varenergy`, lines 295–303, and the
gradients, lines 848–884.
-/

open Finset Complex LGT.SquareTorus
open scoped Real ComplexConjugate

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} [NeZero L]

/-! ### The energy as a function of the parameters -/

/-- The electric energy `(e²/4π) Σ_k γ_k s_k - (e²/2) Σ_k γ_k² s_k ⟨|N_k|²⟩`,
`s_k = 4 - 2 cos(2πk_1/L) - 2 cos(2πk_2/L)`. Source: arXiv:2006.10038v2, `varenergy`. -/
def electricPart (e : ℝ) (g h ε : ZMod L × ZMod L → ℝ) : ℂ :=
  e ^ 2 / (4 * π) * ∑ k ∈ univ.erase 0, (total g h k : ℂ) * symbol k -
    e ^ 2 / 2 * ∑ k ∈ univ.erase 0, total g h k ^ 2 * symbol k * meanSq g h ε k

/-- The factor `e^{-(π/4L²) Σ_{k ≠ 0} 1/γ_k^R}`. Source: arXiv:2006.10038v2, `varenergy`. -/
def shiftFactor (g : ZMod L × ZMod L → ℝ) : ℝ :=
  Real.exp (-(π / (4 * L ^ 2)) * ∑ k ∈ univ.erase 0, (g k)⁻¹)

/-- The average `⟨(-1)^{N_p} cosh(π Σ_k Re(N_k b_k^p))⟩`, `b_k^p = L⁻¹ (γ_k^I/γ_k^R) e^{-ip·k}`.
Source: arXiv:2006.10038v2, `maginfinitesum`. -/
def coshMean (g h ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L) : ℂ :=
  electricMean (total g h) ε (signCosh {p} (loopCoeff (h / g) {p}))

/-- The average `⟨(-1)^{N_p} |N_k|² cosh(π Σ_k' Re(N_k' b_k'^p))⟩`. Source: arXiv:2006.10038v2,
lines 885–887. -/
def coshMeanSq (g h ε : ZMod L × ZMod L → ℝ) (p k : ZMod L × ZMod L) : ℂ :=
  electricMean (total g h) ε fun N ↦ signCosh {p} (loopCoeff (h / g) {p}) N *
    ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)

/-- The average `⟨(-1)^{N_p} Re(N_k e^{-ik·p}) sinh(π Σ_k' Re(N_k' b_k'^p))⟩`. Source:
arXiv:2006.10038v2, lines 893–895. -/
def sinhMean (g h ε : ZMod L × ZMod L → ℝ) (p k : ZMod L × ZMod L) : ℂ :=
  electricMean (total g h) ε fun N ↦ signSinh {p} (loopCoeff (h / g) {p}) N *
    ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * conj (wave k p)).re : ℝ)

/-- The magnetic energy `(1/e²) Σ_p (1 - e^{-(π/4L²) Σ_k 1/γ_k^R} ⟨(-1)^{N_p} cosh(…)⟩)`. Source:
arXiv:2006.10038v2, `varenergy`. -/
def magneticPart (e : ℝ) (g h ε : ZMod L × ZMod L → ℝ) : ℂ :=
  1 / e ^ 2 * ∑ p, (1 - shiftFactor g * coshMean g h ε p)

/-- **The variational energy** of the periodic Gaussian state. Source: arXiv:2006.10038v2,
`varenergy`, lines 295–303. -/
def varEnergy (e EC : ℝ) (g h ε : ZMod L × ZMod L → ℝ) : ℂ :=
  EC + electricPart e g h ε + magneticPart e g h ε

/-! ### The printed gradients -/

/-- The covariance `Σ_k' γ_k'² s_k' (⟨|N_k'|² |N_k|²⟩ - ⟨|N_k'|²⟩ ⟨|N_k|²⟩)`. -/
def symbolCov (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  ∑ k' ∈ univ.erase 0, total g h k' ^ 2 * symbol k' *
    (meanSqMul g h ε k' k - meanSq g h ε k' * meanSq g h ε k)

/-- The derivative of the electric energy in `γ_k^R`. Source: arXiv:2006.10038v2, lines 850–855. -/
def electricGradRe (e : ℝ) (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  e ^ 2 / (4 * π) * mult k * (1 - h k ^ 2 / g k ^ 2) * symbol k -
    e ^ 2 * mult k * (g k - h k ^ 4 / g k ^ 3) * symbol k * meanSq g h ε k +
    e ^ 2 * π / 2 * mult k * (1 - h k ^ 2 / g k ^ 2) * symbolCov g h ε k

/-- The derivative of the electric energy in `γ_k^I`. Source: arXiv:2006.10038v2, lines 856–862. -/
def electricGradIm (e : ℝ) (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  e ^ 2 / (2 * π) * mult k * (h k / g k) * symbol k -
    2 * e ^ 2 * mult k * (h k + h k ^ 3 / g k ^ 2) * symbol k * meanSq g h ε k +
    e ^ 2 * π * mult k * (h k / g k) * symbolCov g h ε k

/-- The derivative of the magnetic energy in `γ_k^R`. Source: arXiv:2006.10038v2, lines 873–878. -/
def magneticGradRe (e : ℝ) (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  π / e ^ 2 * mult k * shiftFactor g * ∑ p,
    (-(1 / (4 * L ^ 2)) * (1 / g k ^ 2) * coshMean g h ε p +
      1 / L * (h k / g k ^ 2) * sinhMean g h ε p k +
      (1 - h k ^ 2 / g k ^ 2) * (coshMeanSq g h ε p k - coshMean g h ε p * meanSq g h ε k))

/-- The derivative of the magnetic energy in `γ_k^I`. Source: arXiv:2006.10038v2, lines 879–884. -/
def magneticGradIm (e : ℝ) (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  π / e ^ 2 * mult k * shiftFactor g * ∑ p,
    (-(1 / L) * (1 / g k) * sinhMean g h ε p k +
      2 * (h k / g k) * (coshMeanSq g h ε p k - coshMean g h ε p * meanSq g h ε k))

/-! ### Derivatives along curves -/

omit [NeZero L] in
theorem mult_ne_zero (k : ZMod L × ZMod L) : mult k ≠ 0 := by
  rw [mult]
  split_ifs <;> norm_num

omit [NeZero L] in
theorem total_neg {g h : ZMod L × ZMod L → ℝ} (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k)
    (k : ZMod L × ZMod L) : total g h (-k) = total g h k := by
  simp only [total, hg, hh]

omit [NeZero L] in
theorem total_pos {g h : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < g k) (k : ZMod L × ZMod L)
    (hk : k ≠ 0) : 0 < total g h k :=
  add_pos_of_pos_of_nonneg (h0 k hk) (div_nonneg (sq_nonneg _) (h0 k hk).le)

variable {g h : ℝ → ZMod L × ZMod L → ℝ} {g' h' : ZMod L × ZMod L → ℝ} {t : ℝ}

omit [NeZero L] in
/-- The derivative `(1 - r²) γ^R' + 2 r γ^I'` of `γ = γ^R + γ^I²/γ^R`. -/
theorem hasDerivAt_total (h0 : ∀ k ≠ 0, 0 < g t k)
    (hdg : ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t)
    (hdh : ∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' k) t) (k : ZMod L × ZMod L) (hk : k ≠ 0) :
    HasDerivAt (fun s ↦ total (g s) (h s) k)
      ((1 - h t k ^ 2 / g t k ^ 2) * g' k + 2 * (h t k / g t k) * h' k) t := by
  have h1 := (h0 k hk).ne'
  refine ((hdg k hk).add (((hdh k hk).fun_pow 2).div (hdg k hk) h1)).congr_deriv ?_
  push_cast
  field_simp
  ring

theorem electric_exchange {K : Type*} (T : Finset K) (A B : ℂ) (c s u M : K → ℂ) (R : K → K → ℂ) :
    A * ∑ k ∈ T, c k * s k - B * ∑ k ∈ T, (2 * u k * c k * s k * M k +
      u k ^ 2 * s k * (-π * ∑ l ∈ T, c l * R k l)) =
      ∑ l ∈ T, c l * (A * s l - 2 * B * u l * s l * M l +
        B * π * ∑ k ∈ T, u k ^ 2 * s k * R k l) := by
  have h : ∑ k ∈ T, u k ^ 2 * s k * (-π * ∑ l ∈ T, c l * R k l) =
      ∑ l ∈ T, c l * (-π * ∑ k ∈ T, u k ^ 2 * s k * R k l) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [sum_add_distrib, h, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- **The derivative of the electric energy** along a curve of parameters. -/
theorem hasDerivAt_electricPart (hg : ∀ k, g t (-k) = g t k) (hh : ∀ k, h t (-k) = h t k)
    (h0 : ∀ k ≠ 0, 0 < g t k) (hdg : ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t)
    (hdh : ∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' k) t) (e : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    HasDerivAt (fun s ↦ electricPart e (g s) (h s) ε)
      (∑ k ∈ univ.erase 0, (g' k * electricGradRe e (g t) (h t) ε k +
        h' k * electricGradIm e (g t) (h t) ε k) / mult k) t := by
  set c : ZMod L × ZMod L → ℝ := fun k ↦
    (1 - h t k ^ 2 / g t k ^ 2) * g' k + 2 * (h t k / g t k) * h' k with hc
  have hT := hasDerivAt_total h0 hdg hdh
  have hTc := fun k (hk : k ∈ univ.erase (0 : ZMod L × ZMod L)) ↦
    (hT k (mem_erase.mp hk).1).ofReal_comp
  have hM := fun k (hk : k ∈ univ.erase (0 : ZMod L × ZMod L)) ↦
    hasDerivAt_electricMean (total_neg hg hh) (total_pos h0) hT ε
      (hasPolyGrowth_norm_mode_sq (mem_erase.mp hk).1)
  have h1 := (HasDerivAt.fun_sum fun k hk ↦ (hTc k hk).mul_const (symbol k : ℂ)).const_mul
    ((e : ℂ) ^ 2 / (4 * π))
  have h2 := (HasDerivAt.fun_sum fun k hk ↦
    (((hTc k hk).fun_pow 2).mul_const (symbol k : ℂ)).fun_mul (hM k hk)).const_mul ((e : ℂ) ^ 2 / 2)
  have h4 := h1.fun_sub h2
  change HasDerivAt (fun s ↦ electricPart e (g s) (h s) ε) _ t at h4
  refine h4.congr_deriv ?_
  have h3 := electric_exchange (univ.erase (0 : ZMod L × ZMod L)) ((e : ℂ) ^ 2 / (4 * π))
    ((e : ℂ) ^ 2 / 2) (fun k ↦ (c k : ℂ)) (fun k ↦ (symbol k : ℂ))
    (fun k ↦ (total (g t) (h t) k : ℂ)) (fun k ↦ meanSq (g t) (h t) ε k)
    fun k l ↦ meanSqMul (g t) (h t) ε k l - meanSq (g t) (h t) ε k * meanSq (g t) (h t) ε l
  refine Eq.trans ?_ (h3.trans (sum_congr rfl fun k hk ↦ ?_))
  · refine congrArg (HSub.hSub _) (congrArg (HMul.hMul _) (sum_congr rfl fun k _ ↦ ?_))
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rfl
  · have hk0 : (g t k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (h0 k (mem_erase.mp hk).1).ne'
    have hm : (mult k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mult_ne_zero k)
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    change (c k : ℂ) * ((e : ℂ) ^ 2 / (4 * π) * symbol k - 2 * ((e : ℂ) ^ 2 / 2) *
      total (g t) (h t) k * symbol k * meanSq (g t) (h t) ε k +
        (e : ℂ) ^ 2 / 2 * π * symbolCov (g t) (h t) ε k) = _
    rw [electricGradRe, electricGradIm, hc, total]
    push_cast
    field_simp
    ring

/-- The derivative of the shift factor along a curve. -/
theorem hasDerivAt_shiftFactor (h0 : ∀ k ≠ 0, 0 < g t k)
    (hdg : ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t) :
    HasDerivAt (fun s ↦ shiftFactor (g s))
      (shiftFactor (g t) * ∑ k ∈ univ.erase 0, g' k * (π / (4 * L ^ 2) * (1 / g t k ^ 2))) t := by
  have h1 := (HasDerivAt.fun_sum fun k (hk : k ∈ univ.erase (0 : ZMod L × ZMod L)) ↦
    (hdg k (mem_erase.mp hk).1).fun_inv (h0 k (mem_erase.mp hk).1).ne').const_mul
      (-(π / (4 * (L : ℝ) ^ 2)))
  refine h1.exp.congr_deriv ?_
  rw [shiftFactor, mul_sum _ _ (-(π / (4 * (L : ℝ) ^ 2)))]
  refine congrArg _ ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

theorem magnetic_exchange {K P : Type*} (T : Finset K) (U : Finset P) (A F : ℂ) (Z : P → ℂ)
    (a c r : K → ℂ) (D X : P → K → ℂ) :
    A * ∑ p ∈ U, -(F * (∑ k ∈ T, a k) * Z p +
        F * (-π * ∑ k ∈ T, c k * D p k + π * ∑ k ∈ T, r k * X p k)) =
      ∑ k ∈ T, A * F * ∑ p ∈ U, (-a k * Z p + π * c k * D p k - π * r k * X p k) := by
  have h : ∀ p ∈ U, -(F * (∑ k ∈ T, a k) * Z p +
        F * (-π * ∑ k ∈ T, c k * D p k + π * ∑ k ∈ T, r k * X p k)) =
      ∑ k ∈ T, F * (-a k * Z p + π * c k * D p k - π * r k * X p k) := fun p _ ↦ by
    simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, neg_mul, sum_neg_distrib, ← sum_mul,
      mul_assoc]
    ring
  rw [sum_congr rfl h, sum_comm, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [← mul_sum, mul_assoc]

/-- The linear form of one plaquette. -/
theorem electricMean_signSinh_mul_loopForm (γ ε : ZMod L × ZMod L → ℝ) (b : ZMod L × ZMod L → ℂ)
    (p k : ZMod L × ZMod L) :
    (electricMean γ ε fun N ↦ signSinh {p} b N * loopForm {p} k N) =
      1 / L * electricMean γ ε fun N ↦ signSinh {p} b N *
        ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * conj (wave k p)).re : ℝ) := by
  have h : ∀ N : ZMod L × ZMod L → ℤ, loopForm {p} k N =
      (L : ℝ)⁻¹ * (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * conj (wave k p)).re := fun N ↦ by
    rw [loopForm, loopCoeff, sum_singleton, Pi.one_apply, ofReal_one, mul_one, mul_left_comm,
      show (L : ℂ)⁻¹ = (((L : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  simp only [h, electricMean]
  rw [← mul_div_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun N ↦ ?_
  push_cast
  ring

/-- **The derivative of the magnetic energy** along a curve of parameters. -/
theorem hasDerivAt_magneticPart (hg : ∀ k, g t (-k) = g t k) (hh : ∀ k, h t (-k) = h t k)
    (h0 : ∀ k ≠ 0, 0 < g t k) (hdg : ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t)
    (hdh : ∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' k) t) (e : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    HasDerivAt (fun s ↦ magneticPart e (g s) (h s) ε)
      (∑ k ∈ univ.erase 0, (g' k * magneticGradRe e (g t) (h t) ε k +
        h' k * magneticGradIm e (g t) (h t) ε k) / mult k) t := by
  set c : ZMod L × ZMod L → ℝ := fun k ↦
    (1 - h t k ^ 2 / g t k ^ 2) * g' k + 2 * (h t k / g t k) * h' k with hc
  set c' : ZMod L × ZMod L → ℝ := fun k ↦ (h' k * g t k - h t k * g' k) / g t k ^ 2 with hc'
  have hT := hasDerivAt_total h0 hdg hdh
  have hR : ∀ k ≠ 0, HasDerivAt (fun s ↦ (h s / g s) k) (c' k) t := fun k hk ↦
    (hdh k hk).fun_div (hdg k hk) (h0 k hk).ne'
  have hC := fun p : ZMod L × ZMod L ↦
    hasDerivAt_electricMean_signCosh (total_neg hg hh) (total_pos h0) hT hR ε {p}
  have hF := (hasDerivAt_shiftFactor h0 hdg).ofReal_comp
  have h1 := (HasDerivAt.fun_sum fun p (_ : p ∈ (univ : Finset (ZMod L × ZMod L))) ↦
    (hF.fun_mul (hC p)).const_sub 1).const_mul (1 / (e : ℂ) ^ 2)
  change HasDerivAt (fun s ↦ magneticPart e (g s) (h s) ε) _ t at h1
  refine h1.congr_deriv ?_
  simp only [electricMean_signSinh_mul_loopForm]
  have h2 := magnetic_exchange (univ.erase (0 : ZMod L × ZMod L)) univ (1 / (e : ℂ) ^ 2)
    (shiftFactor (g t)) (coshMean (g t) (h t) ε)
    (fun k ↦ ((g' k * (π / (4 * L ^ 2) * (1 / g t k ^ 2)) : ℝ) : ℂ)) (fun k ↦ (c k : ℂ))
    (fun k ↦ (c' k : ℂ)) (fun p k ↦ coshMeanSq (g t) (h t) ε p k -
      coshMean (g t) (h t) ε p * meanSq (g t) (h t) ε k)
    fun p k ↦ 1 / L * sinhMean (g t) (h t) ε p k
  refine Eq.trans ?_ (h2.trans (sum_congr rfl fun k hk ↦ ?_))
  · refine congrArg _ (sum_congr rfl fun p _ ↦ ?_)
    rw [ofReal_mul, ofReal_sum]
    rfl
  · have hk0 : (g t k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (h0 k (mem_erase.mp hk).1).ne'
    have hm : (mult k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mult_ne_zero k)
    have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    rw [magneticGradRe, magneticGradIm]
    simp only [mul_sum, sum_div, ← sum_add_distrib, hc, hc']
    refine sum_congr rfl fun p _ ↦ ?_
    push_cast
    field_simp
    ring

/-- **The derivative of the variational energy** along a curve of parameters. -/
theorem hasDerivAt_varEnergy (hg : ∀ k, g t (-k) = g t k) (hh : ∀ k, h t (-k) = h t k)
    (h0 : ∀ k ≠ 0, 0 < g t k) (hdg : ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t)
    (hdh : ∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' k) t) (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    HasDerivAt (fun s ↦ varEnergy e EC (g s) (h s) ε)
      (∑ k ∈ univ.erase 0,
        (g' k * (electricGradRe e (g t) (h t) ε k + magneticGradRe e (g t) (h t) ε k) +
        h' k * (electricGradIm e (g t) (h t) ε k + magneticGradIm e (g t) (h t) ε k)) /
          mult k) t := by
  refine (((hasDerivAt_electricPart hg hh h0 hdg hdh e ε).const_add (EC : ℂ)).fun_add
    (hasDerivAt_magneticPart hg hh h0 hdg hdh e ε)).congr_deriv ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

/-! ### The partial derivatives -/

section Partial

variable {g h : ZMod L × ZMod L → ℝ}

/-- The variation of the common parameter of `k` and `-k`. -/
def bump (k l : ZMod L × ZMod L) : ℝ :=
  if l = k ∨ l = -k then 1 else 0

theorem sum_bump {k : ZMod L × ZMod L} (hk : k ≠ 0) {F : ZMod L × ZMod L → ℂ}
    (hF : F (-k) = F k) : ∑ l ∈ univ.erase 0, bump k l * F l = mult k * F k := by
  have h1 : ∀ l, (bump k l : ℂ) * F l = if l = k ∨ l = -k then F l else 0 := fun l ↦ by
    rw [bump]
    split_ifs <;> simp
  simp only [h1]
  rw [← sum_filter]
  by_cases hkk : k = -k
  · have : (univ.erase (0 : ZMod L × ZMod L)).filter (fun l ↦ l = k ∨ l = -k) = {k} := by
      ext l
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_singleton, ← hkk, or_self]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk, h⟩⟩
    rw [this, sum_singleton, mult, ite_eq_left hkk, ofReal_one, one_mul]
  · have : (univ.erase (0 : ZMod L × ZMod L)).filter (fun l ↦ l = k ∨ l = -k) = {k, -k} := by
      ext l
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rcases h with rfl | rfl
      · exact hk
      · exact neg_ne_zero.mpr hk
    rw [this, sum_pair hkk, hF, mult, ite_eq_right hkk]
    push_cast
    ring

omit [NeZero L] in
theorem mult_neg (k : ZMod L × ZMod L) : mult (-k) = mult k := by
  simp only [mult, neg_neg, eq_comm]

theorem norm_mode_neg (N : ZMod L × ZMod L → ℤ) (k : ZMod L × ZMod L) :
    ‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-k)‖ = ‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ :=
        by
  have h := conj_mode (fun p ↦ (N p : ℝ)) k
  simp only [ofReal_intCast] at h
  rw [← h, norm_conj]

theorem symbol_neg (k : ZMod L × ZMod L) : symbol (-k) = symbol k := by
  have h : ∀ j : ZMod L, Real.cos (2 * Real.pi * (-j).val / L) =
      Real.cos (2 * Real.pi * j.val / L) := fun j ↦ by
    have h1 := stdAddChar_add_neg j
    have h2 := stdAddChar_add_neg (-j)
    rw [neg_neg, add_comm, h1] at h2
    exact (mul_left_cancel₀ two_ne_zero (ofReal_injective h2)).symm
  simp only [symbol, Prod.fst_neg, Prod.snd_neg, h]

variable (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k)
include hg hh

theorem electricGradRe_neg (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) :
    electricGradRe e g h ε (-k) = electricGradRe e g h ε k := by
  simp only [electricGradRe, symbolCov, meanSq, meanSqMul, norm_mode_neg, mult_neg, symbol_neg, hg,
    hh]

theorem electricGradIm_neg (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) :
    electricGradIm e g h ε (-k) = electricGradIm e g h ε k := by
  simp only [electricGradIm, symbolCov, meanSq, meanSqMul, norm_mode_neg, mult_neg, symbol_neg, hg,
    hh]

omit hg hh in
theorem re_mode_mul_wave_neg (N : ZMod L × ZMod L → ℤ) (p k : ZMod L × ZMod L) :
    (SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-k) * conj (wave (-k) p)).re =
      (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * conj (wave k p)).re := by
  have h := conj_mode (fun p ↦ (N p : ℝ)) k
  simp only [ofReal_intCast] at h
  rw [← h, wave_neg_left, ← map_mul, conj_re]

theorem magneticGradRe_neg (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) :
    magneticGradRe e g h ε (-k) = magneticGradRe e g h ε k := by
  simp only [magneticGradRe, sinhMean, coshMeanSq, meanSq, norm_mode_neg, mult_neg,
    re_mode_mul_wave_neg, hg, hh]

theorem magneticGradIm_neg (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) :
    magneticGradIm e g h ε (-k) = magneticGradIm e g h ε k := by
  simp only [magneticGradIm, sinhMean, coshMeanSq, meanSq, norm_mode_neg, mult_neg,
    re_mode_mul_wave_neg, hg, hh]

omit [NeZero L] hg hh in
theorem hasDerivAt_add_mul_bump (f : ZMod L × ZMod L → ℝ) (k l : ZMod L × ZMod L) :
    HasDerivAt (fun s : ℝ ↦ (f + s • bump k) l) (bump k l) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (bump k l)).const_add (f l)

omit hg hh in
theorem sum_bump_mul_div {k : ZMod L × ZMod L} (hk : k ≠ 0) {F : ZMod L × ZMod L → ℂ}
    (hF : F (-k) = F k) : ∑ l ∈ univ.erase 0, bump k l * F l / mult l = F k := by
  have h := sum_bump hk (F := fun l ↦ F l / mult l) (by simp only [hF, mult_neg])
  simp only [mul_div_assoc]
  rw [h, mul_div_cancel₀ _ (ofReal_ne_zero.mpr (mult_ne_zero k))]

variable (h0 : ∀ k ≠ 0, 0 < g k)
include h0

/-- **The derivative of the electric energy in `γ_k^R`** is the printed one; `γ_k = γ_{-k}` is one
variable. Source: arXiv:2006.10038v2, lines 850–855. -/
theorem hasDerivAt_electricPart_re (e : ℝ) (ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L}
    (hk : k ≠ 0) : HasDerivAt (fun s : ℝ ↦ electricPart e (g + s • bump k) h ε)
      (electricGradRe e g h ε k) 0 := by
  have h1 := hasDerivAt_electricPart (g := fun s ↦ g + s • bump k) (h := fun _ ↦ h) (h' := 0)
    (t := 0) (by simpa using hg) hh (by simpa using h0)
    (fun l _ ↦ hasDerivAt_add_mul_bump g k l) (fun l _ ↦ hasDerivAt_const _ _) e ε
  refine h1.congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.zero_apply, ofReal_zero, zero_mul]
  exact sum_bump_mul_div hk (electricGradRe_neg hg hh e ε k)

/-- **The derivative of the electric energy in `γ_k^I`** is the printed one. Source:
arXiv:2006.10038v2, lines 856–862. -/
theorem hasDerivAt_electricPart_im (e : ℝ) (ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L}
    (hk : k ≠ 0) : HasDerivAt (fun s : ℝ ↦ electricPart e g (h + s • bump k) ε)
      (electricGradIm e g h ε k) 0 := by
  have h1 := hasDerivAt_electricPart (h := fun s ↦ h + s • bump k) (g := fun _ ↦ g) (g' := 0)
    (t := 0) hg (by simpa using hh) h0
    (fun l _ ↦ hasDerivAt_const _ _) (fun l _ ↦ hasDerivAt_add_mul_bump h k l) e ε
  refine h1.congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.zero_apply, ofReal_zero, zero_mul, zero_add]
  exact sum_bump_mul_div hk (electricGradIm_neg hg hh e ε k)

/-- **The derivative of the magnetic energy in `γ_k^R`** is the printed one. Source:
arXiv:2006.10038v2, lines 873–878. -/
theorem hasDerivAt_magneticPart_re (e : ℝ) (ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L}
    (hk : k ≠ 0) : HasDerivAt (fun s : ℝ ↦ magneticPart e (g + s • bump k) h ε)
      (magneticGradRe e g h ε k) 0 := by
  have h1 := hasDerivAt_magneticPart (g := fun s ↦ g + s • bump k) (h := fun _ ↦ h) (h' := 0)
    (t := 0) (by simpa using hg) hh (by simpa using h0)
    (fun l _ ↦ hasDerivAt_add_mul_bump g k l) (fun l _ ↦ hasDerivAt_const _ _) e ε
  refine h1.congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.zero_apply, ofReal_zero, zero_mul]
  exact sum_bump_mul_div hk (magneticGradRe_neg hg hh e ε k)

/-- **The derivative of the magnetic energy in `γ_k^I`** is the printed one. Source:
arXiv:2006.10038v2, lines 879–884. -/
theorem hasDerivAt_magneticPart_im (e : ℝ) (ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L}
    (hk : k ≠ 0) : HasDerivAt (fun s : ℝ ↦ magneticPart e g (h + s • bump k) ε)
      (magneticGradIm e g h ε k) 0 := by
  have h1 := hasDerivAt_magneticPart (h := fun s ↦ h + s • bump k) (g := fun _ ↦ g) (g' := 0)
    (t := 0) hg (by simpa using hh) h0
    (fun l _ ↦ hasDerivAt_const _ _) (fun l _ ↦ hasDerivAt_add_mul_bump h k l) e ε
  refine h1.congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.zero_apply, ofReal_zero, zero_mul, zero_add]
  exact sum_bump_mul_div hk (magneticGradIm_neg hg hh e ε k)

end Partial

end CompactQED

end LGT

end
