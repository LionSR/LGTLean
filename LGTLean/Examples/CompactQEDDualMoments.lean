/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDGradient

/-!
# The dual forms of the averages in the gradient of the variational energy

The gradient of the variational energy (`LGTLean/Examples/CompactQEDGradient.lean`) contains two
averages that the source also gives as sums over the integer vectors modulo the constant ones:

* `⟨|N_k|² |N_k'|²⟩`, `k, k'` in the set of the momenta modulo the sign
  (`LGT.CompactQED.electricMean_norm_mode_sq_mul`), here obtained by differentiating the dual form
  of `⟨|N_k|²⟩` in the parameters;
* `⟨(-1)^{N_p} Re(N_k e^{-ik·p}) sinh(π Σ_k' Re(N_k' b_k'^p))⟩`
  (`LGT.CompactQED.electricMean_signSinh`).

Both are the printed ones, the second with `½^p_k = (1/2L) e^{ik·p}`; see
`docs/paper-gaps/bezc20_half_shift_phase.tex`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 864–872 and 892–898.
-/

open Finset Complex LGT.SquareTorus LGT.ConstrainedTheta ManyBody.ExpFamily
open scoped Real ComplexConjugate Topology

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} [NeZero L] {γ : ZMod L × ZMod L → ℝ}

/-- The dual average `⟨|M_k - ε_k|²⟩'`. -/
def dualSq (γ ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℝ :=
  dualMean γ ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2

/-- The dual average `⟨|M_k - ε_k|² |M_k' - ε_k'|²⟩'`. -/
def dualSqMul (γ ε : ZMod L × ZMod L → ℝ) (k k' : ZMod L × ZMod L) : ℝ :=
  dualMean γ ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2 *
    ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k'‖ ^ 2

theorem norm_mode_sub_neg (M : ZMod L × ZMod L → ℤ) (ε : ZMod L × ZMod L → ℝ)
    (k : ZMod L × ZMod L) :
    ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) (-k)‖ = ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) -
        ε p) k‖ := by
  have h := conj_mode (fun p ↦ (M p : ℝ) - ε p) k
  simp only [ofReal_sub, ofReal_intCast] at h
  rw [← h, norm_conj]

/-- **The second moment of two modes in the dual form**: for positive even `γ`, real `ε` and
`k, k' ≠ 0`, with `D_k = ⟨|M_k - ε_k|²⟩'`, `D_{kk'} = ⟨|M_k - ε_k|² |M_k' - ε_k'|²⟩'`,

`⟨|N_k|² |N_k'|²⟩ = 1/(4π² γ_k γ_k') + D_{kk'}/(γ_k² γ_k'²) - D_k'/(2π γ_k'² γ_k)
  - D_k/(2π γ_k² γ_k') + δ_{kk'} (1/m_k) (1/(2π² γ_k²) - 2 D_k/(π γ_k³))`,

where `δ_{kk'}` is one for `k' = ± k`. Source: arXiv:2006.10038v2, lines 865–871. -/
theorem electricMean_norm_mode_sq_mul (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) {k k' : ZMod L × ZMod L} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    electricMean γ ε (fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) *
        ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k'‖ ^ 2 : ℝ) : ℂ)) =
      ((1 / (4 * π ^ 2) * (γ k)⁻¹ * (γ k')⁻¹ +
        1 / γ k ^ 2 * (1 / γ k' ^ 2) * dualSqMul γ ε k k' -
        1 / (2 * π) * (1 / γ k' ^ 2) * (γ k)⁻¹ * dualSq γ ε k' -
        1 / (2 * π) * (1 / γ k ^ 2) * (γ k')⁻¹ * dualSq γ ε k +
        if k = k' ∨ k = -k' then
          1 / mult k * (1 / (2 * π ^ 2) * (1 / γ k ^ 2) - 2 / π * (1 / γ k ^ 3) * dualSq γ ε k)
        else 0 : ℝ) : ℂ) := by
  set γs : ℝ → ZMod L × ZMod L → ℝ := fun s ↦ γ + s • bump k' with hγs
  have hz : γs 0 = γ := by simp [hγs]
  have h0' : ∀ l ≠ 0, 0 < γs 0 l := by rwa [hz]
  have hd : ∀ l ≠ 0, HasDerivAt (fun s ↦ γs s l) (bump k' l) 0 := fun l _ ↦
    hasDerivAt_add_mul_bump γ k' l
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ l ≠ 0, 0 < γs s l := by
    refine Filter.eventually_all.mpr fun l ↦ ?_
    by_cases hl : l = 0
    · exact .of_forall fun s h ↦ absurd hl h
    · exact ((hd l hl).continuousAt.eventually_const_lt (h0' l hl)).mono
        fun s h _ ↦ h
  have hev : ∀ s l, γs s (-l) = γs s l := fun s l ↦ by
    have : bump k' (-l) = bump k' l := by
      simp only [bump, neg_eq_iff_eq_neg, neg_neg, or_comm]
    simp [hγs, hγ, this]
  have hγ' : ∀ l, γs 0 (-l) = γs 0 l := hev 0
  have h1 := hasDerivAt_electricMean hγ' h0' hd ε (hasPolyGrowth_norm_mode_sq hk)
  have h2 := hasDerivAt_dualMean hγ' h0' hd ε
    (f := fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2)
        (dualModeWeight_isPolyBounded ε ⟨k, hk⟩)
  have hk0 := (h0' k hk).ne'
  have h3 := (((hd k hk).const_mul (2 * π)).fun_inv (by positivity)).fun_sub
    ((((hd k hk).fun_pow 2).fun_inv (pow_ne_zero 2 hk0)).fun_mul h2)
  have h4 := h1.unique (h3.ofReal_comp.congr_of_eventuallyEq (hpos.mono fun s hs ↦ by
    have := electricMean_norm_mode_sq (hev s) hs ε hk
    simp only [one_div] at this
    exact this))
  rw [hz] at h4
  have hs : ∀ F : ZMod L × ZMod L → ℂ, F (-k') = F k' →
      ∑ l ∈ univ.erase 0, bump k' l * F l = mult k' * F k' := fun F hF ↦ sum_bump hk' hF
  rw [hs _ (by simp only [norm_mode_neg])] at h4
  have h5 : ∑ l ∈ univ.erase 0, bump k' l / γ l ^ 2 *
      (dualMean γ ε (fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2 *
          ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) l‖ ^ 2) -
        dualMean γ ε (fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2) *
          dualMean γ ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) l‖ ^ 2) =
      mult k' * (1 / γ k' ^ 2 * (dualSqMul γ ε k k' - dualSq γ ε k * dualSq γ ε k')) := by
    have h6 := hs (fun l ↦ ((1 / γ l ^ 2 *
      (dualSqMul γ ε k l - dualSq γ ε k * dualSq γ ε l) : ℝ) : ℂ))
      (by simp only [dualSqMul, dualSq, norm_mode_sub_neg, hγ])
    have h7 := ofReal_injective (by push_cast at h6 ⊢; exact h6 :
      ((∑ l ∈ univ.erase 0, bump k' l * (1 / γ l ^ 2 *
        (dualSqMul γ ε k l - dualSq γ ε k * dualSq γ ε l)) : ℝ) : ℂ) =
      ((mult k' * (1 / γ k' ^ 2 * (dualSqMul γ ε k k' - dualSq γ ε k * dualSq γ ε k')) : ℝ) : ℂ))
    rw [← h7]
    exact sum_congr rfl fun l _ ↦ by rw [dualSqMul, dualSq, dualSq]; ring
  rw [h5, electricMean_norm_mode_sq hγ h0 ε hk, electricMean_norm_mode_sq hγ h0 ε hk'] at h4
  have hm := ofReal_ne_zero.mpr (mult_ne_zero k')
  have hp := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg := ofReal_ne_zero.mpr (h0 k hk).ne'
  have hg' := ofReal_ne_zero.mpr (h0 k' hk').ne'
  have hb : (if k = k' ∨ k = -k' then
      1 / mult k * (1 / (2 * π ^ 2) * (1 / γ k ^ 2) - 2 / π * (1 / γ k ^ 3) * dualSq γ ε k)
        else 0 : ℝ) = bump k' k / mult k' *
      (1 / (2 * π ^ 2) * (1 / γ k ^ 2) - 2 / π * (1 / γ k ^ 3) * dualSq γ ε k) := by
    rw [bump]
    split_ifs with h
    · have : mult k = mult k' := by
        rcases h with rfl | rfl
        · rfl
        · exact mult_neg _
      rw [this]
    · simp
  rw [hb]
  have e1 : (dualMean γ ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2) = dualSq γ
      ε k := rfl
  have e2 : (dualMean γ ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k'‖ ^ 2) = dualSq γ
      ε k' := rfl
  rw [e1, e2] at h4
  generalize electricMean γ ε (fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) *
    ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k'‖ ^ 2 : ℝ) : ℂ)) = X at h4 ⊢
  have h9 : X = ((1 / (2 * π * γ k) - 1 / γ k ^ 2 * dualSq γ ε k : ℝ) : ℂ) *
      ((1 / (2 * π * γ k') - 1 / γ k' ^ 2 * dualSq γ ε k' : ℝ) : ℂ) - 1 / (π * mult k') *
        (-π * (mult k' * (X - ((1 / (2 * π * γ k) - 1 / γ k ^ 2 * dualSq γ ε k : ℝ) : ℂ) *
          ((1 / (2 * π * γ k') - 1 / γ k' ^ 2 * dualSq γ ε k' : ℝ) : ℂ)))) := by
    field_simp
    ring
  rw [h9, h4]
  push_cast
  field_simp
  ring

/-! ### The average with the hyperbolic sine -/

/-- The vector whose pairing with `x` is `γ_k⁻¹ (x_k e^{-ik·p} + x_{-k} e^{ik·p}) / 2`. -/
def probe (γ : ZMod L × ZMod L → ℝ) (p k q : ZMod L × ZMod L) : ℂ :=
  (2 * L * γ k : ℂ)⁻¹ * (wave k q * conj (wave k p) + wave (-k) q * wave k p)

theorem sum_mul_probe (γ : ZMod L × ZMod L → ℝ) (p k : ZMod L × ZMod L)
    (x : ZMod L × ZMod L → ℂ) : ∑ q, x q * probe γ p k q =
      (γ k : ℂ)⁻¹ * ((SquareTorus.fourier x k * conj (wave k p) + SquareTorus.fourier x (-k) * wave
          k p) / 2) := by
  simp only [probe, SquareTorus.fourier, mul_sum, sum_mul, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [mul_inv, mul_inv]
  ring

theorem mode_probe (γ : ZMod L × ZMod L → ℝ) (p k l : ZMod L × ZMod L) :
    SquareTorus.fourier (probe γ p k) l = (2 * γ k : ℂ)⁻¹ *
      ((if l = -k then conj (wave k p) else 0) + if l = k then wave k p else 0) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h1 := sum_wave_mul_conj l (-k)
  have h2 := sum_wave_mul_conj l k
  simp only [wave_neg_left, conj_conj] at h1
  have h3 : SquareTorus.fourier (probe γ p k) l = (L : ℂ)⁻¹ * (2 * L * γ k : ℂ)⁻¹ *
      ((∑ q, wave l q * wave k q) * conj (wave k p) +
        (∑ q, wave l q * conj (wave k q)) * wave k p) := by
    rw [SquareTorus.fourier, sum_mul, sum_mul, ← sum_add_distrib, mul_assoc, mul_sum _ _
        (2 * L * γ k : ℂ)⁻¹]
    refine congrArg _ (sum_congr rfl fun q _ ↦ ?_)
    rw [probe, wave_neg_left]
    ring
  rw [h3, h1, h2]
  split_ifs <;> field_simp <;> ring

theorem sum_probe (γ : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L) {k : ZMod L × ZMod L}
    (hk : k ≠ 0) : ∑ q, probe γ p k q = 0 := by
  have h := mode_probe γ p k 0
  rw [ite_eq_right (Ne.symm (neg_ne_zero.mpr hk)), ite_eq_right (Ne.symm hk), add_zero, mul_zero,
    SquareTorus.fourier] at h
  simpa [NeZero.ne L] using h

/-- The quadratic pairing of an integer vector with the probe. -/
theorem sum_mode_mul_mode_probe (hγ : ∀ k, γ (-k) = γ k) (p : ZMod L × ZMod L)
    {k : ZMod L × ZMod L} (hk : k ≠ 0) (hγk : γ k ≠ 0) (N : ZMod L × ZMod L → ℤ) :
    ∑ l ∈ univ.erase 0, γ l *
      ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) l * SquareTorus.fourier (probe γ p k) (-l) +
        SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-l) * SquareTorus.fourier (probe γ p k) l) / 2) =
      ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * conj (wave k p)).re : ℝ) := by
  have hc := conj_mode (fun p ↦ (N p : ℝ)) k
  simp only [ofReal_intCast] at hc
  have hk' : -k ∈ univ.erase (0 : ZMod L × ZMod L) := mem_erase.mpr ⟨neg_ne_zero.mpr hk, mem_univ _⟩
  have hk0 : k ∈ univ.erase (0 : ZMod L × ZMod L) := mem_erase.mpr ⟨hk, mem_univ _⟩
  have hg : (γ k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγk
  set n := SquareTorus.fourier fun p ↦ (N p : ℂ)
  have h1 : ∀ l, (γ l : ℂ) * ((n l * SquareTorus.fourier (probe γ p k) (-l) + n (-l) *
      SquareTorus.fourier (probe γ p k) l) / 2) =
      (if l = k then (n k * conj (wave k p) + n (-k) * wave k p) / 4 else 0) +
        if l = -k then (n k * conj (wave k p) + n (-k) * wave k p) / 4 else 0 := fun l ↦ by
    rw [mode_probe, mode_probe]
    simp only [neg_inj, show -l = k ↔ l = -k from neg_eq_iff_eq_neg]
    by_cases h2 : l = k
    · subst h2
      by_cases h3 : l = -l
      · have hw : conj (wave l p) = wave l p := by rw [← wave_neg_left, ← h3]
        simp only [hw, ← h3, ↓reduceIte]
        field_simp
        ring
      · simp only [eq_self, h3, ↓reduceIte]
        field_simp
        ring
    · by_cases h3 : l = -k
      · subst h3
        simp only [h2, ite_false, ite_true, neg_neg, hγ]
        field_simp
        ring
      · simp [h2, h3]
  rw [sum_congr rfl fun l _ ↦ h1 l, sum_add_distrib, sum_ite_eq' _ k, sum_ite_eq' _ (-k),
    ite_eq_left hk0, ite_eq_left hk', re_eq_add_conj, map_mul, hc, conj_conj]
  ring

/-- **The average with the hyperbolic sine in the dual form**: with `A_k = M_k - ε_k - ½^p_k`,
`θ = π Σ_k γ_k⁻¹ Re(A_k b_k)`, `b_k = L⁻¹ r_k e^{-ik·p}` and the shifted weight,

`⟨(-1)^{N_p} Re(N_k e^{-ik·p}) sinh(π Σ_k' Re(N_k' b_k'))⟩ = -γ_k⁻¹ ⟨sin θ Re(A_k e^{-ik·p})⟩'
  + (1/2L) (r_k/γ_k) ⟨(-1)^{N_p} cosh(π Σ_k' Re(N_k' b_k'))⟩`,

for positive even `γ` and even `r`. For `r = γ^I/γ^R`, `γ = γ^R + γ^I²/γ^R` the last coefficient is
`(1/2L) γ^I/(γ^R² + γ^I²)`. Source: arXiv:2006.10038v2, lines 892–898, with the corrected `½^p`. -/
theorem electricMean_signSinh {r : ZMod L × ZMod L → ℝ} (hγ : ∀ k, γ (-k) = γ k)
    (h0 : ∀ k ≠ 0, 0 < γ k) (hr : ∀ k, r (-k) = r k) (ε : ZMod L × ZMod L → ℝ)
    (p : ZMod L × ZMod L) {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    electricMean γ ε (fun N ↦ signSinh {p} (loopCoeff r {p}) N *
        ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * conj (wave k p)).re : ℝ)) =
      ((-(γ k)⁻¹ * shiftedMean γ ε (halfMode {p}) (loopCoeff r {p}) fun A ↦
        Real.sin (angle γ (loopCoeff r {p}) A) * (A k * conj (wave k p)).re : ℝ) : ℂ) +
      1 / (2 * L) * (r k / γ k) * electricMean γ ε (signCosh {p} (loopCoeff r {p})) := by
  obtain ⟨c, hc, h⟩ := exists_sums hγ h0
  have h1 := (h fun p ↦ (ε p : ℂ)).1
  simp only [high_ofReal hγ, low_ofReal hγ] at h1
  have hc' := ofReal_ne_zero.mpr hc.ne'
  have hgk := (h0 k hk).ne'
  obtain ⟨a1, a2⟩ := (h (complexShift r ε {p} 1)).2.2 (probe γ p k) (sum_probe γ p hk)
  obtain ⟨b1, b2⟩ := (h (complexShift r ε {p} (-1))).2.2 (probe γ p k) (sum_probe γ p hk)
  simp only [sum_mode_mul_mode_probe hγ p hk hgk] at a1 b1
  have e1 : ∀ N : ZMod L × ZMod L → ℤ, weight γ ε N * (signSinh {p} (loopCoeff r {p}) N *
      ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * conj (wave k p)).re : ℝ)) =
      (high (frame L) (coeff γ) (complexShift r ε {p} (-1)) N *
        ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * conj (wave k p)).re : ℝ) -
      high (frame L) (coeff γ) (complexShift r ε {p} 1) N *
        ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * conj (wave k p)).re : ℝ)) / 2 := fun N ↦ by
    rw [high_complexShift hγ, high_complexShift hγ, signSinh, ofReal_sinh, Complex.sinh]
    ring_nf
  have e2 : ∀ (σ : ℂ) (M : ZMod L × ZMod L → ℤ),
      ∑ q, ((M q : ℂ) - complexShift r ε {p} σ q) * probe γ p k q = (γ k : ℂ)⁻¹ *
        ((((SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode {p} k) * conj (wave k p)).re
            : ℝ) -
          σ * I * (r k / (2 * L))) := fun σ M ↦ by
    set A := SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode {p} k with hA
    have h2 : ∀ l, SquareTorus.fourier (fun q ↦ (M q : ℂ) - complexShift r ε {p} σ q) l =
        SquareTorus.fourier (fun q ↦ (((M q : ℝ) - ε q - half {p} q : ℝ) : ℂ)) l -
          σ * (I / 2) * SquareTorus.fourier (fun q ↦ (shift r {p} q : ℂ)) l := fun l ↦ by
      simp only [SquareTorus.fourier, complexShift, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun q _ ↦ ?_
      push_cast
      ring
    have h3 : SquareTorus.fourier (fun q ↦ (((M q : ℝ) - ε q - half {p} q : ℝ) : ℂ)) k = A := by
      rw [hA, ← mode_half, ← mode_sub]
      push_cast
      rfl
    have h4 : loopCoeff r {p} k = (L : ℂ)⁻¹ * r k * conj (wave k p) := by
      rw [loopCoeff, sum_singleton]
    have h5 : wave k p * conj (wave k p) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, wave, AddChar.norm_apply]
      norm_num
    rw [sum_mul_probe, h2, h2, ← conj_mode, h3, mode_shift hr _ hk,
      mode_shift hr _ (neg_ne_zero.mpr hk), loopCoeff_neg hr, conj_conj, h4, re_eq_add_conj]
    simp only [map_mul, conj_conj, map_inv₀, map_natCast, conj_ofReal]
    linear_combination (-(γ k : ℂ)⁻¹ * σ * I / 2 * (L : ℂ)⁻¹ * r k) * h5
  simp only [e2] at a1 a2 b1 b2
  let A : (ZMod L × ZMod L → ℤ) → ZMod L × ZMod L → ℂ := fun M k ↦
    SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode {p} k
  let E : (ZMod L × ZMod L → ℤ) → ℝ := fun M ↦ Real.exp (shiftedForm γ (loopCoeff r {p}) (A M))
  let θ : (ZMod L × ZMod L → ℤ) → ℝ := fun M ↦ angle γ (loopCoeff r {p}) (A M)
  let Fs : Based (0 : ZMod L × ZMod L) → ℂ := fun M ↦
    ((E M * (Real.sin (θ M) * (A M k * conj (wave k p)).re) : ℝ) : ℂ)
  let Fc : Based (0 : ZMod L × ZMod L) → ℂ := fun M ↦ ((E M * Real.cos (θ M) : ℝ) : ℂ)
  have l1 : ∀ M, low (frame L) (coeff γ) (complexShift r ε {p} 1) M =
      E M * (Real.cos (θ M) + Real.sin (θ M) * I) := fun M ↦ by
    rw [low_complexShift hγ hr ε {p} (one_pow 2), one_mul, mul_comm I, exp_mul_I, ofReal_cos,
      ofReal_sin]
  have l2 : ∀ M, low (frame L) (coeff γ) (complexShift r ε {p} (-1)) M =
      E M * (Real.cos (θ M) - Real.sin (θ M) * I) := fun M ↦ by
    rw [low_complexShift hγ hr ε {p} (by norm_num)]
    congr 1
    change cexp (-1 * I * (θ M : ℂ)) = _
    rw [show (-1 * I * (θ M : ℂ)) = ((-θ M : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have ht := fun σ : ℂ ↦ summable_low (isFrame_hartley (L := L)) (γ := coeff γ)
    (fun k ↦ h0 _ k.property) (complexShift r ε {p} σ) 0
  have sc : Summable Fc := (((ht 1).add (ht (-1))).div_const 2).congr fun M ↦ by
    change (low (frame L) (coeff γ) (complexShift r ε {p} 1) M +
      low (frame L) (coeff γ) (complexShift r ε {p} (-1)) M) / 2 = _
    rw [l1, l2]
    simp only [Fc, ofReal_mul]
    ring
  have hg : (γ k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hgk
  have hG : ∀ M : Based (0 : ZMod L × ZMod L), -I / 2 *
      (low (frame L) (coeff γ) (complexShift r ε {p} (-1)) M * ((γ k : ℂ)⁻¹ *
        (((A M k * conj (wave k p)).re : ℝ) - (-1) * I * (r k / (2 * L)))) -
      low (frame L) (coeff γ) (complexShift r ε {p} 1) M * ((γ k : ℂ)⁻¹ *
        (((A M k * conj (wave k p)).re : ℝ) - 1 * I * (r k / (2 * L))))) =
      -(γ k : ℂ)⁻¹ * Fs M + 1 / (2 * L) * (r k / γ k) * Fc M := fun M ↦ by
    rw [l1, l2]
    simp only [Fs, Fc, ofReal_mul]
    generalize (E M : ℂ) = e
    generalize (Real.sin (θ M) : ℂ) = y
    generalize (Real.cos (θ M) : ℂ) = x
    generalize ((A M k * conj (wave k p)).re : ℂ) = z
    have hI : I ^ 2 = -1 := I_sq
    ring_nf
    simp only [hI]
    ring
  have sG := ((b2.sub a2).mul_left (-I / 2)).congr hG
  have ss : Summable Fs := ((sc.mul_left (1 / (2 * L) * (r k / γ k) : ℂ)).sub sG).mul_left
    (γ k : ℂ) |>.congr fun M ↦ by field_simp; ring
  have e3 := (tsum_congr hG).trans ((ss.mul_left _).tsum_add (sc.mul_left _))
  rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, b2.tsum_sub a2] at e3
  have hZ := ofReal_ne_zero.mpr (tsum_dualWeight_pos hγ h0 ε).ne'
  rw [electricMean_signCosh hγ h0 hr, electricMean, shiftedMean_eq, shiftedMean_eq]
  simp only [e1]
  rw [tsum_div_const, b1.summable.tsum_sub a1.summable, a1.tsum_eq, b1.tsum_eq, h1]
  have e4 : ∑' M, Fs M = ((∑' M : Based (0 : ZMod L × ZMod L),
      E M * (Real.sin (θ M) * (A M k * conj (wave k p)).re) : ℝ) : ℂ) := (ofReal_tsum _).symm
  have e5 : ∑' M, Fc M = ((∑' M : Based (0 : ZMod L × ZMod L), E M * Real.cos (θ M) : ℝ) : ℂ) :=
    (ofReal_tsum _).symm
  rw [e4, e5] at e3
  have alg : ∀ {X Y Z c x y κ g : ℂ}, c ≠ 0 → Z ≠ 0 → -I / 2 * (Y - X) = -g * x + κ * y →
      (-I * (c * Y) - -I * (c * X)) / 2 / (c * Z) = -g * (x / Z) + κ * (y / Z) := by
    intro X Y Z c x y κ g hc hZ h
    have h2 : (-I * (c * Y) - -I * (c * X)) / 2 / (c * Z) = -I / 2 * (Y - X) / Z := by
      field_simp
      ring
    rw [h2, h]
    ring
  have e6 := alg hc' hZ e3
  rw [← ofReal_tsum, ofReal_mul, ofReal_div, ofReal_div, ofReal_neg, ofReal_inv]
  exact e6

end CompactQED

end LGT

end
