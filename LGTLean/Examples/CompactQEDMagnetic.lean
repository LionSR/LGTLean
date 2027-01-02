/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDGaussian

/-!
# The magnetic sums of the periodic Gaussian states of compact QED

The magnetic energy and the Wilson loops of the complex periodic Gaussian states on the `L × L`
torus are averages of `Π_{p ∈ C} (-1)^{N_p} cosh(π Σ_k Re(N_k b_k))` over the integer vectors `N` of
sum zero. The factor `(-1)^{N_p}` shifts `ε` by `½` at `p`, and the hyperbolic cosine shifts it by
an imaginary vector. Poisson summation then gives the second form of the average, for every set `C`
of plaquettes (`LGT.CompactQED.electricMean_signCosh`), and of the average with an additional factor
`|N_k|²` (`LGT.CompactQED.electricMean_signCosh_mul_norm_mode_sq`).

**Local fix (sign of the phase):** the modes of the half shift (`LGT.CompactQED.halfMode`, used in
`LGT.CompactQED.electricMean_signCosh` and `LGT.CompactQED.electricMean_signCosh_mul_norm_mode_sq`)
are `(1/2L) e^{+ip·k}`; the source (arXiv:2006.10038v2, lines 315, 811 and 842) has `e^{-ip·k}`.
For real parameters the printed form at `p` is the average at `-p`
(`LGT.CompactQED.shiftedMean_printedHalfMode`), so that the magnetic energy is not affected
(`LGT.CompactQED.sum_shiftedMean_printedHalfMode`). See
`docs/paper-gaps/bezc20_half_shift_phase.tex`.

**Local fix (missing term):** in `LGT.CompactQED.electricMean_signCosh_mul_norm_mode_sq`, the
source (arXiv:2006.10038v2, lines 888–891) omits the term `1/(2πγ_k) ⟨Π (-1)^{N_p} cosh(…)⟩`.
The printed form holds only if this average vanishes
(`LGT.CompactQED.electricMean_signCosh_mul_eq_printed_iff`), and it is false for all real parameters
(`LGT.CompactQED.electricMean_sign_mul_ne_printed`). See
`docs/paper-gaps/bezc20_magnetic_second_moment.tex`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 304–315,
833–842 and 885–891.
-/

open Complex Finset
open scoped Real ComplexConjugate

noncomputable section

namespace LGT

namespace CompactQED

open SquareTorus ConstrainedTheta

variable {L : ℕ} [NeZero L] {γ r : ZMod L × ZMod L → ℝ}

/-- The coefficients `b_k^C = L⁻¹ r_k Σ_{p ∈ C} e^{-ik·p}` of a set `C` of plaquettes, with
`r_k = γ_k^I / γ_k^R`. Source: arXiv:2006.10038v2, line 304, and line 833 for a set. -/
def loopCoeff (r : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L)) (k : ZMod L × ZMod L) : ℂ :=
  (L : ℂ)⁻¹ * r k * ∑ p ∈ C, conj (wave k p)

/-- The modes `½^C_k = (1/2L) Σ_{p ∈ C} e^{ik·p}` of the vector equal to `½` on `C`.
Source: arXiv:2006.10038v2, lines 315, 811 and 842. -/
def halfMode (C : Finset (ZMod L × ZMod L)) (k : ZMod L × ZMod L) : ℂ :=
  1 / (2 * L) * ∑ p ∈ C, wave k p

/-- The vector equal to `½` on `C`. -/
def half (C : Finset (ZMod L × ZMod L)) (p : ZMod L × ZMod L) : ℝ :=
  if p ∈ C then 1 / 2 else 0

theorem mode_half (C : Finset (ZMod L × ZMod L)) (k : ZMod L × ZMod L) :
    SquareTorus.fourier (fun p ↦ (half C p : ℂ)) k = halfMode C k := by
  simp only [SquareTorus.fourier, halfMode, half, apply_ite ofReal, ofReal_zero, mul_ite, mul_zero,
      sum_ite_mem,
    univ_inter, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  push_cast
  ring

/-- The average over the integer vectors modulo the constant ones with the shifted weight
`e^{-π Σ_k (|A_k|² - ¼|b_k|²) / γ_k}`, `A_k = M_k - ε_k - h_k`, normalized by the sum without the
shift. Source: arXiv:2006.10038v2, `maginfinitesum`, line 312, where `h` is `½^p`. -/
def shiftedMean (γ ε : ZMod L × ZMod L → ℝ) (h b : ZMod L × ZMod L → ℂ)
    (f : (ZMod L × ZMod L → ℂ) → ℝ) : ℝ :=
  (∑' M : Based (0 : ZMod L × ZMod L), Real.exp (-π * ∑ k ∈ univ.erase 0,
      (‖SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k - h k‖ ^ 2 -
        1 / 4 * ‖b k‖ ^ 2) / γ k) *
      f fun k ↦ SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k - h k) /
    ∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ ε M

/-- The angle `π Σ_k γ_k⁻¹ Re(A_k b_k)`. -/
def angle (γ : ZMod L × ZMod L → ℝ) (b A : ZMod L × ZMod L → ℂ) : ℝ :=
  π * ∑ k ∈ univ.erase 0, (γ k)⁻¹ * (A k * b k).re

/-- The sign and the hyperbolic cosine `Π_{p ∈ C} (-1)^{N_p} cosh(π Σ_k Re(N_k b_k))`. Source:
arXiv:2006.10038v2, line 836. -/
def signCosh (C : Finset (ZMod L × ZMod L)) (b : ZMod L × ZMod L → ℂ)
    (N : ZMod L × ZMod L → ℤ) : ℂ :=
  (∏ p ∈ C, (-1 : ℂ) ^ N p) *
    Real.cosh (π * ∑ k ∈ univ.erase 0, (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * b k).re)

/-! ### The complex shift -/

/-- The real vector with the modes `conj b_k`. -/
def shift (r : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L)) (q : ZMod L × ZMod L) : ℝ :=
  (L : ℝ)⁻¹ * ∑ k ∈ univ.erase 0, (wave k q * loopCoeff r C k).re

/-- The pairing of a real vector with the shift. -/
theorem sum_mul_shift (C : Finset (ZMod L × ZMod L)) (x : ZMod L × ZMod L → ℝ) :
    ∑ q, x q * shift r C q =
      ∑ k ∈ univ.erase 0, (SquareTorus.fourier (fun p ↦ (x p : ℂ)) k * loopCoeff r C k).re := by
  simp only [shift, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [SquareTorus.fourier, mul_assoc, sum_mul, mul_sum, re_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [show (L : ℂ)⁻¹ * (wave k q * x q * loopCoeff r C k) =
    (((L : ℝ)⁻¹ * x q : ℝ) : ℂ) * (wave k q * loopCoeff r C k) by push_cast; ring, re_ofReal_mul]
  ring

theorem loopCoeff_neg (hr : ∀ k, r (-k) = r k) (C : Finset (ZMod L × ZMod L))
    (k : ZMod L × ZMod L) : loopCoeff r C (-k) = conj (loopCoeff r C k) := by
  simp only [loopCoeff, hr, map_mul, map_inv₀, map_natCast, conj_ofReal, map_sum, wave_neg_left]

theorem mode_shift (hr : ∀ k, r (-k) = r k) (C : Finset (ZMod L × ZMod L)) {k : ZMod L × ZMod L}
    (hk : k ≠ 0) : SquareTorus.fourier (fun p ↦ (shift r C p : ℂ)) k = conj (loopCoeff r C k) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h1 : ∀ q, wave k q * (shift r C q : ℂ) = (L : ℂ)⁻¹ * ∑ l ∈ univ.erase 0,
      (wave k q * conj (wave (-l) q) * loopCoeff r C l +
        wave k q * conj (wave l q) * loopCoeff r C (-l)) / 2 := fun q ↦ by
    rw [shift]
    push_cast
    rw [mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun l _ ↦ ?_
    rw [re_eq_add_conj, loopCoeff_neg hr, wave_neg_left, conj_conj, map_mul]
    ring
  have h2 : ∑ l ∈ univ.erase 0, (if k = -l then (L : ℂ) ^ 2 else 0) * loopCoeff r C l =
      (L : ℂ) ^ 2 * loopCoeff r C (-k) := by
    rw [sum_eq_single (-k)]
    · simp
    · intro l _ hl
      rw [ite_eq_right fun h ↦ hl (by rw [h, neg_neg]), zero_mul]
    · simp [hk]
  have h3 : ∑ l ∈ univ.erase 0, (if k = l then (L : ℂ) ^ 2 else 0) * loopCoeff r C (-l) =
      (L : ℂ) ^ 2 * loopCoeff r C (-k) := by
    rw [sum_eq_single k]
    · simp
    · intro l _ hl
      rw [ite_eq_right fun h ↦ hl h.symm, zero_mul]
    · simp [hk]
  simp only [SquareTorus.fourier, h1, ← mul_sum]
  rw [sum_comm]
  simp only [← sum_div, sum_add_distrib, ← sum_mul, sum_wave_mul_conj, h2, h3]
  rw [loopCoeff_neg hr]
  field_simp
  ring

omit [NeZero L] in
/-- The first sum for a sum of two vectors. -/
theorem high_add {P J : Type*} [Fintype P] [Fintype J] (v : J → P → ℝ) (γ : J → ℝ) (ε δ : P → ℂ)
    (N : P → ℤ) : high v γ (fun p ↦ ε p + δ p) N =
      high v γ ε N * cexp (2 * π * I * ∑ p, δ p * N p) := by
  rw [high, high, ← Complex.exp_add]
  simp only [add_mul, sum_add_distrib]
  ring_nf

/-- The complex vector `ε + ½ 1_C + (iσ/2) β` with `β` the vector of the modes `conj b_k`. -/
def complexShift (r ε : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L)) (σ : ℂ)
    (p : ZMod L × ZMod L) : ℂ :=
  ε p + (half C p + σ * (I / 2) * shift r C p)

theorem high_complexShift (hγ : ∀ k, γ (-k) = γ k) (ε : ZMod L × ZMod L → ℝ)
    (C : Finset (ZMod L × ZMod L)) (σ : ℂ) (N : ZMod L × ZMod L → ℤ) :
    high (frame L) (coeff γ) (complexShift r ε C σ) N = weight γ ε N * ((∏ p ∈ C, (-1 : ℂ) ^ N p) *
      cexp (-σ * ((π * ∑ k ∈ univ.erase 0,
        (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * loopCoeff r C k).re : ℝ) : ℂ))) := by
  have h := sum_mul_shift (r := r) C fun p ↦ (N p : ℝ)
  simp only [ofReal_intCast] at h
  have h1 : ∏ p ∈ C, (-1 : ℂ) ^ N p = cexp (2 * π * I * ∑ p, (half C p : ℂ) * N p) := by
    have h2 : ∑ p, (half C p : ℂ) * N p = ∑ p ∈ C, (N p : ℂ) / 2 := by
      simp only [half, apply_ite ofReal, ofReal_zero, ite_mul, zero_mul, sum_ite_mem, univ_inter]
      exact sum_congr rfl fun p _ ↦ by push_cast; ring
    rw [h2, mul_sum, Complex.exp_sum]
    refine prod_congr rfl fun p _ ↦ ?_
    rw [← exp_pi_mul_I, ← Complex.exp_intCast_mul]
    congr 1
    ring
  rw [show complexShift r ε C σ = fun p ↦ (ε p : ℂ) +
    ((half C p : ℂ) + σ * (I / 2) * shift r C p) from rfl, high_add, high_ofReal hγ, ← h, h1,
    ← Complex.exp_add]
  congr 2
  have h3 : ∑ p, ((half C p : ℂ) + σ * (I / 2) * shift r C p) * N p =
      ∑ p, (half C p : ℂ) * N p + σ * (I / 2) * ∑ p, (N p : ℂ) * shift r C p := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by ring
  rw [h3]
  push_cast
  linear_combination (π * σ * ∑ p, (N p : ℂ) * shift r C p) * I_sq

/-- The exponent of the shifted dual weight. -/
def shiftedForm (γ : ZMod L × ZMod L → ℝ) (b A : ZMod L × ZMod L → ℂ) : ℝ :=
  -π * ∑ k ∈ univ.erase 0, (‖A k‖ ^ 2 - 1 / 4 * ‖b k‖ ^ 2) / γ k

theorem modes_complexShift (hr : ∀ k, r (-k) = r k) (ε : ZMod L × ZMod L → ℝ)
    (C : Finset (ZMod L × ZMod L)) {σ : ℂ} (hσ : σ ^ 2 = 1) (M : ZMod L × ZMod L → ℤ)
    {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    SquareTorus.fourier (fun p ↦ (M p : ℂ) - complexShift r ε C σ p) k *
        SquareTorus.fourier (fun p ↦ (M p : ℂ) - complexShift r ε C σ p) (-k) =
      ((‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k‖ ^ 2 -
        1 / 4 * ‖loopCoeff r C k‖ ^ 2 : ℝ) : ℂ) -
      σ * I * (((SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k) * loopCoeff r C
          k).re : ℝ) := by
  set A := SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k with hA
  have h1 : ∀ l, SquareTorus.fourier (fun p ↦ (M p : ℂ) - complexShift r ε C σ p) l =
      SquareTorus.fourier (fun p ↦ (((M p : ℝ) - ε p - half C p : ℝ) : ℂ)) l -
        σ * (I / 2) * SquareTorus.fourier (fun p ↦ (shift r C p : ℂ)) l := fun l ↦ by
    simp only [SquareTorus.fourier, complexShift, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    push_cast
    ring
  have h2 : SquareTorus.fourier (fun p ↦ (((M p : ℝ) - ε p - half C p : ℝ) : ℂ)) k = A := by
    rw [hA, ← mode_half, ← mode_sub]
    push_cast
    rfl
  rw [h1, h1, ← conj_mode, h2, mode_shift hr C hk, mode_shift hr C (neg_ne_zero.mpr hk),
    loopCoeff_neg hr, conj_conj]
  have h3 := mul_conj A
  have h4 := mul_conj (loopCoeff r C k)
  rw [normSq_eq_norm_sq] at h3 h4
  have h5 := re_eq_add_conj (A * loopCoeff r C k)
  rw [map_mul] at h5
  rw [h5]
  push_cast at h3 h4 ⊢
  rw [← h3, ← h4]
  linear_combination (I ^ 2 / 4 * loopCoeff r C k * conj (loopCoeff r C k)) * hσ +
    (1 / 4 * loopCoeff r C k * conj (loopCoeff r C k)) * I_sq

theorem low_complexShift (hγ : ∀ k, γ (-k) = γ k) (hr : ∀ k, r (-k) = r k)
    (ε : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L)) {σ : ℂ} (hσ : σ ^ 2 = 1)
    (M : ZMod L × ZMod L → ℤ) :
    low (frame L) (coeff γ) (complexShift r ε C σ) M =
      Real.exp (shiftedForm γ (loopCoeff r C)
        fun k ↦ SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k) *
      cexp (σ * I * (angle γ (loopCoeff r C)
        fun k ↦ SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k)) := by
  rw [low_eq hγ, ofReal_exp, ← Complex.exp_add, shiftedForm, angle,
    sum_congr rfl fun k hk ↦ by rw [modes_complexShift hr ε C hσ M (ne_of_mem_erase hk)]]
  congr 1
  push_cast
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

/-! ### The sums with the sign and the hyperbolic cosine -/

theorem shiftedMean_eq (γ ε : ZMod L × ZMod L → ℝ) (h b : ZMod L × ZMod L → ℂ)
    (f : (ZMod L × ZMod L → ℂ) → ℝ) :
    shiftedMean γ ε h b f = (∑' M : Based (0 : ZMod L × ZMod L),
      Real.exp (shiftedForm γ b fun k ↦
        SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k - h k) *
      f fun k ↦ SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k - h k) /
    ∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ ε M :=
  rfl

theorem half_add_complexShift (hγ : ∀ k, γ (-k) = γ k) (ε : ZMod L × ZMod L → ℝ)
    (C : Finset (ZMod L × ZMod L)) (N : ZMod L × ZMod L → ℤ) :
    (high (frame L) (coeff γ) (complexShift r ε C 1) N +
      high (frame L) (coeff γ) (complexShift r ε C (-1)) N) / 2 =
      weight γ ε N * signCosh C (loopCoeff r C) N := by
  rw [high_complexShift hγ, high_complexShift hγ, signCosh, ofReal_cosh, Complex.cosh]
  ring_nf

theorem half_add_low_complexShift (hγ : ∀ k, γ (-k) = γ k) (hr : ∀ k, r (-k) = r k)
    (ε : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L)) (M : ZMod L × ZMod L → ℤ) (x y : ℝ) :
    (low (frame L) (coeff γ) (complexShift r ε C 1) M * (x - 1 * I * y) +
      low (frame L) (coeff γ) (complexShift r ε C (-1)) M * (x - (-1) * I * y)) / 2 =
      ((Real.exp (shiftedForm γ (loopCoeff r C)
        fun k ↦ SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k) *
      (Real.cos (angle γ (loopCoeff r C)
        fun k ↦ SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k) * x +
       Real.sin (angle γ (loopCoeff r C)
        fun k ↦ SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k) * y) : ℝ) : ℂ) := by
  rw [low_complexShift hγ hr ε C (one_pow 2), low_complexShift hγ hr ε C (by norm_num)]
  set θ := angle γ (loopCoeff r C) fun k ↦ SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k -
      halfMode C k
  have h1 : cexp (1 * I * θ) = Real.cos θ + Real.sin θ * I := by
    rw [one_mul, mul_comm, exp_mul_I, ofReal_cos, ofReal_sin]
  have h2 : cexp (-1 * I * θ) = Real.cos θ - Real.sin θ * I := by
    rw [show (-1 * I * θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, h2]
  simp only [ofReal_mul, ofReal_add]
  linear_combination (-(Real.exp (shiftedForm γ (loopCoeff r C)
    fun k ↦ SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k) : ℂ) * Real.sin θ * y) *
        I_sq

/-- **The magnetic average in the dual form**, for a set `C` of plaquettes: with
`A_k = M_k - ε_k - ½^C_k`,
`⟨Π_{p ∈ C} (-1)^{N_p} cosh(π Σ_k Re(N_k b_k))⟩ = ⟨cos(π Σ_k γ_k⁻¹ Re(A_k b_k))⟩'` with the shifted
weight. Source: arXiv:2006.10038v2, `maginfinitesum`, lines 313–315, and lines 835–842 for a
Wilson loop, with the corrected `½^C`. -/
theorem electricMean_signCosh (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (hr : ∀ k, r (-k) = r k) (ε : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L)) :
    electricMean γ ε (signCosh C (loopCoeff r C)) =
      ((shiftedMean γ ε (halfMode C) (loopCoeff r C)
        fun A ↦ Real.cos (angle γ (loopCoeff r C) A) : ℝ) : ℂ) := by
  obtain ⟨c, hc, h⟩ := exists_sums hγ h0
  have h1 := (h fun p ↦ (ε p : ℂ)).1
  have hs := fun σ : ℂ ↦ summable_high (isFrame_hartley (L := L)) (γ := coeff γ)
    (fun k ↦ h0 _ k.property) (complexShift r ε C σ)
  have ht := fun σ : ℂ ↦ summable_low (isFrame_hartley (L := L)) (γ := coeff γ)
    (fun k ↦ h0 _ k.property) (complexShift r ε C σ) 0
  simp only [high_ofReal hγ, low_ofReal hγ, ← ofReal_tsum] at h1
  have hZ := ofReal_ne_zero.mpr (tsum_dualWeight_pos hγ h0 ε).ne'
  have hc' := ofReal_ne_zero.mpr hc.ne'
  have h2 := fun M : ZMod L × ZMod L → ℤ ↦ half_add_low_complexShift hγ hr ε C M 1 0
  simp only [ofReal_one, ofReal_zero, mul_zero, sub_zero, mul_one, add_zero] at h2
  rw [electricMean, shiftedMean_eq, h1]
  simp only [ofReal_div, ofReal_tsum, ← half_add_complexShift hγ, ← h2]
  rw [tsum_div_const, tsum_div_const, (hs 1).tsum_add (hs (-1)), (ht 1).tsum_add (ht (-1)),
    (h _).1, (h _).1, ← mul_add, mul_div_assoc, mul_div_mul_left _ _ hc']

/-- **The magnetic second moment in the dual form**: with `A_k = M_k - ε_k - ½^C_k` and the shifted
weight,
`⟨Π_{p ∈ C} (-1)^{N_p} |N_k|² cosh(π Σ Re(N b))⟩ =
  1/(2πγ_k) ⟨Π_{p ∈ C} (-1)^{N_p} cosh(π Σ Re(N b))⟩
  - γ_k⁻² ⟨cos θ (|A_k|² - ¼|b_k|²) + sin θ Re(A_k b_k)⟩'`, `θ = π Σ γ⁻¹ Re(A b)`.
Source: arXiv:2006.10038v2, lines 888–891. -/
theorem electricMean_signCosh_mul_norm_mode_sq (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (hr : ∀ k, r (-k) = r k) (ε : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L))
    {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    electricMean γ ε (fun N ↦ signCosh C (loopCoeff r C) N *
        ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)) =
      1 / (2 * π * γ k) * electricMean γ ε (signCosh C (loopCoeff r C)) +
      ((-(1 / γ k ^ 2) * shiftedMean γ ε (halfMode C) (loopCoeff r C) fun A ↦
        Real.cos (angle γ (loopCoeff r C) A) * (‖A k‖ ^ 2 - 1 / 4 * ‖loopCoeff r C k‖ ^ 2) +
          Real.sin (angle γ (loopCoeff r C) A) * (A k * loopCoeff r C k).re : ℝ) : ℂ) := by
  obtain ⟨c, hc, h⟩ := exists_sums hγ h0
  have h1 := (h fun p ↦ (ε p : ℂ)).1
  simp only [high_ofReal hγ, low_ofReal hγ] at h1
  have hc' := ofReal_ne_zero.mpr hc.ne'
  obtain ⟨a1, a2, a3⟩ := (h (complexShift r ε C 1)).2.1 k hk
  obtain ⟨b1, b2, b3⟩ := (h (complexShift r ε C (-1))).2.1 k hk
  have e1 : ∀ N : ZMod L × ZMod L → ℤ, weight γ ε N * (signCosh C (loopCoeff r C) N *
      ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)) =
      (high (frame L) (coeff γ) (complexShift r ε C 1) N *
        (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-k)) +
      high (frame L) (coeff γ) (complexShift r ε C (-1)) N *
        (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-k)))
            / 2 := fun N ↦ by
    have h2 := mode_mul_mode_neg_ofReal (fun p ↦ (N p : ℝ)) k
    simp only [ofReal_intCast] at h2
    rw [← mul_assoc, ← half_add_complexShift hγ, h2]
    ring
  have e2 := fun M : ZMod L × ZMod L → ℤ ↦ half_add_low_complexShift hγ hr ε C M
    (‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k‖ ^ 2 - 1 / 4 * ‖loopCoeff r C
        k‖ ^ 2)
    ((SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k) * loopCoeff r C k).re
  simp only [← modes_complexShift hr ε C (one_pow 2) _ hk,
    ← modes_complexShift hr ε C (show (-1 : ℂ) ^ 2 = 1 by norm_num) _ hk] at e2
  -- the two parts of the dual sum
  have e3 := congrArg (· / (2 : ℂ)) (a3.tsum_add b3)
  simp only [← tsum_div_const, e2, ← ofReal_tsum] at e3
  have hs := fun σ : ℂ ↦ summable_high (isFrame_hartley (L := L)) (γ := coeff γ)
    (fun k ↦ h0 _ k.property) (complexShift r ε C σ)
  have hZ := tsum_dualWeight_pos hγ h0 ε
  rw [electricMean, electricMean, shiftedMean_eq]
  simp only [e1, ← half_add_complexShift hγ]
  rw [tsum_div_const, tsum_div_const, a2.tsum_add b2, (hs 1).tsum_add (hs (-1)), a1, b1, (h _).1,
    (h _).1, h1]
  rw [ofReal_mul, ofReal_div, e3]
  simp only [← ofReal_tsum]
  have hZ' := ofReal_ne_zero.mpr hZ.ne'
  have hγk := ofReal_ne_zero.mpr (h0 k hk).ne'
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast at hZ' ⊢
  field_simp
  ring

/-! ### The printed formulas -/

theorem loopCoeff_zero (C : Finset (ZMod L × ZMod L)) :
    loopCoeff (0 : ZMod L × ZMod L → ℝ) C = 0 := by
  funext k
  simp [loopCoeff]

/-- For real parameters the shifted dual weight is the dual weight of `ε + ½ 1_C`. -/
theorem exp_shiftedForm_zero (γ ε : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L))
    (M : ZMod L × ZMod L → ℤ) :
    Real.exp (shiftedForm γ 0 fun k ↦ SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C
        k) =
      dualWeight γ (ε + half C) M := by
  have h : ∀ k, SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k - halfMode C k =
      SquareTorus.fourier (fun p ↦ (M p : ℂ) - ((ε + half C) p : ℝ)) k := fun k ↦ by
    rw [← mode_half, ← mode_sub]
    congr 1
    funext p
    rw [Pi.add_apply]
    push_cast
    ring
  rw [shiftedForm, dualWeight]
  simp only [h]
  simp

/-- **The magnetic average is positive for real parameters** `γ_k^I = 0`:
`⟨Π_{p ∈ C} (-1)^{N_p}⟩` is the quotient of the sums of `e^{-π Σ_k |M_k - ε_k - ½^C_k|² / γ_k}` and
of `e^{-π Σ_k |M_k - ε_k|² / γ_k}`.
-/
theorem electricMean_sign (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L)) :
    electricMean γ ε (signCosh C 0) =
      (((∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ (ε + half C) M) /
        ∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ ε M : ℝ) : ℂ) := by
  have h := electricMean_signCosh (r := 0) hγ h0 (fun _ ↦ rfl) ε C
  rw [loopCoeff_zero, shiftedMean_eq] at h
  rw [h]
  simp only [exp_shiftedForm_zero, angle, Pi.zero_apply, mul_zero, zero_re, sum_const_zero,
    Real.cos_zero, mul_one]

/-- The printed form of the magnetic second moment, arXiv:2006.10038v2, lines 888–891 (with the
corrected `½^C`), holds if and only if the magnetic average itself vanishes. -/
theorem electricMean_signCosh_mul_eq_printed_iff (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (hr : ∀ k, r (-k) = r k) (ε : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L))
    {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    electricMean γ ε (fun N ↦ signCosh C (loopCoeff r C) N *
        ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)) =
      ((-(1 / γ k ^ 2) * shiftedMean γ ε (halfMode C) (loopCoeff r C) fun A ↦
        Real.cos (angle γ (loopCoeff r C) A) * (‖A k‖ ^ 2 - 1 / 4 * ‖loopCoeff r C k‖ ^ 2) +
          Real.sin (angle γ (loopCoeff r C) A) * (A k * loopCoeff r C k).re : ℝ) : ℂ) ↔
      electricMean γ ε (signCosh C (loopCoeff r C)) = 0 := by
  have h1 : (1 / (2 * π * γ k) : ℂ) ≠ 0 := by
    have := ofReal_ne_zero.mpr (h0 k hk).ne'
    have := ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [*]
  rw [electricMean_signCosh_mul_norm_mode_sq hγ h0 hr ε C hk, add_eq_right, mul_eq_zero,
    or_iff_right h1]

/-- **The printed form of the magnetic second moment is false for real parameters**, on every torus,
for every loop, every momentum `k ≠ 0` and every `ε`. At `C = {0}` the printed and the corrected
`½^C` agree, `printedHalfMode_zero`. -/
theorem electricMean_sign_mul_ne_printed (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) (C : Finset (ZMod L × ZMod L)) {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    electricMean γ ε (fun N ↦ signCosh C 0 N * ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 :
        ℝ) : ℂ)) ≠
      ((-(1 / γ k ^ 2) * shiftedMean γ ε (halfMode C) 0 fun A ↦
        Real.cos (angle γ 0 A) * (‖A k‖ ^ 2 - 1 / 4 * ‖(0 : ZMod L × ZMod L → ℂ) k‖ ^ 2) +
          Real.sin (angle γ 0 A) * (A k * (0 : ZMod L × ZMod L → ℂ) k).re : ℝ) : ℂ) := by
  have h := electricMean_signCosh_mul_eq_printed_iff (r := 0) hγ h0 (fun _ ↦ rfl) ε C hk
  rw [loopCoeff_zero] at h
  rw [Ne, h, electricMean_sign hγ h0, ofReal_eq_zero]
  exact (div_pos (tsum_dualWeight_pos hγ h0 _) (tsum_dualWeight_pos hγ h0 _)).ne'

/-- The printed `½^C_k = (1/2L) Σ_{p ∈ C} e^{-ik·p}`. Source: arXiv:2006.10038v2, lines 315, 811 and
842. -/
def printedHalfMode (C : Finset (ZMod L × ZMod L)) (k : ZMod L × ZMod L) : ℂ :=
  1 / (2 * L) * ∑ p ∈ C, conj (wave k p)

theorem printedHalfMode_singleton (p : ZMod L × ZMod L) :
    printedHalfMode {p} = halfMode {-p} := by
  funext k
  simp [printedHalfMode, halfMode, wave_neg_right]

theorem printedHalfMode_zero : printedHalfMode {(0 : ZMod L × ZMod L)} = halfMode {0} := by
  rw [printedHalfMode_singleton, neg_zero]

/-- **The printed half shift gives the average at the reflected plaquette**: for real parameters
the printed second form at `p` is `⟨(-1)^{N_{-p}}⟩`. -/
theorem shiftedMean_printedHalfMode (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L) :
    ((shiftedMean γ ε (printedHalfMode {p}) 0 fun A ↦ Real.cos (angle γ 0 A) : ℝ) : ℂ) =
      electricMean γ ε (signCosh {-p} 0) := by
  have h := electricMean_signCosh (r := 0) hγ h0 (fun _ ↦ rfl) ε {-p}
  rw [loopCoeff_zero] at h
  rw [h, printedHalfMode_singleton]

/-- For real parameters the sum over the plaquettes, hence the magnetic energy, is not affected by
the sign of the phase in `½^p`. -/
theorem sum_shiftedMean_printedHalfMode (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) :
    ∑ p : ZMod L × ZMod L, electricMean γ ε (signCosh {p} 0) =
      ∑ p, ((shiftedMean γ ε (printedHalfMode {p}) 0 fun A ↦ Real.cos (angle γ 0 A) : ℝ) : ℂ) := by
  simp only [shiftedMean_printedHalfMode hγ h0]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun p ↦ by rw [Equiv.neg_apply, neg_neg]

end CompactQED

end LGT
