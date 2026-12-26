/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.HaarIntegral
import LGTLean.Examples.OneLink.ToeplitzBessel

/-!
# Zeros of the `U(N)` one-link integral at complex coupling

`Z_N(x) = ∫_{U(N)} exp(x Re Tr U) dU = det I_{i-j}(x)`, `x` complex, is the partition function of
the one-plaquette model (hep-lat/9307016, Eq. `eq:BessDet`, with `x = 2/g²`). Here:

* the determinant formula for the Haar integral (`LGT.OneLink.integral_exp_mul_re_trace`);
* for even `N` the integral is real and positive on the whole imaginary axis, so that `Z_N` has no
  purely imaginary zero (`LGT.OneLink.integral_exp_I_mul_pos`);
* `Z_N` and `Z_{N+1}` have no common zero, for every `N`
  (`LGT.OneLink.integral_consecutive_ne_zero`).

hep-lat/9307016 remarks that the zeros come in quadruplets unless they are purely imaginary, and
2604.00095 observes numerically `N/2` trajectories of zeros in each half plane. The statements
above are not in these sources. For `N = 1` the zeros are those of `J_0(-i x)`, all purely
imaginary, so the parity of `N` matters.
-/

open Finset Matrix MeasureTheory PowerSeries

open scoped Nat ComplexConjugate

namespace LGT.OneLink

/-! ### Power series at a complex point -/

/-- The value at a complex point of a power series. -/
noncomputable def evalC (f : ℝ⟦X⟧) (z : ℂ) : ℂ := ∑' n, ((coeff n f : ℝ) : ℂ) * z ^ n

private theorem summable_norm_evalC {f : ℝ⟦X⟧} (hf : f ∈ entire) (z : ℂ) :
    Summable fun n ↦ ‖((coeff n f : ℝ) : ℂ) * z ^ n‖ :=
  (hf ‖z‖).congr fun n ↦ by simp

theorem evalC_add {f g : ℝ⟦X⟧} (hf : f ∈ entire) (hg : g ∈ entire) (z : ℂ) :
    evalC (f + g) z = evalC f z + evalC g z := by
  simp only [evalC, map_add, Complex.ofReal_add, add_mul]
  exact (summable_norm_evalC hf z).of_norm.tsum_add (summable_norm_evalC hg z).of_norm

theorem evalC_mul {f g : ℝ⟦X⟧} (hf : f ∈ entire) (hg : g ∈ entire) (z : ℂ) :
    evalC (f * g) z = evalC f z * evalC g z := by
  rw [evalC, evalC, evalC, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_evalC hf z) (summable_norm_evalC hg z)]
  refine tsum_congr fun m ↦ ?_
  rw [coeff_mul, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← mem_antidiagonal.mp hp, pow_add]
  push_cast; ring

/-- Evaluation at a complex point, as a ring homomorphism. -/
noncomputable def evalCHom (z : ℂ) : entire →+* ℂ where
  toFun f := evalC f z
  map_one' := by
    change evalC 1 z = 1
    rw [evalC, tsum_eq_single 0 fun m hm ↦ by simp [coeff_one, hm]]; simp
  map_zero' := by
    change evalC 0 z = 0
    simp [evalC]
  map_add' f g := evalC_add f.2 g.2 z
  map_mul' f g := evalC_mul f.2 g.2 z

theorem evalC_X_pow (n : ℕ) (z : ℂ) : evalC (X ^ n) z = z ^ n := by
  rw [evalC, tsum_eq_single n fun m hm ↦ by simp [coeff_X_pow, hm]]; simp

theorem evalC_smul (c : ℝ) (f : ℝ⟦X⟧) (z : ℂ) : evalC (c • f) z = c * evalC f z := by
  simp only [evalC, map_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc, tsum_mul_left]

theorem conj_evalC (f : ℝ⟦X⟧) (z : ℂ) : conj (evalC f z) = evalC f (conj z) := by
  rw [evalC, evalC, Complex.conj_tsum]
  exact tsum_congr fun n ↦ by simp

/-! ### The modified Bessel functions of integer order -/

/-- The modified Bessel function `I_k(x)` of integer order. -/
noncomputable def besselI (k : ℤ) (x : ℂ) : ℂ := (x / 2) ^ k * evalC (bessel k) ((x / 2) ^ 2)

theorem bessel_neg (n : ℕ) : bessel (-n) = X ^ n * bessel n := by
  ext k
  rw [coeff_X_pow_mul', bessel, bessel, coeff_mk]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [coeff_mk, Nat.add_sub_cancel_left, show ((n + m : ℕ) : ℤ) + -n = m by push_cast; ring,
      show (m : ℤ) + n = ((n + m : ℕ) : ℤ) by push_cast; ring, rfac_natCast, rfac_natCast, mul_comm]
  · rw [rfac_of_neg (by omega), mul_zero]

theorem besselI_zero_right (k : ℤ) : besselI k 0 = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    have : evalC (bessel 0) 0 = 1 := by
      rw [evalC, tsum_eq_single 0 fun m hm ↦ by simp [hm]]
      simp [bessel, rfac]
    simp [besselI, this]
  · simp [besselI, _root_.zero_zpow _ h]

theorem besselI_neg (k : ℤ) (x : ℂ) : besselI (-k) x = besselI k x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [besselI_zero_right]
  have hx' : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have key : ∀ n : ℕ, besselI (-n) x = besselI n x := fun n ↦ by
    rw [besselI, besselI, bessel_neg, evalC_mul (pow_mem X_mem_entire n) (bessel_mem_entire _),
      evalC_X_pow, ← mul_assoc]
    congr 1
    rw [_root_.zpow_neg, zpow_natCast, ← pow_mul, two_mul, pow_add,
      inv_mul_cancel_left₀ (pow_ne_zero _ hx')]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact key n
  · rw [neg_neg, key n]

theorem besselI_rec (k : ℤ) (x : ℂ) :
    (k : ℂ) * besselI k x = x / 2 * (besselI (k - 1) x - besselI (k + 1) x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · by_cases h : k = 0 <;> simp [besselI_zero_right, h]
  have hx' : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have h1 : evalC (bessel (k - 1)) ((x / 2) ^ 2) = k * evalC (bessel k) ((x / 2) ^ 2) +
      (x / 2) ^ 2 * evalC (bessel (k + 1)) ((x / 2) ^ 2) := by
    rw [bessel_sub_one, theta_apply, derivative_bessel, evalC_add
      (by rw [smul_eq_C_mul]; exact mul_mem (C_mem_entire _) (bessel_mem_entire _))
      (mul_mem X_mem_entire (bessel_mem_entire _)), evalC_smul,
      evalC_mul X_mem_entire (bessel_mem_entire _)]
    have := evalC_X_pow 1 ((x / 2) ^ 2)
    rw [pow_one, pow_one] at this
    rw [this]; push_cast; ring
  simp only [besselI, h1]
  rw [zpow_add₀ hx', zpow_sub₀ hx', zpow_one]
  field_simp
  ring

/-- `I_0` and `I_1` have no common zero. -/
theorem besselI_zero_one {x : ℂ} (hx : x ≠ 0) : ¬ (besselI 0 x = 0 ∧ besselI 1 x = 0) := by
  rintro ⟨h0, h1⟩
  have hx' : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hall : ∀ n : ℕ, besselI n x = 0 ∧ besselI (n + 1 : ℕ) x = 0 := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := besselI_rec ((n + 1 : ℕ) : ℤ) x
      rw [ih.2, mul_zero, show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, ih.1, zero_sub] at h
      have h2 := (mul_eq_zero.1 h.symm).resolve_left hx'
      exact neg_eq_zero.1 h2
  set z : ℂ := (x / 2) ^ 2
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp ‖z‖)
  have h2 : evalC (bessel n) z = 0 := by
    have := (hall n).1
    rw [besselI, zpow_natCast] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hx')
  -- the series is dominated by its first term
  have hs := (summable_norm_evalC (bessel_mem_entire n) z)
  rw [evalC, hs.of_norm.tsum_eq_zero_add] at h2
  have e0 : ((coeff 0 (bessel n) : ℝ) : ℂ) * z ^ 0 = ((n ! : ℝ)⁻¹ : ℝ) := by
    simp [bessel, rfac]
  rw [e0] at h2
  have hn0 : (0 : ℝ) < n ! := by positivity
  have hle : ∀ m : ℕ, ‖((coeff (m + 1) (bessel n) : ℝ) : ℂ) * z ^ (m + 1)‖ ≤
      ((n + 1) * (n ! : ℝ))⁻¹ * (‖z‖ ^ (m + 1) / (m + 1)!) := by
    intro m
    have h3 : (((n + 1) * n ! : ℕ) : ℝ) ≤ ((m + 1 + n)! : ℝ) := by
      rw [← Nat.factorial_succ]
      exact_mod_cast Nat.factorial_le (by omega)
    push_cast at h3
    rw [bessel, coeff_mk, show ((m + 1 : ℕ) : ℤ) + n = ((m + 1 + n : ℕ) : ℤ) by push_cast; ring,
      rfac_natCast, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h4 : (((m + 1 + n)! : ℝ))⁻¹ ≤ ((n + 1) * (n ! : ℝ))⁻¹ := inv_anti₀ (by positivity) h3
    have h5 := mul_le_mul_of_nonneg_left h4
      (by positivity : 0 ≤ (((m + 1)! : ℕ) : ℝ)⁻¹ * ‖z‖ ^ (m + 1))
    calc _ = (((m + 1)! : ℕ) : ℝ)⁻¹ * ‖z‖ ^ (m + 1) * (((m + 1 + n)! : ℝ))⁻¹ := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  have hsum := ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial ‖z‖)).mul_left
    ((n + 1) * (n ! : ℝ))⁻¹
  have h3 := tsum_of_norm_bounded hsum.hasSum hle
  rw [tsum_mul_left] at h3
  have h4 : ∑' m : ℕ, ‖z‖ ^ (m + 1) / (m + 1)! ≤ Real.exp ‖z‖ := by
    have h5 := (Real.summable_pow_div_factorial ‖z‖).tsum_eq_zero_add
    have h6 : Real.exp ‖z‖ = ∑' n : ℕ, ‖z‖ ^ n / n ! := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [h6, h5]
    simp
  have h5 : ∑' m : ℕ, ((coeff (m + 1) (bessel n) : ℝ) : ℂ) * z ^ (m + 1) = -((n ! : ℝ)⁻¹ : ℝ) := by
    linear_combination h2
  rw [h5, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_inv] at h3
  have h6 : (n ! : ℝ)⁻¹ * ((n : ℝ) + 1) ≤ (n ! : ℝ)⁻¹ * Real.exp ‖z‖ := by
    have h7 := mul_le_mul_of_nonneg_left h4
      (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹ * (n ! : ℝ)⁻¹)
    have h8 := h3.trans h7
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h8
    exact h8
  have := le_of_mul_le_mul_left h6 (by positivity)
  linarith

theorem conj_besselI (k : ℤ) (y : ℝ) :
    conj (besselI k (Complex.I * y)) = (-1) ^ k * besselI k (Complex.I * y) := by
  have h : conj (Complex.I * y / 2) = -1 * (Complex.I * y / 2) := by
    rw [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]; ring
  rw [besselI, map_mul, map_zpow₀, conj_evalC, map_pow, h, mul_zpow, mul_pow]
  norm_num; ring

/-! ### The Haar integral -/

section Haar

variable {N : ℕ} (μ : Measure (unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

theorem evalC_toeplitz (N : ℕ) {x : ℂ} (hx : x ≠ 0) :
    evalC (toeplitz N 0) ((x / 2) ^ 2) = toepD (fun k ↦ besselI k x) N := by
  have hx' : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  let M : Matrix (Fin N) (Fin N) entire := of fun i j ↦
    ⟨bessel (((0 : ℕ) : ℤ) + i - j), bessel_mem_entire _⟩
  have h1 : (M.det : ℝ⟦X⟧) = toeplitz N 0 := by
    have := RingHom.map_det entire.subtype M
    exact this
  have h2 : evalC (toeplitz N 0) ((x / 2) ^ 2) = ((evalCHom ((x / 2) ^ 2)).mapMatrix M).det := by
    rw [← h1, ← RingHom.map_det]; rfl
  have h3 : (of fun i j : Fin N ↦ besselI ((i : ℤ) - j) x) =
      diagonal (fun i : Fin N ↦ (x / 2) ^ (i : ℤ)) * (evalCHom ((x / 2) ^ 2)).mapMatrix M *
        diagonal fun i : Fin N ↦ ((x / 2) ^ (i : ℤ))⁻¹ := by
    ext i j
    simp only [mul_diagonal, diagonal_mul, of_apply, besselI, RingHom.mapMatrix_apply, map_apply, M]
    rw [zpow_sub₀ hx']
    change _ = _ * evalC (bessel (((0 : ℕ) : ℤ) + i - j)) _ * _
    rw [Nat.cast_zero, zero_add]; ring
  rw [toepD, h3, h2, det_mul, det_mul, det_diagonal, det_diagonal, prod_inv_distrib]
  have h4 : (∏ i : Fin N, (x / 2) ^ (i : ℤ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ hx'
  field_simp

/-- **The one-link integral at complex coupling** is the Toeplitz determinant of the modified
Bessel functions (hep-lat/9307016, Eq. `eq:BessDet`). -/
theorem integral_exp_mul_re_trace (x : ℂ) :
    ∫ g, Complex.exp (x * (inclU N g).trace.re) ∂μ = toepD (fun k ↦ besselI k x) N := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : (of fun i j : Fin N ↦ besselI ((i : ℤ) - j) 0) = 1 := by
      ext i j
      simp [besselI_zero_right, Matrix.one_apply, sub_eq_zero, Fin.ext_iff]
    rw [toepD, this]; simp
  rw [← evalC_toeplitz N hx]
  have hcont : Continuous fun g ↦ (inclU N g).trace := (continuous_inclU (N := N)).matrix_trace
  have h1 := hasSum_integral_exp μ hcont (continuous_star.comp hcont) (x / 2) (x / 2)
  have e0 (g) : Complex.exp (x / 2 * (inclU N g).trace +
      x / 2 * (star ∘ fun g ↦ (inclU N g).trace) g) =
        Complex.exp (x * (inclU N g).trace.re) := by
    congr 1
    simp only [Function.comp_apply, Complex.star_def]
    rw [← mul_add, Complex.add_conj]; push_cast; ring
  simp only [e0] at h1
  have htr (c g) (ζ : ℂ) (h : inclU N c = ζ • 1) :
      (inclU N (c * g)).trace = ζ * (inclU N g).trace := by
    rw [map_mul, h, smul_mul_assoc, Matrix.one_mul, trace_smul, smul_eq_mul]
  have hinj : Function.Injective fun r : ℕ ↦ (r, r) := fun a b h ↦ congrArg Prod.fst h
  rw [← hinj.hasSum_iff (fun p hp ↦ by
    have hne : p.1 ≠ p.2 := fun h ↦ hp ⟨p.1, Prod.ext rfl h⟩
    have := integral_pow_mul_pow_U_eq_zero μ (f := fun g ↦ (inclU N g).trace)
      (k := star ∘ fun g ↦ (inclU N g).trace) htr
      (fun c g ζ h ↦ by simp only [Function.comp_apply]; rw [htr c g ζ h, star_mul']) hne
    rw [this, mul_zero])] at h1
  rw [evalC]
  refine h1.tsum_eq.symm.trans (tsum_congr fun r ↦ ?_)
  have h3 := integral_trace_pow_of μ continuous_inclU inclU_mem hasFullCommutant_inclU r 0
    fun g ↦ pow_zero _
  rw [zero_mul, add_zero] at h3
  have h4 : ∫ g, (inclU N g).trace ^ r * (star ∘ fun g ↦ (inclU N g).trace) g ^ r ∂μ =
      (coeffQ N r 0 : ℂ) := by simpa only [star_pow, Function.comp_apply] using h3
  simp only [Function.comp_apply] at h4 ⊢
  rw [h4, coeffQ_eq, toeplitz_eq, coeff_C_mul, seriesHt, coeff_mk, zero_mul, add_zero, ← pow_mul,
    ← pow_add]
  have h5 : (r ! : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  push_cast
  field_simp
  ring

/-- **No purely imaginary zeros for even `N`**: the Haar integral of `exp(i y Re Tr U)` over
`U(N)` is real and positive for every real `y`. -/
theorem integral_exp_I_mul_pos (hN : Even N) (y : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∫ g, Complex.exp (Complex.I * y * (inclU N g).trace.re) ∂μ = r := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨n, rfl⟩ := hN
  rw [integral_exp_mul_re_trace, ← two_mul]
  exact toepD_even_pos (c := Complex.I * y / 2) (fun k ↦ besselI_neg k _)
    (fun k ↦ besselI_rec k _)
    (besselI_zero_one (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy)))
    (fun k ↦ conj_besselI k y) n

/-- The same as a real integral. -/
theorem integral_cos_pos (hN : Even N) (y : ℝ) :
    0 < ∫ g, Real.cos (y * (inclU N g).trace.re) ∂μ := by
  obtain ⟨r, hr, h⟩ := integral_exp_I_mul_pos μ hN y
  have hcont : Continuous fun g ↦ (inclU N g).trace := (continuous_inclU (N := N)).matrix_trace
  have hi : Integrable (fun g ↦ Complex.exp (Complex.I * y * (inclU N g).trace.re)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ g, Real.cos (y * (inclU N g).trace.re) ∂μ =
      (∫ g, Complex.exp (Complex.I * y * (inclU N g).trace.re) ∂μ).re := by
    refine Eq.trans ?_ (integral_re (𝕜 := ℂ) hi)
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp only [RCLike.re_eq_complex_re]
    rw [show Complex.I * y * ((inclU N g).trace.re : ℂ) =
      ((y * (inclU N g).trace.re : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [h1, h, Complex.ofReal_re]
  exact hr

/-- **No common zeros** of the partition functions of `U(N)` and `U(N+1)`. -/
theorem integral_consecutive_ne_zero (μ' : Measure (unitaryGroup (Fin (N + 1)) ℂ))
    [IsProbabilityMeasure μ'] [μ'.IsMulLeftInvariant] (x : ℂ) :
    ¬ (∫ g, Complex.exp (x * (inclU N g).trace.re) ∂μ = 0 ∧
      ∫ g, Complex.exp (x * (inclU (N + 1) g).trace.re) ∂μ' = 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [integral_exp_mul_re_trace, integral_exp_mul_re_trace]
  exact toepD_consecutive (c := x / 2) (fun k ↦ besselI_neg k _) (fun k ↦ besselI_rec k _)
    (besselI_zero_one hx) N

end Haar

end LGT.OneLink
