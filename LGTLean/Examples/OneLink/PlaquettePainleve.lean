/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.OneLinkZeros
import LGTLean.Examples.OneLink.ToeplitzRefl
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Exact identities for the one-plaquette integral of `U(N)`

Let `D_N(x) = ∫_{U(N)} exp(x Re Tr U) dU = det I_{i-j}(x)`, `E_N(x) = det I_{i-j+1}(x)`, `x > 0`,
`α_N = E_N / D_N` and `W_N = ⟨Re Tr U⟩ = (log D_N)'`.  Then

* `D_{N+2} D_N = D_{N+1}² (1 - α_{N+1}²)` (`plaqD_mul`);
* `(1 - α_N²)(α_{N+1} + α_{N-1}) = (2 N / x) α_N`, discrete Painlevé II, the recursion of
  Periwal and Shevitz (`plaqAlpha_painleve`);
* `α_N' = (1 - α_N²)(α_{N-1} - α_{N+1}) / 2`, the Schur flow (`hasDerivAt_plaqAlpha`);
* `W_N = (x / 2)(1 - α_N²)(1 + α_{N+1} α_{N-1})` (`integral_re_trace`);
* `(x W_N)' = x (1 - α_N²)`, the Toda equation (`hasDerivAt_mul_plaqW`).

The fourth identity defines the formal series of `LGTLean.Examples.OneLink.GenusForm`.  The first
three are classical; the proofs here use only the recursion and the derivative of the Bessel
functions.
-/

open Finset MeasureTheory PowerSeries

open scoped Nat

namespace LGT.OneLink

/-! ### Real Bessel functions -/

/-- The modified Bessel function `I_k(x)`, `x` real. -/
noncomputable def besselR (k : ℤ) (x : ℝ) : ℝ := (x / 2) ^ k * evalR (bessel k) ((x / 2) ^ 2)

theorem evalC_ofReal (f : ℝ⟦X⟧) (t : ℝ) : evalC f t = evalR f t := by
  rw [evalC, evalR, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

theorem besselR_ofReal (k : ℤ) (x : ℝ) : (besselR k x : ℂ) = besselI k x := by
  rw [besselR, besselI, Complex.ofReal_mul, ← evalC_ofReal]
  push_cast; rfl

theorem besselR_neg (k : ℤ) (x : ℝ) : besselR (-k) x = besselR k x := by
  have := besselI_neg k x
  rw [← besselR_ofReal, ← besselR_ofReal] at this
  exact_mod_cast this

theorem besselR_rec (k : ℤ) (x : ℝ) :
    (k : ℝ) * besselR k x = x / 2 * (besselR (k - 1) x - besselR (k + 1) x) := by
  have := besselI_rec k x
  rw [← besselR_ofReal, ← besselR_ofReal, ← besselR_ofReal] at this
  exact_mod_cast this

private theorem hasDerivAt_half (x : ℝ) : HasDerivAt (fun x : ℝ ↦ (x / 2) ^ 2) (x / 2) x := by
  have h := ((hasDerivAt_id x).div_const 2).pow 2
  refine h.congr_deriv ?_
  simp only [id]
  push_cast
  ring

theorem hasDerivAt_besselR_zero (x : ℝ) : HasDerivAt (besselR 0) (besselR 1 x) x := by
  have h := (hasDerivAt_evalR (bessel_mem_entire 0) ((x / 2) ^ 2)).comp x (hasDerivAt_half x)
  rw [derivative_bessel, zero_add] at h
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  · rw [besselR, zpow_one, mul_comm]
  · simp [besselR]

theorem hasDerivAt_besselR_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselR 1) (besselR 0 x - besselR 1 x / x) x := by
  have h := ((hasDerivAt_id x).div_const 2).mul
    ((hasDerivAt_evalR (bessel_mem_entire 1) ((x / 2) ^ 2)).comp x (hasDerivAt_half x))
  rw [derivative_bessel] at h
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  · have h1 := besselR_rec 1 x
    have h2 : besselR 2 x = (x / 2) ^ 2 * evalR (bessel 2) ((x / 2) ^ 2) := by
      rw [besselR]; norm_cast
    have h3 : besselR 1 x = x / 2 * evalR (bessel 1) ((x / 2) ^ 2) := by
      rw [besselR, zpow_one]
    norm_num at h1
    rw [show besselR 0 x - besselR 1 x / x = besselR 1 x / x + besselR 2 x by
      field_simp; linear_combination -2 * h1, h2, h3]
    simp only [id, Function.comp_apply]
    norm_num
    field_simp
  · simp [besselR]

/-! ### The determinants -/

/-- `D_N(x) = det I_{i-j}(x)`. -/
noncomputable def plaqD (N : ℕ) (x : ℝ) : ℝ := toepD (fun k ↦ besselR k x) N

/-- `α_N(x) = det I_{i-j+1}(x) / det I_{i-j}(x)`. -/
noncomputable def plaqAlpha (N : ℕ) (x : ℝ) : ℝ := toepAlpha (fun k ↦ besselR k x) N

theorem plaqD_ofReal (N : ℕ) (x : ℝ) : (plaqD N x : ℂ) = toepD (fun k ↦ besselI k x) N := by
  rw [plaqD, toepD, toepD]
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [← besselR_ofReal]

theorem plaqD_pos (N : ℕ) {x : ℝ} (hx : 0 < x) : 0 < plaqD N x := by
  have h1 := evalC_toeplitz N (x := x) (by exact_mod_cast hx.ne')
  rw [← plaqD_ofReal, show ((x : ℂ) / 2) ^ 2 = (((x / 2) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    evalC_ofReal] at h1
  have h2 : plaqD N x = evalR (toeplitz N 0) ((x / 2) ^ 2) := by exact_mod_cast h1.symm
  rw [h2, toeplitz_eq, evalR_mul (C_mem_entire _) (seriesHt_mem_entire _ _), evalR_C]
  exact mul_pos (coeffA_pos N 0) (realH_pos N 0 (by positivity))

variable {x : ℝ}

theorem plaqAlpha_zero (x : ℝ) : plaqAlpha 0 x = 1 := toepAlpha_zero

theorem plaqD_mul (N : ℕ) (hx : 0 < x) :
    plaqD (N + 2) x * plaqD N x = plaqD (N + 1) x ^ 2 * (1 - plaqAlpha (N + 1) x ^ 2) :=
  toepD_mul_eq (fun k ↦ besselR_neg k x) (fun n ↦ (plaqD_pos n hx).ne') N

theorem plaqAlpha_sq_lt (N : ℕ) (hx : 0 < x) : 0 < 1 - plaqAlpha (N + 1) x ^ 2 := by
  have h := plaqD_mul N hx
  have h1 := mul_pos (plaqD_pos (N + 2) hx) (plaqD_pos N hx)
  rw [h] at h1
  exact pos_of_mul_pos_right h1 (sq_nonneg _)

/-- **Discrete Painlevé II** for the one-plaquette integral (Periwal and Shevitz). -/
theorem plaqAlpha_painleve (N : ℕ) (hx : 0 < x) :
    (1 - plaqAlpha (N + 1) x ^ 2) * (plaqAlpha (N + 2) x + plaqAlpha N x) =
      2 * (N + 1) / x * plaqAlpha (N + 1) x := by
  have h := toepAlpha_painleve (c := x / 2) (fun k ↦ besselR_neg k x) (fun k ↦ besselR_rec k x)
    (fun n ↦ (plaqD_pos n hx).ne') N
  change ((N : ℝ) + 1) * plaqAlpha (N + 1) x = x / 2 * ((1 - plaqAlpha (N + 1) x ^ 2) *
    (plaqAlpha (N + 2) x + plaqAlpha N x)) at h
  field_simp
  linear_combination -2 * h

theorem plaqAlpha_one (x : ℝ) : plaqAlpha 1 x = besselR 1 x / besselR 0 x := by
  simp [plaqAlpha, toepAlpha, toepE, toepD]

/-- The derivative of `α_{N+1}` in terms of `α_{N+1}` and `α_N`. -/
theorem hasDerivAt_plaqAlpha_succ (N : ℕ) : ∀ {x : ℝ}, 0 < x → HasDerivAt (plaqAlpha (N + 1))
    ((1 - plaqAlpha (N + 1) x ^ 2) * plaqAlpha N x - (N + 1) * plaqAlpha (N + 1) x / x) x := by
  have hone : ∀ {x : ℝ}, 0 < x → HasDerivAt (plaqAlpha 1)
      ((1 - plaqAlpha 1 x ^ 2) * plaqAlpha 0 x - plaqAlpha 1 x / x) x := fun {x} hx ↦ by
    have h0 : besselR 0 x ≠ 0 := by
      have := (plaqD_pos 1 hx).ne'
      simpa [plaqD, toepD] using this
    refine (((hasDerivAt_besselR_one hx.ne').div (hasDerivAt_besselR_zero x) h0).congr_deriv
      ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall plaqAlpha_one)
    rw [plaqAlpha_one, plaqAlpha_zero]
    field_simp
    ring
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x hx
    match N, ih with
    | 0, _ => simpa using hone hx
    | n + 1, ih =>
      have h1 := ih n (Nat.lt_succ_self n) hx
      have hP := plaqAlpha_painleve n hx
      have hq := (plaqAlpha_sq_lt n hx).ne'
      -- the derivative of `α_n`
      have h0 : HasDerivAt (plaqAlpha n)
          (n * plaqAlpha n x / x - (1 - plaqAlpha n x ^ 2) * plaqAlpha (n + 1) x) x := by
        match n, ih with
        | 0, _ =>
          refine (hasDerivAt_const x (1 : ℝ)).congr_deriv ?_ |>.congr_of_eventuallyEq
            (Filter.Eventually.of_forall plaqAlpha_zero)
          simp [plaqAlpha_zero]
        | m + 1, ih =>
          refine (ih m (by omega) hx).congr_deriv ?_
          have := plaqAlpha_painleve m hx
          push_cast
          linear_combination this
      have hform : ∀ y : ℝ, 0 < y → plaqAlpha (n + 2) y =
          2 * (n + 1) * plaqAlpha (n + 1) y / (y * (1 - plaqAlpha (n + 1) y ^ 2)) -
            plaqAlpha n y := fun y hy ↦ by
        have h := plaqAlpha_painleve n hy
        have h2 := (plaqAlpha_sq_lt n hy).ne'
        field_simp at h ⊢
        linear_combination h
      have hd := ((h1.const_mul (2 * ((n : ℝ) + 1))).div
        ((hasDerivAt_id x).mul ((h1.pow 2).const_sub 1)) (mul_ne_zero hx.ne' hq)).sub h0
      refine (hd.congr_deriv ?_).congr_of_eventuallyEq
        ((eventually_gt_nhds hx).mono fun y hy ↦ hform y hy)
      change _ = (1 - plaqAlpha (n + 2) x ^ 2) * plaqAlpha (n + 1) x -
        (((n + 1 : ℕ) : ℝ) + 1) * plaqAlpha (n + 2) x / x
      rw [hform x hx]
      simp only [id, Pi.mul_apply, Pi.pow_apply]
      generalize plaqAlpha (n + 1) x = b at *
      generalize plaqAlpha n x = d at *
      push_cast
      field_simp
      ring

/-- **The Schur flow** `α_N' = (1 - α_N²)(α_{N-1} - α_{N+1}) / 2`. -/
theorem hasDerivAt_plaqAlpha (N : ℕ) (hx : 0 < x) : HasDerivAt (plaqAlpha (N + 1))
    ((1 - plaqAlpha (N + 1) x ^ 2) * (plaqAlpha N x - plaqAlpha (N + 2) x) / 2) x := by
  refine (hasDerivAt_plaqAlpha_succ N hx).congr_deriv ?_
  linear_combination plaqAlpha_painleve N hx / 2

/-! ### The Wilson loop -/

/-- `W_N(x) = (x / 2)(1 - α_N²)(1 + α_{N+1} α_{N-1})`, `N ≥ 1`; here `N` stands for `N + 1`. -/
noncomputable def plaqW (N : ℕ) (x : ℝ) : ℝ :=
  x / 2 * (1 - plaqAlpha (N + 1) x ^ 2) * (1 + plaqAlpha (N + 2) x * plaqAlpha N x)

theorem plaqW_zero (hx : 0 < x) : plaqW 0 x = plaqAlpha 1 x := by
  have h := plaqAlpha_painleve 0 hx
  rw [plaqW, plaqAlpha_zero]
  rw [plaqAlpha_zero] at h
  push_cast at h
  field_simp at h
  linear_combination h / 2

theorem plaqW_succ (N : ℕ) (hx : 0 < x) :
    plaqW (N + 1) x = plaqW N x + plaqAlpha (N + 1) x * plaqAlpha (N + 2) x := by
  have h := plaqAlpha_painleve N hx
  have h' := plaqAlpha_painleve (N + 1) hx
  rw [plaqW, plaqW]
  push_cast at h'
  field_simp at h h'
  linear_combination plaqAlpha (N + 1) x * h' / 2 - plaqAlpha (N + 2) x * h / 2

/-- `D_N' = W_N D_N`. -/
theorem hasDerivAt_plaqD (N : ℕ) : ∀ {x : ℝ}, 0 < x →
    HasDerivAt (plaqD (N + 1)) (plaqW N x * plaqD (N + 1) x) x := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x hx
    match N, ih with
    | 0, _ =>
      have h0 : besselR 0 x ≠ 0 := by
        have := (plaqD_pos 1 hx).ne'
        simpa [plaqD, toepD] using this
      have h1 : ∀ y, plaqD 1 y = besselR 0 y := fun y ↦ by simp [plaqD, toepD]
      refine ((hasDerivAt_besselR_zero x).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall h1)
      rw [plaqW_zero hx, plaqAlpha_one, zero_add, h1]
      field_simp
    | n + 1, ih =>
      have h1 := ih n (Nat.lt_succ_self n) hx
      have hn := (plaqD_pos n hx).ne'
      have hn1 := (plaqD_pos (n + 1) hx).ne'
      have hform : ∀ y : ℝ, 0 < y → plaqD (n + 2) y =
          plaqD (n + 1) y ^ 2 * (1 - plaqAlpha (n + 1) y ^ 2) / plaqD n y := fun y hy ↦
        eq_div_of_mul_eq (plaqD_pos n hy).ne' (plaqD_mul n hy)
      -- the derivative of `D_n`
      have h0 : HasDerivAt (plaqD n)
          ((plaqW n x - plaqAlpha n x * plaqAlpha (n + 1) x) * plaqD n x) x := by
        match n, ih with
        | 0, _ =>
          refine (hasDerivAt_const x (1 : ℝ)).congr_deriv ?_ |>.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ toepD_zero)
          rw [plaqW_zero hx, plaqAlpha_zero]; ring
        | m + 1, ih =>
          refine (ih m (by omega) hx).congr_deriv ?_
          rw [plaqW_succ m hx]; ring
      have hd := ((h1.pow 2).mul (((hasDerivAt_plaqAlpha n hx).pow 2).const_sub 1)).div h0 hn
      refine (hd.congr_deriv ?_).congr_of_eventuallyEq
        ((eventually_gt_nhds hx).mono fun y hy ↦ hform y hy)
      change _ = plaqW (n + 1) x * plaqD (n + 2) x
      rw [hform x hx, plaqW_succ n hx]
      simp only [Pi.mul_apply, Pi.pow_apply]
      push_cast
      field_simp
      ring

/-- **The Toda equation** `(x W_N)' = x (1 - α_N²)`. -/
theorem hasDerivAt_mul_plaqW (N : ℕ) (hx : 0 < x) :
    HasDerivAt (fun x ↦ x * plaqW N x) (x * (1 - plaqAlpha (N + 1) x ^ 2)) x := by
  have ha := hasDerivAt_plaqAlpha_succ N hx
  have hb := hasDerivAt_plaqAlpha_succ (N + 1) hx
  have hP := plaqAlpha_painleve N hx
  have hc : HasDerivAt (plaqAlpha N)
      (N * plaqAlpha N x / x - (1 - plaqAlpha N x ^ 2) * plaqAlpha (N + 1) x) x := by
    cases N with
    | zero =>
      refine (hasDerivAt_const x (1 : ℝ)).congr_deriv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall plaqAlpha_zero)
      simp [plaqAlpha_zero]
    | succ m =>
      refine (hasDerivAt_plaqAlpha_succ m hx).congr_deriv ?_
      have := plaqAlpha_painleve m hx
      push_cast
      linear_combination this
  have hd := (hasDerivAt_id x).mul ((((hasDerivAt_id x).div_const 2).mul
    ((ha.pow 2).const_sub 1)).mul ((hb.mul hc).const_add 1))
  refine hd.congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.pow_apply]
  generalize plaqAlpha (N + 2) x = b at *
  generalize plaqAlpha (N + 1) x = a at *
  generalize plaqAlpha N x = c at *
  push_cast at hP ⊢
  field_simp at hP ⊢
  linear_combination -(1 + b * c) * a * hP

/-! ### The Haar integral -/

section Haar

variable {N : ℕ} (μ : Measure (Matrix.unitaryGroup (Fin (N + 1)) ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- The partition function `∫ exp(x Re Tr U) dU` of `U(N + 1)` is `D_{N+1}(x)`. -/
theorem integral_exp_re_trace (x : ℝ) :
    ∫ g, Real.exp (x * (inclU (N + 1) g).trace.re) ∂μ = plaqD (N + 1) x := by
  have h := integral_exp_mul_re_trace μ (x : ℂ)
  rw [← plaqD_ofReal] at h
  rw [← Complex.ofReal_inj, ← h, ← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by push_cast; rfl)

/-- **The Wilson loop of the one-plaquette integral** of `U(N + 1)` at coupling `x > 0`:
`⟨Re Tr U⟩ = (x / 2)(1 - α_{N+1}²)(1 + α_{N+2} α_N)`. -/
theorem integral_re_trace (hx : 0 < x) :
    (∫ g, (inclU (N + 1) g).trace.re * Real.exp (x * (inclU (N + 1) g).trace.re) ∂μ) /
      ∫ g, Real.exp (x * (inclU (N + 1) g).trace.re) ∂μ = plaqW N x := by
  have hcont : Continuous fun g ↦ (inclU (N + 1) g).trace :=
    (continuous_inclU (N := N + 1)).matrix_trace
  let F : Matrix.unitaryGroup (Fin (N + 1)) ℂ → ℝ := fun g ↦ (inclU (N + 1) g).trace.re
  have hint : ProbabilityTheory.integrableExpSet F μ = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have h1 := ProbabilityTheory.hasDerivAt_mgf (X := F) (μ := μ) (t := x) (by rw [hint]; simp)
  have h2 : ProbabilityTheory.mgf F μ = plaqD (N + 1) := funext fun t ↦ integral_exp_re_trace μ t
  rw [h2] at h1
  rw [integral_exp_re_trace, div_eq_iff (plaqD_pos (N + 1) hx).ne']
  exact h1.unique (hasDerivAt_plaqD N hx)

end Haar

end LGT.OneLink
