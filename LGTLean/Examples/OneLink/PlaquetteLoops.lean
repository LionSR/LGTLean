/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SchwingerDyson

/-!
# Averages of `Tr U²`, `Tr U³` and `Tr U Tr U²` in the one-plaquette model

For the average `⟨·⟩` over `U(N)` with weight `exp(x Re Tr U)`, `x > 0`, and
`W = ⟨Tr U⟩ = (x / 2)(1 - α_N²)(1 + α_{N+1} α_{N-1})`, exactly at finite `N`:

* `⟨Tr U²⟩ = N - (2 N / x) W` (`plaqAvg_sq`);
* `⟨(Tr U)²⟩ = W² + 1 - α_N² - 2 W / x` (`plaqAvg_trace_sq`);
* `⟨Tr U³⟩ = W - (2 / x)(N ⟨Tr U²⟩ + ⟨(Tr U)²⟩)` (`plaqAvg_cube`);
* `⟨Tr U Tr U²⟩ = N W - (2 / x)(N ⟨(Tr U)²⟩ + ⟨Tr U²⟩)` (`plaqAvg_pair`).

The first is Eq. (2.7) of arXiv:1707.09625.  All averages are complex numbers and turn out to be
real.  The proofs combine the loop equations of `LGTLean.Examples.OneLink.SchwingerDyson` with the
Toda equation.
-/

open Matrix MeasureTheory

namespace LGT.OneLink

variable {N : ℕ} (μ : Measure (unitaryGroup (Fin (N + 1)) ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {x : ℝ}

/-- The average `⟨F(U)⟩` with weight `exp(x Re Tr U)`. -/
noncomputable def plaqAvg (x : ℝ) (F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ → ℂ) : ℂ :=
  plaqInt μ x F / plaqInt μ x fun _ ↦ 1

theorem plaqWeight_ofReal (x : ℝ) (W : Matrix (Fin N) (Fin N) ℂ) :
    plaqWeight x W = (Real.exp (x * W.trace.re) : ℂ) := by
  rw [plaqWeight]; push_cast; rfl

omit [μ.IsMulLeftInvariant] in
theorem plaqInt_re {F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ → ℂ} (hF : Continuous F) :
    (plaqInt μ x F).re =
      ∫ U, (F (inclU (N + 1) U)).re * Real.exp (x * (inclU (N + 1) U).trace.re) ∂μ := by
  have h := integral_re (𝕜 := ℂ) (integrable_unitary μ (hF.mul (continuous_plaqWeight x)))
  refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_))
  simp only [plaqWeight_ofReal, RCLike.re_eq_complex_re, Pi.mul_apply, Complex.re_mul_ofReal]

omit [μ.IsMulLeftInvariant] in
theorem plaqInt_im {F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ → ℂ} (hF : Continuous F) :
    (plaqInt μ x F).im =
      ∫ U, (F (inclU (N + 1) U)).im * Real.exp (x * (inclU (N + 1) U).trace.re) ∂μ := by
  have h := integral_im (𝕜 := ℂ) (integrable_unitary μ (hF.mul (continuous_plaqWeight x)))
  refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_))
  simp only [plaqWeight_ofReal, RCLike.im_eq_complex_im, Pi.mul_apply, Complex.im_mul_ofReal]

theorem plaqInt_one (x : ℝ) : (plaqInt μ x fun _ ↦ 1) = plaqD (N + 1) x := by
  rw [← integral_exp_re_trace μ, plaqInt, ← integral_complex_ofReal]
  simp only [one_mul, plaqWeight_ofReal]

private theorem trace_im (hx : 0 < x) : (plaqInt μ x trace).im = 0 := by
  have h0 : IsCurveDeriv (N := N + 1) (fun _ ↦ 1) fun _ ↦ 0 :=
    ⟨fun _ _ t _ ↦ hasDerivAt_const t (1 : ℂ), continuous_const, fun _ ↦ continuous_const⟩
  have h := congrArg Complex.im (schwinger_dyson μ x h0 1)
  have e : ∀ W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, sdTerm x (fun _ ↦ 1) (fun _ ↦ 0) 1 W =
      (x * Complex.I) * (((W.trace.im : ℝ) : ℂ) * plaqWeight x W) := fun W ↦ by
    have h1 : W.trace - star W.trace = 2 * Complex.I * (W.trace.im : ℝ) := by
      apply Complex.ext <;> simp; ring
    rw [sdTerm, LinearMap.zero_apply, Matrix.one_mul, Matrix.mul_one, trace_conjTranspose, h1]
    ring
  simp only [e] at h
  rw [integral_const_mul] at h
  have h2 : ∫ U, ((((inclU (N + 1) U).trace.im : ℝ) : ℂ) * plaqWeight x (inclU (N + 1) U)) ∂μ =
      ((plaqInt μ x trace).im : ℂ) := by
    rw [plaqInt_im μ continuous_id.matrix_trace, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only [plaqWeight_ofReal]; push_cast; rfl
  rw [h2] at h
  simpa [hx.ne'] using h

theorem plaqInt_trace (hx : 0 < x) : plaqInt μ x trace = (plaqW N x * plaqD (N + 1) x : ℝ) := by
  have h := integral_re_trace μ hx
  rw [integral_exp_re_trace, div_eq_iff (plaqD_pos (N + 1) hx).ne'] at h
  apply Complex.ext
  · rw [plaqInt_re μ continuous_id.matrix_trace, Complex.ofReal_re, ← h]
  · rw [trace_im μ hx, Complex.ofReal_im]

/-- `W' = 1 - α² - W / x`. -/
theorem hasDerivAt_plaqW (hx : 0 < x) :
    HasDerivAt (plaqW N) (1 - plaqAlpha (N + 1) x ^ 2 - plaqW N x / x) x := by
  have h := (hasDerivAt_mul_plaqW N hx).div (hasDerivAt_id x) hx.ne'
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    ((eventually_gt_nhds hx).mono fun y (hy : 0 < y) ↦ ?_)
  · simp only [id]; field_simp
  · simp only [Pi.div_apply, id]; field_simp

theorem plaqInt_re_sq (hx : 0 < x) :
    ∫ U, (inclU (N + 1) U).trace.re ^ 2 * Real.exp (x * (inclU (N + 1) U).trace.re) ∂μ =
      (1 - plaqAlpha (N + 1) x ^ 2 - plaqW N x / x + plaqW N x ^ 2) * plaqD (N + 1) x := by
  have hcont : Continuous fun g ↦ (inclU (N + 1) g).trace :=
    (continuous_inclU (N := N + 1)).matrix_trace
  let F : unitaryGroup (Fin (N + 1)) ℂ → ℝ := fun g ↦ (inclU (N + 1) g).trace.re
  have hint : ProbabilityTheory.integrableExpSet F μ = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have h1 := ProbabilityTheory.hasDerivAt_integral_pow_mul_exp_real (X := F) (μ := μ) (t := x)
    (by rw [hint]; simp) 1
  have h2 : ∀ᶠ t in nhds x, (∫ U, F U ^ 1 * Real.exp (t * F U) ∂μ) =
      plaqW N t * plaqD (N + 1) t := (eventually_gt_nhds hx).mono fun t (ht : 0 < t) ↦ by
    have h := integral_re_trace μ ht
    rw [integral_exp_re_trace, div_eq_iff (plaqD_pos (N + 1) ht).ne'] at h
    rw [← h]; simp only [pow_one, F]
  have h3 := (h1.congr_of_eventuallyEq (h2.mono fun t ht ↦ ht.symm)).unique
    ((hasDerivAt_plaqW hx).mul (hasDerivAt_plaqD N hx))
  refine h3.trans ?_
  ring

theorem plaqInt_trace_sq (hx : 0 < x) : plaqInt μ x (fun W ↦ W.trace ^ 2) =
    ((plaqW N x ^ 2 + 1 - plaqAlpha (N + 1) x ^ 2 - 2 * plaqW N x / x) * plaqD (N + 1) x : ℝ) := by
  have hc : Continuous fun W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦ W.trace * star W.trace :=
    continuous_id.matrix_trace.mul (continuous_star.comp continuous_id.matrix_trace)
  set A := plaqInt μ x fun W ↦ W.trace * star W.trace with hA
  set S := plaqInt μ x fun W ↦ W.trace ^ 2 with hS
  have h1 : A.im = 0 := by
    rw [hA, plaqInt_im μ hc]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)).trans (integral_zero _ _)
    simp; ring
  have hint : ∀ {F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ → ℂ}, Continuous F → Integrable (fun U ↦
      (F (inclU (N + 1) U)).re * Real.exp (x * (inclU (N + 1) U).trace.re)) μ := fun {F} hF ↦ by
    have ht : Continuous fun g ↦ (inclU (N + 1) g).trace :=
      (continuous_inclU (N := N + 1)).matrix_trace
    have h3 := hF.comp (continuous_inclU (N := N + 1))
    exact Continuous.integrable_of_hasCompactSupport
      ((Complex.continuous_re.comp h3).mul (by fun_prop)) (HasCompactSupport.of_compactSpace _)
  have h2 : S.re + A.re = 2 * ((1 - plaqAlpha (N + 1) x ^ 2 - plaqW N x / x + plaqW N x ^ 2) *
      plaqD (N + 1) x) := by
    rw [← plaqInt_re_sq μ hx, hS, hA, plaqInt_re μ (F := fun W ↦ W.trace ^ 2)
      (continuous_id.matrix_trace.pow 2),
      plaqInt_re μ hc,
      ← integral_add (hint (F := fun W ↦ W.trace ^ 2) (continuous_id.matrix_trace.pow 2)) (hint hc),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [pow_two]; ring
  have h3 := loop_center μ x
  rw [plaqInt_trace μ hx, ← hS, ← hA] at h3
  have hre := congrArg Complex.re h3
  have him := congrArg Complex.im h3
  have ex : ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [ex, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re,
    Complex.zero_re] at hre
  rw [ex, Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, h1,
    Complex.zero_im, sub_zero, zero_add] at him
  apply Complex.ext
  · rw [Complex.ofReal_re]
    field_simp at h2 hre ⊢
    linear_combination h2 / 2 + hre / 2
  · rw [Complex.ofReal_im]
    exact (mul_eq_zero.1 him).resolve_left (by positivity)

variable (N) in
private theorem D_ne (hx : 0 < x) : ((plaqD (N + 1) x : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (plaqD_pos (N + 1) hx).ne'

/-- `⟨Tr U⟩ = W`. -/
theorem plaqAvg_trace (hx : 0 < x) : plaqAvg μ x trace = plaqW N x := by
  rw [plaqAvg, plaqInt_one, plaqInt_trace μ hx, div_eq_iff (D_ne N hx)]; push_cast; rfl

/-- `⟨(Tr U)²⟩ = W² + 1 - α_N² - 2 W / x`. -/
theorem plaqAvg_trace_sq (hx : 0 < x) : plaqAvg μ x (fun W ↦ W.trace ^ 2) =
    (plaqW N x ^ 2 + 1 - plaqAlpha (N + 1) x ^ 2 - 2 * plaqW N x / x : ℝ) := by
  rw [plaqAvg, plaqInt_one, plaqInt_trace_sq μ hx, div_eq_iff (D_ne N hx)]; push_cast; rfl

/-- **Eq. (2.7) of arXiv:1707.09625**: `⟨Tr U²⟩ = N - (2 N / x) ⟨Tr U⟩`. -/
theorem plaqAvg_sq (hx : 0 < x) : plaqAvg μ x (fun W ↦ (W * W).trace) =
    (N + 1) - 2 * (N + 1) / x * plaqAvg μ x trace := by
  have h := loop_one μ x
  have hD := D_ne N hx
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [plaqAvg, plaqAvg]
  rw [plaqInt_one] at h ⊢
  push_cast at h
  field_simp
  linear_combination 2 * h

/-- `⟨Tr U³⟩ = ⟨Tr U⟩ - (2 / x)(N ⟨Tr U²⟩ + ⟨(Tr U)²⟩)`. -/
theorem plaqAvg_cube (hx : 0 < x) : plaqAvg μ x (fun W ↦ (W * (W * W)).trace) =
    plaqAvg μ x trace - 2 / x * ((N + 1) * plaqAvg μ x (fun W ↦ (W * W).trace) +
      plaqAvg μ x fun W ↦ W.trace ^ 2) := by
  have h := loop_two μ x
  have hD := D_ne N hx
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [plaqAvg]
  rw [plaqInt_one]
  push_cast at h
  field_simp
  linear_combination 2 * h

/-- `⟨Tr U Tr U²⟩ = N ⟨Tr U⟩ - (2 / x)(N ⟨(Tr U)²⟩ + ⟨Tr U²⟩)`. -/
theorem plaqAvg_pair (hx : 0 < x) : plaqAvg μ x (fun W ↦ W.trace * (W * W).trace) =
    (N + 1) * plaqAvg μ x trace - 2 / x * ((N + 1) * plaqAvg μ x (fun W ↦ W.trace ^ 2) +
      plaqAvg μ x fun W ↦ (W * W).trace) := by
  have h := loop_pair μ x
  have hD := D_ne N hx
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [plaqAvg]
  rw [plaqInt_one]
  push_cast at h
  field_simp
  linear_combination 2 * h

/-- `Y = (1 - α_N²)(1 + α_{N+1} α_{N-1})`, so that `⟨Tr U⟩ = (x / 2) Y`. -/
noncomputable def plaqY (N : ℕ) (x : ℝ) : ℝ :=
  (1 - plaqAlpha (N + 1) x ^ 2) * (1 + plaqAlpha (N + 2) x * plaqAlpha N x)

/-- `⟨Tr U³⟩` by reflection coefficients, at `x = N g`. -/
theorem plaqAvg_cube_eq {g : ℝ} (hg : 0 < g) :
    plaqAvg μ ((N + 1) * g) (fun W ↦ (W * (W * W)).trace) / (N + 1) =
      (g / 2 * ((1 - plaqY N ((N + 1) * g)) * (plaqY N ((N + 1) * g) - 4 * (1 / g) ^ 2) -
        4 * (1 / ((N + 1) * g)) ^ 2 * (1 - plaqAlpha (N + 1) ((N + 1) * g) ^ 2 -
          plaqY N ((N + 1) * g))) : ℝ) := by
  have hx : 0 < ((N : ℝ) + 1) * g := by positivity
  have hW : plaqW N ((N + 1) * g) = (N + 1) * g / 2 * plaqY N ((N + 1) * g) := by
    rw [plaqW, plaqY]; ring
  have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [plaqAvg_cube μ hx, plaqAvg_sq μ hx, plaqAvg_trace μ hx, plaqAvg_trace_sq μ hx, hW]
  push_cast
  field_simp
  ring

/-- `⟨Tr U Tr U²⟩ - ⟨Tr U⟩⟨Tr U²⟩` by reflection coefficients, at `x = N g`. -/
theorem plaqAvg_pair_eq {g : ℝ} (hg : 0 < g) :
    plaqAvg μ ((N + 1) * g) (fun W ↦ W.trace * (W * W).trace) -
      plaqAvg μ ((N + 1) * g) trace * plaqAvg μ ((N + 1) * g) (fun W ↦ (W * W).trace) =
      (-2 / g * (2 - plaqAlpha (N + 1) ((N + 1) * g) ^ 2 - 2 * plaqY N ((N + 1) * g)) : ℝ) := by
  have hx : 0 < ((N : ℝ) + 1) * g := by positivity
  have hW : plaqW N ((N + 1) * g) = (N + 1) * g / 2 * plaqY N ((N + 1) * g) := by
    rw [plaqW, plaqY]; ring
  have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [plaqAvg_pair μ hx, plaqAvg_sq μ hx, plaqAvg_trace μ hx, plaqAvg_trace_sq μ hx, hW]
  push_cast
  field_simp
  ring

end LGT.OneLink
