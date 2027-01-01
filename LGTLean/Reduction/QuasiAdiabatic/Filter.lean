/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AveragedEvolution
import LGTLean.Reduction.HeisenbergPicture
import QICLean.Analysis.Calculus.Kernel

/-!
# The generator of the quasi-adiabatic flow

For self-adjoint elements `H` and `V` of a C⋆-algebra and the centred Gaussian measure `γ` of
standard deviation `σ`, the generator of the quasi-adiabatic flow is

`K = ∫ dγ(x) ∫_0^x dt e^{itH} V e^{-itH}` (`ManyBody.quasiAdiabaticGenerator`).

* It is self-adjoint, of norm at most `σ ‖V‖`, linear in `V`, and commutes with everything that
  commutes with `H` and `V`; a conserved term added to `H` does not change it.
* `i [H, K] = Ṽ - V` with the Gaussian average `Ṽ` of the evolution of `V`
  (`ManyBody.I_smul_lie_quasiAdiabaticGenerator`), so that `K` is a solution of `i [H, K] = -V` up
  to a term whose matrix elements between energies at the distance `ω` have the factor
  `e^{-σ² ω² / 2}`.
* The generators for two Hamiltonians are compared through their evolutions
  (`ManyBody.norm_quasiAdiabaticGenerator_sub_le_moment`), which gives the locality of `K` in
  `LGTLean/Reduction/QuasiAdiabatic/Locality.lean`.

The flow, with a Gaussian filter, is that of Hastings and Wen, arXiv:cond-mat/0503554 (`zl7.tex`,
lines 820–860). The explicit bounds are the library's own. For a filter of compact support
in the energy and the flow for Hamiltonians with terms of bounded norm see
`LGTLean/Net/SpectralFlow/`.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {H H' V V' B : 𝒜} {σ : ℝ≥0}

/-! ### The integral of the evolution -/

/-- The integral `∫_0^x e^{itH} V e^{-itH} dt` of the evolution of `V`. -/
def evolutionIntegral (H V : 𝒜) (x : ℝ) : 𝒜 :=
  ∫ t in (0 : ℝ)..x, conjEvolution H t V

theorem intervalIntegrable_conjEvolution (H V : 𝒜) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ conjEvolution H t V) volume a b :=
  (continuous_conjEvolution H V).intervalIntegrable a b

theorem hasDerivAt_evolutionIntegral (H V : 𝒜) (x : ℝ) :
    HasDerivAt (evolutionIntegral H V) (conjEvolution H x V) x :=
  ((continuous_conjEvolution H V).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem continuous_evolutionIntegral (H V : 𝒜) : Continuous (evolutionIntegral H V) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_evolutionIntegral H V x).continuousAt

theorem norm_evolutionIntegral_le (hH : IsSelfAdjoint H) (V : 𝒜) (x : ℝ) :
    ‖evolutionIntegral H V x‖ ≤ |x| * ‖V‖ := by
  have h1 : ‖∫ t in (0 : ℝ)..x, conjEvolution H t V‖ ≤ ‖V‖ * |x - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ (norm_conjEvolution hH t V).le
  rwa [sub_zero, mul_comm] at h1

/-- Left and right multiplication pass through the integral. -/
theorem lie_evolutionIntegral (B H V : 𝒜) (x : ℝ) :
    ⁅B, evolutionIntegral H V x⁆ = ∫ t in (0 : ℝ)..x, ⁅B, conjEvolution H t V⁆ := by
  have hf := continuous_conjEvolution H V
  have h3 := (ContinuousLinearMap.mul ℝ 𝒜 B).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 x)
  have h4 := ((ContinuousLinearMap.mul ℝ 𝒜).flip B).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 x)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h3 h4
  simp only [Ring.lie_def, evolutionIntegral]
  exact ((intervalIntegral.integral_sub ((continuous_const.mul hf).intervalIntegrable _ _)
    ((hf.mul continuous_const).intervalIntegrable _ _)).trans (congrArg₂ _ h3 h4)).symm

/-- `i [H, ∫_0^x e^{itH} V e^{-itH} dt] = e^{ixH} V e^{-ixH} - V`. -/
theorem I_smul_lie_evolutionIntegral (H V : 𝒜) (x : ℝ) :
    Complex.I • ⁅H, evolutionIntegral H V x⁆ = conjEvolution H x V - V := by
  have hc : Continuous fun t ↦ Complex.I • ⁅H, conjEvolution H t V⁆ := by
    have := continuous_conjEvolution H V
    simp only [Ring.lie_def]
    fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_conjEvolution_const H V t) (hc.intervalIntegrable 0 x)
  rw [lie_evolutionIntegral, ← intervalIntegral.integral_smul, h1, conjEvolution_zero]

/-! ### The Gaussian weight -/

theorem integrable_abs_gaussianReal (h : ℝ≥0) : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 h) :=
  (memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := h) 1)).abs

theorem integral_abs_gaussianReal_sq_le (σ : ℝ≥0) : ∫ x, |x| ∂gaussianReal 0 (σ ^ 2) ≤ σ := by
  refine (GaussianFilter.integral_abs_gaussianReal_le (σ ^ 2)).trans (le_of_eq ?_)
  exact Real.sqrt_sq σ.2

theorem integrable_exp_mul_abs_gaussianReal (h : ℝ≥0) (w : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (w * |x|)) (gaussianReal 0 h) :=
  integrable_exp_mul_abs (integrable_exp_mul_gaussianReal w) (integrable_exp_mul_gaussianReal (-w))

/-- `∫ e^{w |x|} dγ(x) ≤ 2 e^{w² σ² / 2}` for `w ≥ 0`. -/
theorem integral_exp_mul_abs_gaussianReal_le (σ : ℝ≥0) (w : ℝ) :
    ∫ x, Real.exp (w * |x|) ∂gaussianReal 0 (σ ^ 2) ≤ 2 * Real.exp ((w * σ) ^ 2 / 2) := by
  have h1 : ∀ w : ℝ, ∫ x, Real.exp (w * x) ∂gaussianReal 0 (σ ^ 2) =
      Real.exp ((w * σ) ^ 2 / 2) := fun w ↦ by
    have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := σ ^ 2)) w
    simp only [mgf, id] at h2
    rw [h2]
    push_cast
    congr 1
    ring
  have h3 : ∀ x : ℝ, Real.exp (w * |x|) ≤ Real.exp (w * x) + Real.exp (-w * x) := fun x ↦ by
    rcases abs_choice x with hx | hx
    · rw [hx]
      linarith [Real.exp_pos (-w * x)]
    · rw [hx, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (w * x)]
  refine (integral_mono (integrable_exp_mul_abs_gaussianReal _ w)
    ((integrable_exp_mul_gaussianReal w).add (integrable_exp_mul_gaussianReal (-w))) h3).trans ?_
  have h4 := integral_add (μ := gaussianReal 0 (σ ^ 2))
    (integrable_exp_mul_gaussianReal w) (integrable_exp_mul_gaussianReal (-w))
  refine (h4.trans ?_).le
  rw [h1, h1, neg_mul, neg_sq, two_mul]

/-- **The absolute moments of a Gaussian**: `∫ (w |x|)^m dγ(x) / m! ≤ 2 q^m e^{(w σ / q)² / 2}` for
every `q > 0`. The bound decays exponentially in `m`, at any rate. -/
theorem integral_pow_abs_gaussianReal_le (σ : ℝ≥0) {w q : ℝ} (hw : 0 ≤ w) (hq : 0 < q) (m : ℕ) :
    w ^ m * (∫ x, |x| ^ m ∂gaussianReal 0 (σ ^ 2)) / m.factorial ≤
      2 * q ^ m * Real.exp ((w / q * σ) ^ 2 / 2) := by
  have h3 : Integrable (fun x : ℝ ↦ |x| ^ m) (gaussianReal 0 (σ ^ 2)) := by
    simpa using (memLp_id_gaussianReal' (μ := 0) (v := σ ^ 2) (m : ENNReal)
      (by simp)).integrable_norm_pow'
  have h1 : ∀ x : ℝ, w ^ m * |x| ^ m / m.factorial ≤ q ^ m * Real.exp (w / q * |x|) := fun x ↦ by
    have h2 := Real.pow_div_factorial_le_exp (w / q * |x|) (by positivity) m
    calc w ^ m * |x| ^ m / m.factorial = q ^ m * ((w / q * |x|) ^ m / m.factorial) := by
          rw [mul_pow, div_pow]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 := integral_mono ((h3.const_mul (w ^ m)).div_const (m.factorial : ℝ))
    ((integrable_exp_mul_abs_gaussianReal (σ ^ 2) (w / q)).const_mul (q ^ m)) h1
  rw [integral_div, integral_const_mul, integral_const_mul] at h4
  refine h4.trans ?_
  have h5 := mul_le_mul_of_nonneg_left (integral_exp_mul_abs_gaussianReal_le σ (w / q))
    (by positivity : 0 ≤ q ^ m)
  linarith

theorem integrable_conjEvolution_gaussianReal (hH : IsSelfAdjoint H) (V : 𝒜) (h : ℝ≥0) :
    Integrable (fun x ↦ conjEvolution H x V) (gaussianReal 0 h) :=
  (integrable_const ‖V‖).mono' (continuous_conjEvolution H V).aestronglyMeasurable
    (.of_forall fun x ↦ (norm_conjEvolution hH x V).le)

theorem integrable_evolutionIntegral (hH : IsSelfAdjoint H) (V : 𝒜) (h : ℝ≥0) :
    Integrable (evolutionIntegral H V) (gaussianReal 0 h) :=
  ((integrable_abs_gaussianReal h).mul_const ‖V‖).mono'
    (continuous_evolutionIntegral H V).aestronglyMeasurable
    (.of_forall fun x ↦ norm_evolutionIntegral_le hH V x)

/-- **The Gaussian average of the evolution**, `∫ e^{ixH} V e^{-ixH} dγ(x)`, with the centred
Gaussian measure `γ` of standard deviation `σ`. Between eigenvectors of `H` with the energies `E`
and `E'` it has the matrix elements of `V`, multiplied by `e^{-σ² (E - E')² / 2}`. -/
def gaussianAverage (σ : ℝ≥0) (H V : 𝒜) : 𝒜 :=
  ∫ x, conjEvolution H x V ∂gaussianReal 0 (σ ^ 2)

/-- **The generator of the quasi-adiabatic flow**, `∫ dγ(x) ∫_0^x dt e^{itH} V e^{-itH}`, with the
centred Gaussian measure `γ` of standard deviation `σ`. Between eigenvectors of `H` with the
energies `E` and `E'` it has the matrix elements of `V`, multiplied by `i (1 - e^{-σ² ω² / 2}) / ω`,
`ω = E - E'`. -/
def quasiAdiabaticGenerator (σ : ℝ≥0) (H V : 𝒜) : 𝒜 :=
  ∫ x, evolutionIntegral H V x ∂gaussianReal 0 (σ ^ 2)

/-- **The norm of the generator** is at most `σ ‖V‖`. -/
theorem norm_quasiAdiabaticGenerator_le (σ : ℝ≥0) (hH : IsSelfAdjoint H) (V : 𝒜) :
    ‖quasiAdiabaticGenerator σ H V‖ ≤ σ * ‖V‖ := by
  refine (norm_integral_le_of_norm_le ((integrable_abs_gaussianReal _).mul_const ‖V‖)
    (.of_forall fun x ↦ norm_evolutionIntegral_le hH V x)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (integral_abs_gaussianReal_sq_le σ) (norm_nonneg V)

/-- The commutator with a fixed element passes through the Gaussian integral. -/
theorem lie_quasiAdiabaticGenerator (B : 𝒜) (hH : IsSelfAdjoint H) (V : 𝒜) :
    ⁅B, quasiAdiabaticGenerator σ H V⁆ =
      ∫ x, ⁅B, evolutionIntegral H V x⁆ ∂gaussianReal 0 (σ ^ 2) := by
  have hf := integrable_evolutionIntegral hH V (σ ^ 2)
  simp only [Ring.lie_def, quasiAdiabaticGenerator]
  exact ((integral_sub (hf.const_mul' B) (hf.mul_const' B)).trans (congrArg₂ _
    (integral_const_mul_of_integrable hf) (integral_mul_const_of_integrable hf))).symm

/-- **The equation of the generator**: `i [H, K] = Ṽ - V` with the Gaussian average `Ṽ` of the
evolution of `V`. -/
theorem I_smul_lie_quasiAdiabaticGenerator (hH : IsSelfAdjoint H) (V : 𝒜) :
    Complex.I • ⁅H, quasiAdiabaticGenerator σ H V⁆ = gaussianAverage σ H V - V := by
  rw [lie_quasiAdiabaticGenerator H hH, ← integral_smul]
  simp only [I_smul_lie_evolutionIntegral]
  rw [integral_sub (integrable_conjEvolution_gaussianReal hH V _) (integrable_const V),
    integral_const, probReal_univ, one_smul, gaussianAverage]

theorem isSelfAdjoint_evolutionIntegral (hH : IsSelfAdjoint H) (hV : IsSelfAdjoint V) (x : ℝ) :
    IsSelfAdjoint (evolutionIntegral H V x) := by
  have h2 := (starL' ℝ (A := 𝒜) : 𝒜 →L[ℝ] 𝒜).intervalIntegral_comp_comm
    (intervalIntegrable_conjEvolution H V 0 x)
  refine h2.symm.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
  exact (star_conjEvolution hH t V).trans (by rw [hV.star_eq])

/-- **The generator is self-adjoint.** -/
theorem isSelfAdjoint_quasiAdiabaticGenerator (σ : ℝ≥0) (hH : IsSelfAdjoint H)
    (hV : IsSelfAdjoint V) : IsSelfAdjoint (quasiAdiabaticGenerator σ H V) := by
  have h2 := (starL' ℝ (A := 𝒜) : 𝒜 →L[ℝ] 𝒜).integral_comp_comm
    (integrable_evolutionIntegral hH V (σ ^ 2))
  refine h2.symm.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
  exact (isSelfAdjoint_evolutionIntegral hH hV x).star_eq

/-- **The symmetries of the generator**: an element that commutes with `H` and with `V` commutes
with the generator. -/
theorem commute_quasiAdiabaticGenerator (σ : ℝ≥0) (hH : IsSelfAdjoint H) (hBH : Commute B H)
    (hBV : Commute B V) : Commute B (quasiAdiabaticGenerator σ H V) := by
  have h1 : ∀ x, ⁅B, evolutionIntegral H V x⁆ = 0 := fun x ↦ by
    rw [lie_evolutionIntegral]
    refine intervalIntegral.integral_zero_ae (.of_forall fun t _ ↦ ?_)
    rw [Ring.lie_def, (commute_conjEvolution_of_commute hBH hBV t).eq, sub_self]
  have h2 := lie_quasiAdiabaticGenerator (σ := σ) B hH V
  simp only [h1, integral_zero] at h2
  rwa [Ring.lie_def, sub_eq_zero] at h2

/-- **Conserved terms do not contribute to the generator**: a self-adjoint element that commutes
with `H` and `V` can be added to `H`. -/
theorem quasiAdiabaticGenerator_add_of_commute (σ : ℝ≥0) {W : 𝒜} (hWH : Commute W H)
    (hWV : Commute W V) :
    quasiAdiabaticGenerator σ (W + H) V = quasiAdiabaticGenerator σ H V := by
  have h1 : evolutionIntegral (W + H) V = evolutionIntegral H V := funext fun x ↦
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [add_comm]
      exact conjEvolution_add_eq (fun s ↦ commute_conjEvolution_of_commute hWH hWV s) t
  rw [quasiAdiabaticGenerator, h1, quasiAdiabaticGenerator]

theorem evolutionIntegral_sum {K : Type*} (F : Finset K) (H : 𝒜) (V : K → 𝒜) (x : ℝ) :
    evolutionIntegral H (∑ k ∈ F, V k) x = ∑ k ∈ F, evolutionIntegral H (V k) x := by
  simp only [evolutionIntegral]
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦ intervalIntegrable_conjEvolution H (V k) 0 x]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [conjEvolution, Finset.mul_sum, Finset.sum_mul]

/-- **The generator of a sum of terms** is the sum of the generators of the terms. -/
theorem quasiAdiabaticGenerator_sum {K : Type*} (F : Finset K) (hH : IsSelfAdjoint H)
    (V : K → 𝒜) : quasiAdiabaticGenerator σ H (∑ k ∈ F, V k) =
      ∑ k ∈ F, quasiAdiabaticGenerator σ H (V k) := by
  simp only [quasiAdiabaticGenerator, evolutionIntegral_sum]
  exact integral_finsetSum F fun k _ ↦ integrable_evolutionIntegral hH (V k) _

/-! ### Dependence on the Hamiltonian -/

/-- **The comparison of two evolutions.** If `‖[H' - H, e^{isH'} V e^{-isH'}]‖ ≤ c |s|^n` for all
`s`, then the evolutions of `V` under `H'` and `H` for the time `t` differ by at most
`c |t|^{n+1} / (n+1)`. -/
theorem norm_conjEvolution_sub_conjEvolution_le (hH : IsSelfAdjoint H) (H' V : 𝒜) {c : ℝ} {n : ℕ}
    (h : ∀ s, ‖⁅H' - H, conjEvolution H' s V⁆‖ ≤ c * |s| ^ n) (t : ℝ) :
    ‖conjEvolution H' t V - conjEvolution H t V‖ ≤ c * (|t| ^ (n + 1) / (n + 1)) := by
  have hderiv : ∀ s, HasDerivAt (fun s ↦ conjEvolution (-H) s (conjEvolution H' s V))
      (conjEvolution (-H) s (Complex.I • ⁅H' - H, conjEvolution H' s V⁆)) s := fun s ↦ by
    refine (hasDerivAt_conjEvolution (-H) (hasDerivAt_conjEvolution_const H' V s)).congr_deriv ?_
    congr 1
    rw [← smul_add]
    simp only [Ring.lie_def]
    noncomm_ring
  have h1 := LGT.norm_sub_le_of_norm_deriv_le_pow hderiv (c := c) (n := n) (fun s ↦ by
    rw [norm_conjEvolution hH.neg, norm_smul, Complex.norm_I, one_mul]
    exact h s) t
  rw [conjEvolution_zero, conjEvolution_zero] at h1
  have h2 : conjEvolution (-H) t (conjEvolution H t V) = V := by
    rw [← conjEvolution_neg, conjEvolution_neg_conjEvolution]
  rwa [← congrArg norm (congrArg (_ - ·) h2), ← conjEvolution_sub, norm_conjEvolution hH.neg] at h1

/-- **The comparison of two generators** with the same `V`: if the evolutions of `V` under `H'` and
`H` differ by at most `c |t|^n` at the time `t`, then the generators differ by at most
`c ∫ |x|^{n+1} dγ(x) / (n+1)`. -/
theorem norm_quasiAdiabaticGenerator_sub_le_moment (hH : IsSelfAdjoint H) (hH' : IsSelfAdjoint H')
    (V : 𝒜) {c : ℝ} {n : ℕ}
    (h : ∀ t, ‖conjEvolution H' t V - conjEvolution H t V‖ ≤ c * |t| ^ n) :
    ‖quasiAdiabaticGenerator σ H' V - quasiAdiabaticGenerator σ H V‖ ≤
      c * ((∫ x, |x| ^ (n + 1) ∂gaussianReal 0 (σ ^ 2)) / (n + 1)) := by
  have h1 : ∀ x, ‖evolutionIntegral H' V x - evolutionIntegral H V x‖ ≤
      c * (|x| ^ (n + 1) / (n + 1)) := fun x ↦ by
    have h2 := LGT.norm_sub_le_of_norm_deriv_le_pow
      (fun s ↦ (hasDerivAt_evolutionIntegral H' V s).sub (hasDerivAt_evolutionIntegral H V s)) h x
    simpa [evolutionIntegral] using h2
  have h3 : Integrable (fun x : ℝ ↦ |x| ^ (n + 1)) (gaussianReal 0 (σ ^ 2)) :=
    (memLp_id_gaussianReal' ((n + 1 : ℕ) : ENNReal) (by simp)).integrable_norm_pow'
  rw [quasiAdiabaticGenerator, quasiAdiabaticGenerator,
    ← integral_sub (integrable_evolutionIntegral hH' V _) (integrable_evolutionIntegral hH V _)]
  refine (norm_integral_le_of_norm_le ((h3.div_const _).const_mul c) (.of_forall h1)).trans ?_
  rw [integral_const_mul, integral_div]

theorem quasiAdiabaticGenerator_sub (hH : IsSelfAdjoint H) (V V' : 𝒜) :
    quasiAdiabaticGenerator σ H (V' - V) =
      quasiAdiabaticGenerator σ H V' - quasiAdiabaticGenerator σ H V := by
  rw [quasiAdiabaticGenerator, quasiAdiabaticGenerator, quasiAdiabaticGenerator,
    ← integral_sub (integrable_evolutionIntegral hH V' _) (integrable_evolutionIntegral hH V _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [evolutionIntegral]
  rw [← intervalIntegral.integral_sub (intervalIntegrable_conjEvolution H V' 0 x)
    (intervalIntegrable_conjEvolution H V 0 x)]
  exact intervalIntegral.integral_congr fun t _ ↦ conjEvolution_sub H t V' V

/-- **The generator depends continuously on the Hamiltonian and on `V`**:
`‖K(H', V') - K(H, V)‖ ≤ σ ‖V' - V‖ + σ² ‖H' - H‖ ‖V‖`. -/
theorem norm_quasiAdiabaticGenerator_sub_le (hH : IsSelfAdjoint H) (hH' : IsSelfAdjoint H')
    (V V' : 𝒜) : ‖quasiAdiabaticGenerator σ H' V' - quasiAdiabaticGenerator σ H V‖ ≤
      σ * ‖V' - V‖ + σ ^ 2 * (‖H' - H‖ * ‖V‖) := by
  have h1 := norm_quasiAdiabaticGenerator_sub_le_moment (σ := σ) hH hH' V
    (c := 2 * ‖H' - H‖ * ‖V‖) (n := 1) fun t ↦ by
      have h2 := norm_conjEvolution_sub_conjEvolution_le hH H' V (c := 2 * ‖H' - H‖ * ‖V‖) (n := 0)
        (fun s ↦ by
          simpa [norm_conjEvolution hH'] using norm_lie_le (H' - H) (conjEvolution H' s V))
        t
      simpa using h2
  have h3 : ∫ x, x ^ 2 ∂gaussianReal 0 (σ ^ 2) = (σ : ℝ) ^ 2 := by
    have h4 := variance_fun_id_gaussianReal (μ := 0) (v := σ ^ 2)
    rw [variance_eq_integral (by fun_prop)] at h4
    simpa using h4
  have h5 : quasiAdiabaticGenerator σ H' V' - quasiAdiabaticGenerator σ H V =
      quasiAdiabaticGenerator σ H' (V' - V) +
        (quasiAdiabaticGenerator σ H' V - quasiAdiabaticGenerator σ H V) := by
    rw [quasiAdiabaticGenerator_sub hH']
    abel
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add (norm_quasiAdiabaticGenerator_le σ hH' _) ?_)
  norm_num at h1
  rw [h3] at h1
  linarith

end ManyBody
