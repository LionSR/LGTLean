/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The decay caused by classical white noise

Classical noise sources `ξ_a(t)` coupled to Hermitian operators `G_a` by
`√(2κ) Σ_a ξ_a(t) G_a` give, on average, a decay of the amplitudes with the rate `κ Σ_a G_a²`. This
is the mechanism of the protection of a gauge symmetry by noise, in which the `G_a` generate the
gauge transformations.

For independent white noises the integrals `W_a = ∫₀ᵗ ξ_a` are independent Gaussian variables of
mean zero and variance `v t`, where `v` is the normalization `⟨ξ_a(t) ξ_a(t')⟩ = v δ(t - t')`; the
usual one is `v = 1`. Two statements are proved.

* For commuting `G_a`, diagonal in a common basis, and a Hamiltonian `H` that commutes with them,
  the average of the evolution operator `exp(-i t H) exp(-i √(2κ) Σ_a W_a G_a)` is
  `exp(-i t H_eff)`, `H_eff = H - i κ v Σ_a G_a²`, for every time
  (`ManyBody.integral_noisyEvolution`).
* For arbitrary matrices `G_a`, commuting or not, the second moment of `√(2κ) Σ_a W_a G_a` is
  `2 κ v t Σ_a G_a²` (`ManyBody.integral_noise_mul_noise`), so that the second-order term of the
  average is the same `-κ v t Σ_a G_a²`.

**Local fix (power of the rate):** arXiv:1911.00003, line 999, prints the effective Hamiltonian
with `-i κ² Σ G²` for the coupling `√(2κ) Σ ξ G` of line 995. No normalization of the noise that is
independent of `κ` gives this (`ManyBody.noise_rate_ne_sq`). See
`docs/paper-gaps/qtflag19_noise_rate.tex`.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.noiseLaw` — the law of the integrated noises.
* `ManyBody.noisePhase` — the unitary `exp(-i √(2κ) Σ_a W_a G_a)` in the common eigenbasis.
* `ManyBody.dampedHamiltonian` — `H - i r Σ_a G_a²`.

## Main results

* `ManyBody.integral_noisyEvolution`, `ManyBody.integral_noise_mul_noise`,
  `ManyBody.noise_rate_ne_sq`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal

noncomputable section

namespace ManyBody

variable {ι S : Type*} [Fintype ι]

/-- The law of the integrals over the time `t` of independent white noises of the strength `v`:
independent Gaussian variables with mean zero and variance `v t`. -/
def noiseLaw (ι : Type*) [Fintype ι] (v t : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 (v * t)

/-- The operator `exp(-i √(2κ) Σ_a w_a G_a)` for the diagonal operators `G_a` with the eigenvalues
`g a s`. -/
def noisePhase [DecidableEq S] (g : ι → S → ℝ) (κ : ℝ) (w : ι → ℝ) : Matrix S S ℂ :=
  diagonal fun s ↦ Complex.exp (-Complex.I * (√(2 * κ) * ∑ a, w a * g a s : ℝ))

/-- The operator `H - i r Σ_a G_a²`. -/
def dampedHamiltonian [Fintype S] [DecidableEq S] (H : Matrix S S ℂ) (g : ι → S → ℝ) (r : ℝ) :
    Matrix S S ℂ :=
  H - (Complex.I * r) • ∑ a, diagonal (fun s ↦ (g a s : ℂ)) ^ 2

/-- The average of the phase of one source. -/
theorem integral_phase (v t : ℝ≥0) {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) :
    ∫ w, Complex.exp (-Complex.I * (√(2 * κ) * (w * x) : ℝ)) ∂gaussianReal 0 (v * t) =
      Complex.exp (-(κ * v * t * x ^ 2 : ℝ)) := by
  have h := charFun_gaussianReal (μ := 0) (v := v * t) (-(√(2 * κ) * x))
  rw [charFun_apply_real] at h
  have h1 : ∀ w : ℝ, Complex.exp (-Complex.I * (√(2 * κ) * (w * x) : ℝ)) =
      Complex.exp ((-(√(2 * κ) * x) : ℝ) * w * Complex.I) := fun w ↦ by
    congr 1
    push_cast
    ring
  simp_rw [h1]
  rw [h]
  congr 1
  have h2 : ((√(2 * κ) : ℝ) : ℂ) ^ 2 = 2 * κ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  push_cast
  linear_combination (-(v * t * x ^ 2 : ℂ) / 2) * h2

/-- The average of the phases of all sources in a joint eigenvector. -/
theorem integral_noisePhase_diag (g : ι → S → ℝ) (v t : ℝ≥0) {κ : ℝ} (hκ : 0 ≤ κ) (s : S) :
    ∫ w, Complex.exp (-Complex.I * (√(2 * κ) * ∑ a, w a * g a s : ℝ)) ∂noiseLaw ι v t =
      Complex.exp (-(κ * v * t * ∑ a, g a s ^ 2 : ℝ)) := by
  have h : ∀ w : ι → ℝ, Complex.exp (-Complex.I * (√(2 * κ) * ∑ a, w a * g a s : ℝ)) =
      ∏ a, Complex.exp (-Complex.I * (√(2 * κ) * (w a * g a s) : ℝ)) := fun w ↦ by
    rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum, ← mul_sum]
  simp_rw [h]
  rw [noiseLaw, integral_fintype_prod_eq_prod
    (f := fun a x ↦ Complex.exp (-Complex.I * (√(2 * κ) * (x * g a s) : ℝ))),
    prod_congr rfl fun a _ ↦ integral_phase v t hκ (g a s), ← Complex.exp_sum]
  congr 1
  push_cast
  rw [sum_neg_distrib, mul_sum]

/-- **The average of the noisy evolution** is the evolution with the non-Hermitian Hamiltonian
`H - i κ v Σ_a G_a²`, entry by entry, for every time `t`, commuting `G_a` and every `H` that
commutes with them. Source: arXiv:1911.00003, lines 993–1000, where the rate is printed as `κ²`. -/
theorem integral_noisyEvolution [Fintype S] [DecidableEq S] {H : Matrix S S ℂ} {g : ι → S → ℝ}
    (hH : ∀ a, Commute H (diagonal fun s ↦ (g a s : ℂ))) (v t : ℝ≥0) {κ : ℝ} (hκ : 0 ≤ κ)
    (r s : S) :
    ∫ w, (NormedSpace.exp ((-Complex.I * t) • H) * noisePhase g κ w) r s ∂noiseLaw ι v t =
      NormedSpace.exp ((-Complex.I * t) • dampedHamiltonian H g (κ * v)) r s := by
  simp only [noisePhase, mul_diagonal]
  rw [integral_const_mul, integral_noisePhase_diag g v t hκ, dampedHamiltonian, smul_sub,
    sub_eq_add_neg, Matrix.exp_add_of_commute]
  · have h : -((-Complex.I * t) • (Complex.I * (κ * v : ℝ)) •
        ∑ a, diagonal (fun s ↦ (g a s : ℂ)) ^ 2) =
        diagonal fun s ↦ (-(κ * v * t * ∑ a, g a s ^ 2 : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_pow, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply,
          diagonal_apply_eq, smul_eq_mul, Pi.pow_apply]
        push_cast
        linear_combination (t * κ * v * ∑ a, (g a i : ℂ) ^ 2) * Complex.I_mul_I
      · simp [diagonal_pow, Matrix.sum_apply, hij]
    rw [h, Matrix.exp_diagonal, mul_diagonal, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  · refine (((Commute.sum_right _ _ _ fun a _ ↦ (hH a).pow_right 2).smul_right _).smul_right
      _).neg_right.smul_left _

/-- The second moments of the integrated noises. -/
theorem integrable_and_integral_mul [DecidableEq ι] (v t : ℝ≥0) (a b : ι) :
    Integrable (fun w : ι → ℝ ↦ w a * w b) (noiseLaw ι v t) ∧
      ∫ w, w a * w b ∂noiseLaw ι v t = if a = b then (v * t : ℝ) else 0 := by
  set μ := gaussianReal 0 (v * t) with hμ
  set f : ι → ℝ → ℝ := fun c x ↦ (if c = a then x else 1) * if c = b then x else 1 with hf
  have hprod : (fun w : ι → ℝ ↦ w a * w b) = fun w ↦ ∏ c, f c (w c) := by
    funext w
    simp only [hf, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have h1 : Integrable (fun x : ℝ ↦ x) μ :=
    (memLp_id_gaussianReal (μ := 0) (v := v * t) 1).integrable le_rfl
  have h2 : Integrable (fun x : ℝ ↦ x * x) μ := by
    simpa [pow_two] using (memLp_id_gaussianReal (μ := 0) (v := v * t) 2).integrable_sq
  have hint : ∀ c, Integrable (f c) μ := fun c ↦ by
    by_cases ha : c = a <;> by_cases hb : c = b <;> simp only [hf, ha, hb, ite_true, ite_false]
    · subst ha
      subst hb
      simpa using h2
    · simpa [show a ≠ b from fun h ↦ hb (ha.trans h)] using h1
    · simpa [show b ≠ a from fun h ↦ ha (hb.trans h)] using h1
    · simp
  have hm : ∫ x, x ∂μ = 0 := integral_id_gaussianReal
  have hv : ∫ x, x * x ∂μ = v * t := by
    have h := variance_id_gaussianReal (μ := 0) (v := v * t)
    rw [variance_eq_integral aemeasurable_id] at h
    simpa [hm, pow_two, hμ] using h
  rw [hprod, noiseLaw]
  refine ⟨Integrable.fintype_prod hint, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, prod_eq_single a (fun c _ hc ↦ by simp [hf, hc]) (by simp), ← hv]
    simp only [hf, hμ, ite_true]
  · rw [ite_eq_right hab]
    refine prod_eq_zero (mem_univ a) ?_
    simp [hf, hab]

/-- **The second moment of the noise**, for operators `G_a` that need not commute:
`2 κ v t Σ_a G_a²`. -/
theorem integral_noise_mul_noise [Fintype S] (G : ι → Matrix S S ℂ) (v t : ℝ≥0) {κ : ℝ}
    (hκ : 0 ≤ κ) (r s : S) :
    ∫ w, ((∑ a, ((√(2 * κ) * w a : ℝ) : ℂ) • G a) * ∑ a, ((√(2 * κ) * w a : ℝ) : ℂ) • G a) r s
        ∂noiseLaw ι v t =
      ((2 * κ * v * t : ℝ) • ∑ a, G a * G a) r s := by
  classical
  have h2 : √(2 * κ) * √(2 * κ) = 2 * κ := Real.mul_self_sqrt (by positivity)
  have h : ∀ w : ι → ℝ, ((∑ a, ((√(2 * κ) * w a : ℝ) : ℂ) • G a) *
      ∑ a, ((√(2 * κ) * w a : ℝ) : ℂ) • G a) r s =
        ∑ a, ∑ b, ((w a * w b : ℝ) : ℂ) * (2 * κ * (G a * G b) r s) := fun w ↦ by
    simp only [sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    have h3 : ((√(2 * κ) : ℝ) : ℂ) * ((√(2 * κ) : ℝ) : ℂ) = 2 * κ := by
      rw [← Complex.ofReal_mul, h2]
      push_cast
      rfl
    push_cast
    linear_combination (w a * w b * (G a * G b) r s : ℂ) * h3
  have hi : ∀ a b, Integrable (fun w : ι → ℝ ↦
      ((w a * w b : ℝ) : ℂ) * (2 * κ * (G a * G b) r s)) (noiseLaw ι v t) := fun a b ↦
    (integrable_and_integral_mul v t a b).1.ofReal.mul_const _
  simp_rw [h]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
  rw [sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hi a b]
  have hE : ∀ a b, ∫ w, ((w a * w b : ℝ) : ℂ) * (2 * κ * (G a * G b) r s) ∂noiseLaw ι v t =
      ((if a = b then (v * t : ℝ) else 0 : ℝ) : ℂ) * (2 * κ * (G a * G b) r s) := fun a b ↦ by
    rw [integral_mul_const, integral_complex_ofReal, (integrable_and_integral_mul v t a b).2]
  rw [sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ hE a b]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]
  rw [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  push_cast
  ring

/-- **The rate is linear in `κ`**: no normalization `v` of the noise that does not depend on `κ`
turns the average decay of an amplitude with `Σ_a G_a² ≠ 0` into the one with the rate `κ²`, the
one printed in arXiv:1911.00003, line 999. -/
theorem noise_rate_ne_sq (g : ι → S → ℝ) {t : ℝ≥0} (ht : 0 < t) {s : S} (hs : ∃ a, g a s ≠ 0)
    (v : ℝ≥0) :
    ¬∀ κ : ℝ, 0 < κ →
      ∫ w, Complex.exp (-Complex.I * (√(2 * κ) * ∑ a, w a * g a s : ℝ)) ∂noiseLaw ι v t =
        Complex.exp (-(κ ^ 2 * t * ∑ a, g a s ^ 2 : ℝ)) := by
  intro h
  obtain ⟨a, ha⟩ := hs
  have hpos : 0 < ∑ a, g a s ^ 2 :=
    sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨a, mem_univ a, by positivity⟩
  have key : ∀ κ : ℝ, 0 < κ → (v : ℝ) = κ := fun κ hκ ↦ by
    have h1 := h κ hκ
    rw [integral_noisePhase_diag g v t hκ.le] at h1
    have h2 : Real.exp (-(κ * v * t * ∑ a, g a s ^ 2)) =
        Real.exp (-(κ ^ 2 * t * ∑ a, g a s ^ 2)) := by
      exact_mod_cast h1
    have h3 := neg_injective (Real.exp_injective h2)
    have ht' : (0 : ℝ) < t := ht
    have h4 : κ * (t * ∑ a, g a s ^ 2) * (v - κ) = 0 := by linear_combination h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by positivity))
  have h1 := key 1 one_pos
  have h2 := key 2 two_pos
  linarith

end ManyBody

end
