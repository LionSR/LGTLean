/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The modulus of a wave function as a trial state

Let `ψ` be a wave function with values in a finite-dimensional space and `v_i` its derivatives along
fields `i` that generate translations, so that the derivative of `|ψ|²` along `i` is
`2 i Im ⟨ψ, v_i⟩` and `Re ⟨ψ, v_i⟩` is the current of the phase of `ψ`. Pointwise, with weights
`a_i ≥ 0`,

`Σ_i a_i |∇_i |ψ||² ≤ Σ_i a_i |v_i|² - c |ψ|²`  if  `Σ_i a_i (Re ⟨ψ, v_i⟩)² ≥ c |ψ|⁴`:

the trial state `|ψ|` saves at least the kinetic energy of the current. This is the diamagnetic
inequality with the current retained. If only polynomials in `|ψ|²` are admitted as trial states,
the same holds up to a factor `1 + δ` for a polynomial `Q(|ψ|²)` close to `|ψ|`
(`ManyBody.exists_polynomial_sq_near`, `ManyBody.modulus_kinetic_le`).

It is used in `LGTLean/Models/YangMills/ModulusEnergy.lean`. The statements mention no gauge
theory and move to QICLean with the variational principle of `LGTLean/Net/MinMaxValue.lean`.

*Source.* The diamagnetic inequality is standard, for instance Lieb and Loss, *Analysis*, Theorem
7.21. The form with a polynomial is ours.
-/

open Polynomial

namespace ManyBody

/-- Every real polynomial is a derivative. -/
theorem exists_polynomial_derivative_eq (r : ℝ[X]) : ∃ q : ℝ[X], derivative q = r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', derivative_add⟩
  | monomial k c =>
    refine ⟨monomial (k + 1) (c / (k + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    field_simp

/-- **A polynomial close to the square root**: on `[0, M]` its square is close to `t`, and its
derivative is at most that of the square root up to a factor close to one. -/
theorem exists_polynomial_sq_near {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ q : ℝ[X], ∀ t ∈ Set.Icc 0 M,
      |q.eval t ^ 2 - t| ≤ δ ∧ 4 * t * (derivative q).eval t ^ 2 ≤ 1 + δ := by
  -- the square root of `t + ε²`, with an error `η` of the derivative
  obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ^ 2 ≤ δ / 2 :=
    ⟨√(δ / 2), by positivity, (Real.sq_sqrt (by positivity)).le⟩
  set A : ℝ := √(M + ε ^ 2) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η * M * (2 * A + η * M) ≤ δ / 2 ∧
      2 * √M * η * (2 + 2 * √M * η) ≤ δ := by
    have h1 : Filter.Tendsto (fun η : ℝ ↦ η * M * (2 * A + η * M)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      have : Continuous fun η : ℝ ↦ η * M * (2 * A + η * M) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun η : ℝ ↦ 2 * √M * η * (2 + 2 * √M * η))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have : Continuous fun η : ℝ ↦ 2 * √M * η * (2 + 2 * √M * η) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨η, ⟨h, h'⟩, h0⟩ := ((h1.eventually (eventually_le_nhds (half_pos hδ))).and
      (h2.eventually (eventually_le_nhds hδ))).and self_mem_nhdsWithin |>.exists
    exact ⟨η, h0, h, h'⟩
  have hpos : ∀ t ∈ Set.Icc 0 M, 0 < t + ε ^ 2 := fun t ht ↦ by
    have := ht.1
    positivity
  obtain ⟨r, hr⟩ := exists_polynomial_near_of_continuousOn 0 M (fun t ↦ 1 / (2 * √(t + ε ^ 2)))
    (continuousOn_const.div (continuousOn_const.mul
      (ContinuousOn.sqrt (continuousOn_id.add continuousOn_const))) fun t ht ↦
        (mul_pos two_pos (Real.sqrt_pos.2 (hpos t ht))).ne') η hη
  obtain ⟨q₀, hq₀⟩ := exists_polynomial_derivative_eq r
  let q : ℝ[X] := q₀ + C (ε - q₀.eval 0)
  have hqd : derivative q = r := by simp [q, hq₀]
  refine ⟨q, fun t ht ↦ ?_⟩
  have hclose : |q.eval t - √(t + ε ^ 2)| ≤ η * M := by
    have hd : ∀ s ∈ Set.Icc 0 M, HasDerivWithinAt (fun s ↦ q.eval s - √(s + ε ^ 2))
        (r.eval s - 1 / (2 * √(s + ε ^ 2))) (Set.Icc 0 M) s := fun s hs ↦ by
      have h1 := Polynomial.hasDerivAt q s
      rw [hqd] at h1
      exact (h1.sub (((hasDerivAt_id s).add_const (ε ^ 2)).sqrt (hpos s hs).ne')).hasDerivWithinAt
    have h := (convex_Icc 0 M).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun s hs ↦ (hr s hs).le) (Set.left_mem_Icc.2 hM) ht
    have h0 : q.eval 0 - √(0 + ε ^ 2) = 0 := by
      simp [q, Real.sqrt_sq hε.le]
    simp only [h0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 hη.le)
  have hs0 : 0 ≤ √(t + ε ^ 2) := Real.sqrt_nonneg _
  have hsq : √(t + ε ^ 2) ^ 2 = t + ε ^ 2 := Real.sq_sqrt (hpos t ht).le
  constructor
  · have hsA : √(t + ε ^ 2) ≤ A := Real.sqrt_le_sqrt (by linarith [ht.2])
    have h1 : |q.eval t ^ 2 - (t + ε ^ 2)| ≤ δ / 2 := by
      rw [← hsq, sq_sub_sq, abs_mul]
      have h2 : |q.eval t + √(t + ε ^ 2)| ≤ 2 * A + η * M := by
        rw [abs_le] at hclose ⊢
        constructor <;> linarith [hclose.1, hclose.2]
      calc _ ≤ (2 * A + η * M) * (η * M) :=
            mul_le_mul h2 hclose (abs_nonneg _) ((abs_nonneg _).trans h2)
        _ ≤ _ := by linarith
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2, sq_nonneg ε]
  · rw [hqd]
    have h1 : |r.eval t| ≤ 1 / (2 * √(t + ε ^ 2)) + η := by
      have h2 := (abs_lt.1 (hr t ht))
      have h3 : 0 ≤ 1 / (2 * √(t + ε ^ 2)) := by positivity
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    have h2 : 2 * √t * |r.eval t| ≤ 1 + 2 * √M * η := by
      have h3 : 2 * √t * (1 / (2 * √(t + ε ^ 2))) ≤ 1 := by
        rw [mul_one_div, div_le_one (by have := hpos t ht; positivity)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])) zero_le_two
      have h4 : 2 * √t * η ≤ 2 * √M * η := by
        have := Real.sqrt_le_sqrt ht.2
        gcongr
      calc _ ≤ 2 * √t * (1 / (2 * √(t + ε ^ 2)) + η) := by gcongr
        _ ≤ _ := by linarith
    calc 4 * t * r.eval t ^ 2 = (2 * √t * |r.eval t|) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt ht.1, sq_abs]
          ring
      _ ≤ (1 + 2 * √M * η) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ _ := by linarith

/-- **The kinetic energy saved by the modulus**, at one point: `w` is the value of the wave
function, `v i` its derivatives, `s` the derivative of the trial function at `|w|²`, and
`c |w|⁴` a lower bound for the square of the current. -/
theorem modulus_kinetic_le {I K : Type*} [Fintype I] [Fintype K] {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (w : K → ℂ) (v : I → K → ℂ) {c s δ : ℝ} (hs : 4 * (∑ k, ‖w k‖ ^ 2) * s ^ 2 ≤ 1 + δ)
    (hc : c * (∑ k, ‖w k‖ ^ 2) ^ 2 ≤ ∑ i, a i * (∑ k, star (w k) * v i k).re ^ 2) :
    ∑ i, a i * (2 * s * (∑ k, star (w k) * v i k).im) ^ 2 ≤
      (1 + δ) * (∑ i, a i * ∑ k, ‖v i k‖ ^ 2 - c * ∑ k, ‖w k‖ ^ 2) := by
  set ρ := ∑ k, ‖w k‖ ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun k _ ↦ by positivity
  have hK0 : 0 ≤ ∑ i, a i * ∑ k, ‖v i k‖ ^ 2 := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ha i) (Finset.sum_nonneg fun k _ ↦ by positivity)
  have hδ : 0 ≤ 1 + δ := le_trans (by positivity) hs
  -- Cauchy–Schwarz for every field
  have hCS : ∀ i, (∑ k, star (w k) * v i k).re ^ 2 + (∑ k, star (w k) * v i k).im ^ 2 ≤
      ρ * ∑ k, ‖v i k‖ ^ 2 := fun i ↦ by
    have h1 : ‖∑ k, star (w k) * v i k‖ ≤ ∑ k, ‖w k‖ * ‖v i k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul, norm_star])
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖w k‖) fun k ↦ ‖v i k‖
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h3
    calc _ = _ := by ring
      _ ≤ _ := h3.trans h2
  have hsum : ∑ i, a i * (∑ k, star (w k) * v i k).im ^ 2 ≤
      ρ * (∑ i, a i * ∑ k, ‖v i k‖ ^ 2 - c * ρ) := by
    have h1 : ∑ i, a i * ((∑ k, star (w k) * v i k).re ^ 2 + (∑ k, star (w k) * v i k).im ^ 2) ≤
        ∑ i, a i * (ρ * ∑ k, ‖v i k‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hCS i) (ha i)
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (a _) ρ, ← Finset.mul_sum] at h1
    linarith
  have hl : ∑ i, a i * (2 * s * (∑ k, star (w k) * v i k).im) ^ 2 =
      4 * s ^ 2 * ∑ i, a i * (∑ k, star (w k) * v i k).im ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hl]
  rcases hρ0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul] at hsum
    rw [← h0, mul_zero, sub_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum).trans (mul_nonneg hδ hK0)
  · have hpos : 0 ≤ ∑ i, a i * ∑ k, ‖v i k‖ ^ 2 - c * ρ := by
      refine nonneg_of_mul_nonneg_right (le_trans ?_ hsum) h0
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (sq_nonneg _)
    calc _ ≤ 4 * s ^ 2 * (ρ * (∑ i, a i * ∑ k, ‖v i k‖ ^ 2 - c * ρ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 * ρ * s ^ 2 * (∑ i, a i * ∑ k, ‖v i k‖ ^ 2 - c * ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hpos

end ManyBody
