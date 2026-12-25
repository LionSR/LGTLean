/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The amplitude of the unpaired modes in a Gaussian state with `U(1)` symmetry

Zohar, Burrello, Wahl and Cirac study a translation-invariant Gaussian state of fermions on the
square lattice, with parameters `t > 0` and `y, z ∈ ℂ`. In momentum space it is a paired state with
amplitudes `α(k)` and `β(k)`, trigonometric polynomials with coefficients that are polynomials in
`y` and `z`, and its parent Hamiltonian has the energies `±(|α(k)|² + |β(k)|²)`.

**Corrected (false-source, positivity of the amplitude):** the source states that `α(k) ≥ 0` for all
values of `y` and `z`, with its minimum at one of the momenta `(0,0)`, `(π,π)`, `(π,0)`, `(0,π)`,
and that the energy vanishes at some momentum if and only if `α(0,0) = 0` or `α(π,0) = 0`, also for
complex `y` and `z`. All three statements hold for real `y` and `z`, and all three are proved here.
For complex parameters the first and the last fail: for `y = 0` and `z² = i` one has
`α(0,0) = α(π,0) = -4`, and the energy vanishes on the whole line `k = (π/2, k_y)`. See
`docs/paper-gaps/zbwc15_alpha_positive.tex`.

Source: arXiv:1507.08837 (`U1PEPS.tex`), lines 1000–1027 (the amplitudes), lines 1039–1045
(positivity and extreme values), lines 1064–1067 (the condition for a vanishing energy).

## Main definitions

* `LGT.BCSAmplitude.alpha`, `LGT.BCSAmplitude.beta` — the amplitudes, as printed in the source.
* `LGT.BCSAmplitude.energy` — `|α(k)|² + |β(k)|²`.

## Main results

* `LGT.BCSAmplitude.alpha_eq` — with `w = 1 - y² + z²` and `u = (1 + cos k_x cos k_y)/2`,
  `α = (w² - 4z²u)² + 16 y²w² u(1-u) + 4y²(1 + y² - z²)² sin² k_x sin² k_y`.
* `LGT.BCSAmplitude.alpha_nonneg` — `0 ≤ α(k)` for real `y` and `z`.
* `LGT.BCSAmplitude.min_le_alpha` — `min (α(0,0)) (α(π,0)) ≤ α(k)` for real `y` and `z`.
* `LGT.BCSAmplitude.energy_eq_zero_iff` — for real `y` and `z` the energy vanishes at some momentum
  if and only if `α(0,0) = 0` or `α(π,0) = 0`.
* `LGT.BCSAmplitude.energy_eq_zero_of_sq_eq_I` — **for `y = 0`, `z² = i` the energy vanishes on a
  line of momenta, and `α(0,0) = α(π,0) = -4`.**
-/

open Real

noncomputable section

namespace LGT

namespace BCSAmplitude

section Alpha

variable (K : Type*) [Field K] [Algebra ℝ K]

/-- The amplitude `α(k_x, k_y)` for parameters `y` and `z` in `ℝ` or `ℂ`. Source: arXiv:1507.08837,
lines 1000–1004 and 1020–1023. -/
def alpha (y z : K) (kx ky : ℝ) : K :=
  ((1 + y ^ 4) ^ 2 - 4 * y ^ 6 * z ^ 2 + 3 * (1 + 2 * y ^ 4) * z ^ 4 - 4 * y ^ 2 * z ^ 6 + z ^ 8) +
    (-2 * z ^ 2 * (1 + y ^ 4 + z ^ 4 - 2 * y ^ 2 * (1 + z ^ 2))) *
      (algebraMap ℝ K (cos (kx + ky)) + algebraMap ℝ K (cos (kx - ky))) +
    (4 * y ^ 4 * z ^ 2 - 2 * y ^ 2 * (z ^ 4 + 1) + z ^ 4 - 2 * y ^ 6) *
      (algebraMap ℝ K (cos (2 * kx)) + algebraMap ℝ K (cos (2 * ky))) +
    (1 / 2 * (z ^ 2 - 2 * y ^ 2) ^ 2) *
      (algebraMap ℝ K (cos (2 * kx + 2 * ky)) + algebraMap ℝ K (cos (2 * kx - 2 * ky)))

variable {K}

/-- The amplitude as a sum of three terms, which are squares for real `y` and `z`: with
`w = 1 - y² + z²` and `u = (1 + cos k_x cos k_y)/2`,
`α = (w² - 4z²u)² + 16 y²w² u(1-u) + 4y²(1 + y² - z²)² sin² k_x sin² k_y`. -/
theorem alpha_eq (y z : K) (kx ky : ℝ) :
    alpha K y z kx ky =
      ((1 - y ^ 2 + z ^ 2) ^ 2 - 4 * z ^ 2 * algebraMap ℝ K ((1 + cos kx * cos ky) / 2)) ^ 2 +
        16 * y ^ 2 * (1 - y ^ 2 + z ^ 2) ^ 2 * (algebraMap ℝ K ((1 + cos kx * cos ky) / 2) *
          (1 - algebraMap ℝ K ((1 + cos kx * cos ky) / 2))) +
        4 * y ^ 2 * (1 + y ^ 2 - z ^ 2) ^ 2 * algebraMap ℝ K (sin kx ^ 2 * sin ky ^ 2) := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℝ K).injective).mp inferInstance
  rw [sin_sq, sin_sq]
  simp only [alpha, cos_add, cos_sub, cos_two_mul, sin_two_mul]
  have hx : sin kx ^ 2 = 1 - cos kx ^ 2 := sin_sq kx
  have hy : sin ky ^ 2 = 1 - cos ky ^ 2 := sin_sq ky
  simp only [map_add, map_sub, map_mul, map_pow, map_div₀, map_one, map_ofNat]
  ring

/-- The extreme value at `(0,0)`. Source: arXiv:1507.08837, line 1042. -/
theorem alpha_zero_zero (y z : K) :
    alpha K y z 0 0 = (1 - (y + z) ^ 2) ^ 2 * (1 - (y - z) ^ 2) ^ 2 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℝ K).injective).mp inferInstance
  rw [alpha_eq]
  simp only [cos_zero, sin_zero, map_add, map_mul, map_pow, map_div₀, map_one, map_ofNat, map_zero]
  ring

/-- The extreme value at `(π,0)`. Source: arXiv:1507.08837, line 1043. -/
theorem alpha_pi_zero (y z : K) : alpha K y z π 0 = (1 - y ^ 2 + z ^ 2) ^ 4 := by
  rw [alpha_eq]
  simp only [cos_zero, sin_zero, cos_pi, sin_pi, map_mul, map_pow, map_zero, mul_one,
    add_neg_cancel, zero_div]
  ring

end Alpha

section Reals

variable (y z kx ky : ℝ)

private theorem u_nonneg : 0 ≤ (1 + cos kx * cos ky) / 2 := by
  linarith [cos_add kx ky, cos_sub kx ky, neg_one_le_cos (kx + ky), neg_one_le_cos (kx - ky)]

private theorem u_le_one : (1 + cos kx * cos ky) / 2 ≤ 1 := by
  linarith [cos_add kx ky, cos_sub kx ky, cos_le_one (kx + ky), cos_le_one (kx - ky)]

/-- **`α(k) ≥ 0` for real `y` and `z`.** Source, corrected: arXiv:1507.08837, line 1039. -/
theorem alpha_nonneg : 0 ≤ alpha ℝ y z kx ky := by
  have h0 := u_nonneg kx ky
  have h1 := sub_nonneg.mpr (u_le_one kx ky)
  rw [alpha_eq]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  positivity

/-- **The minimum of `α` lies at `(0,0)` or at `(π,0)`**, for real `y` and `z`. Source:
arXiv:1507.08837, lines 1039–1045. -/
theorem min_le_alpha : min (alpha ℝ y z 0 0) (alpha ℝ y z π 0) ≤ alpha ℝ y z kx ky := by
  have h0 := u_nonneg kx ky
  have h1 := sub_nonneg.mpr (u_le_one kx ky)
  rw [alpha_zero_zero, alpha_pi_zero, alpha_eq]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  generalize (1 + cos kx * cos ky) / 2 = u at h0 h1
  have hd : 0 ≤ 4 * y ^ 2 * (1 + y ^ 2 - z ^ 2) ^ 2 * (sin kx ^ 2 * sin ky ^ 2) := by positivity
  set w := 1 - y ^ 2 + z ^ 2 with hw
  rcases le_total (z ^ 4) (y ^ 2 * w ^ 2) with hC | hC
  · -- a concave function of `u`
    have h2 : 0 ≤ u * (1 - u) * (y ^ 2 * w ^ 2 - z ^ 4) :=
      mul_nonneg (mul_nonneg h0 h1) (sub_nonneg.mpr hC)
    have h3 := mul_le_mul_of_nonneg_left
      (min_le_left ((1 - (y + z) ^ 2) ^ 2 * (1 - (y - z) ^ 2) ^ 2) (w ^ 4)) h0
    have h4 := mul_le_mul_of_nonneg_left
      (min_le_right ((1 - (y + z) ^ 2) ^ 2 * (1 - (y - z) ^ 2) ^ 2) (w ^ 4)) h1
    generalize min ((1 - (y + z) ^ 2) ^ 2 * (1 - (y - z) ^ 2) ^ 2) (w ^ 4) = m at h3 h4 ⊢
    rw [hw] at *
    nlinarith
  rcases le_total (z ^ 2) (2 * y ^ 2) with hz | hz
  · -- increasing in `u`
    refine (min_le_right _ _).trans ?_
    have h2 : 0 ≤ u * u * (z ^ 4 - y ^ 2 * w ^ 2) :=
      mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr hC)
    have h3 : 0 ≤ u * w ^ 2 * (2 * y ^ 2 - z ^ 2) :=
      mul_nonneg (mul_nonneg h0 (sq_nonneg w)) (sub_nonneg.mpr hz)
    nlinarith
  · -- decreasing in `u`
    refine (min_le_left _ _).trans ?_
    have h2 : 0 ≤ (1 - u) * (1 - u) * (z ^ 4 - y ^ 2 * w ^ 2) :=
      mul_nonneg (mul_nonneg h1 h1) (sub_nonneg.mpr hC)
    have key : 4 * z ^ 4 ≤ w ^ 2 * (z ^ 2 + 2 * y ^ 2) := by
      have ha : 0 ≤ y ^ 2 := sq_nonneg y
      rw [hw, show z ^ 4 = (z ^ 2) ^ 2 by ring]
      generalize y ^ 2 = a at hz ha ⊢
      generalize z ^ 2 = b at hz ⊢
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hz), mul_nonneg ha (sq_nonneg (a - 1)),
        mul_nonneg (ha.trans (by linarith : a ≤ b)) (sq_nonneg (b - 1)),
        mul_nonneg ha (sq_nonneg (b - 2)), sq_nonneg (b - a - 1), sq_nonneg (b - 2 * a),
        mul_nonneg (mul_nonneg ha ha) (sub_nonneg.mpr hz),
        mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (b - 1)),
        mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (b - a - 1))]
    have h3 : 0 ≤ (1 - u) * (w ^ 2 * (z ^ 2 + 2 * y ^ 2) - 4 * z ^ 4) :=
      mul_nonneg h1 (sub_nonneg.mpr key)
    rw [hw] at *
    nlinarith

end Reals

section Energy

/-- The amplitude `β(k_x, k_y)`, with the coefficients `B_1`, `B_2` and `B_2^*` as printed. Source:
arXiv:1507.08837, lines 1006–1010 and 1024–1026. -/
def beta (t : ℝ) (y z : ℂ) (kx ky : ℝ) : ℂ :=
  2 * t ^ 2 * ((1 + z ^ 2) * (1 + z ^ 4 - 2 * y * z ^ 3) + y ^ 2 * (1 + 2 * z ^ 2 - z ^ 4) +
      2 * z * y ^ 3 * (2 * z ^ 2 - 1) - y ^ 4 * (z ^ 2 - 1) + y ^ 5 * (y - 2 * z)) *
      (sin kx - Complex.I * sin ky) +
    2 * t ^ 2 * (y * (z - y) * (1 + y ^ 2 - z ^ 2) + Complex.I / 2 * z *
      (-2 * y + 2 * y ^ 3 + z - 3 * y ^ 2 * z + z ^ 3)) *
      (sin (kx + 2 * ky) - Complex.I * sin (ky - 2 * kx)) -
    2 * t ^ 2 * (y * (z - y) * (1 + y ^ 2 - z ^ 2) - Complex.I / 2 * z *
      (-2 * y + 2 * y ^ 3 + z - 3 * y ^ 2 * z + z ^ 3)) *
      (sin (2 * ky - kx) + Complex.I * sin (ky + 2 * kx))

/-- The energy `|α(k)|² + |β(k)|²` of the parent Hamiltonian. Source: arXiv:1507.08837,
lines 1048–1056. -/
def energy (t : ℝ) (y z : ℂ) (kx ky : ℝ) : ℝ :=
  ‖alpha ℂ y z kx ky‖ ^ 2 + ‖beta t y z kx ky‖ ^ 2

theorem beta_zero_zero (t : ℝ) (y z : ℂ) : beta t y z 0 0 = 0 := by simp [beta]

theorem beta_pi_zero (t : ℝ) (y z : ℂ) : beta t y z π 0 = 0 := by simp [beta, sin_two_mul]

theorem alpha_ofReal (y z kx ky : ℝ) : alpha ℂ (y : ℂ) z kx ky = (alpha ℝ y z kx ky : ℂ) := by
  simp only [alpha, Algebra.algebraMap_self, RingHom.id_apply, Complex.coe_algebraMap]
  push_cast
  ring

/-- **For real `y` and `z` the energy vanishes at some momentum if and only if `α(0,0) = 0` or
`α(π,0) = 0`.** Source: arXiv:1507.08837, lines 1066–1067. -/
theorem energy_eq_zero_iff (t y z : ℝ) :
    (∃ kx ky, energy t y z kx ky = 0) ↔ alpha ℝ y z 0 0 = 0 ∨ alpha ℝ y z π 0 = 0 := by
  constructor
  · rintro ⟨kx, ky, h⟩
    have h1 : alpha ℂ (y : ℂ) z kx ky = 0 := by
      have := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
      simpa using this.1
    rw [alpha_ofReal, Complex.ofReal_eq_zero] at h1
    have h2 := min_le_alpha y z kx ky
    rw [h1, min_le_iff] at h2
    exact h2.imp (fun h ↦ le_antisymm h (alpha_nonneg ..)) fun h ↦ le_antisymm h (alpha_nonneg ..)
  · rintro (h | h)
    · exact ⟨0, 0, by simp [energy, alpha_ofReal, h, beta_zero_zero]⟩
    · exact ⟨π, 0, by simp [energy, alpha_ofReal, h, beta_pi_zero]⟩

/-- **For `y = 0` and `z² = i` the amplitude `α` is negative at `(0,0)` and `(π,0)`, and the energy
vanishes on the line `k = (π/2, k_y)`.** Source, refuted: arXiv:1507.08837, lines 1039 and
1064–1067. -/
theorem energy_eq_zero_of_sq_eq_I {z : ℂ} (hz : z ^ 2 = Complex.I) :
    alpha ℂ 0 z 0 0 = -4 ∧ alpha ℂ 0 z π 0 = -4 ∧ ∀ t ky, energy t 0 z (π / 2) ky = 0 := by
  have hz3 : z ^ 3 = Complex.I * z := by rw [pow_succ, hz]
  have hz4 : z ^ 4 = -1 := by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz, Complex.I_sq]
  have hI := Complex.I_sq
  refine ⟨?_, ?_, fun t ky ↦ ?_⟩
  · rw [alpha_zero_zero]
    simp only [zero_add, zero_sub, neg_sq, hz]
    linear_combination (Complex.I ^ 2 - 4 * Complex.I + 5) * hI
  · rw [alpha_pi_zero, hz]
    linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) * hI
  · have ha : alpha ℂ 0 z (π / 2) ky = 0 := by
      rw [alpha_eq]
      simp only [cos_pi_div_two, hz]
      push_cast
      simp only [Complex.coe_algebraMap]
      push_cast
      linear_combination (Complex.I ^ 2 + 1) * hI
    have hb : beta t 0 z (π / 2) ky = 0 := by
      simp only [beta, hz, hz3, hz4, show 2 * (π / 2) = π by ring, sin_sub_pi, sin_add_pi,
        sin_pi_div_two, sin_sub_pi_div_two, add_comm (π / 2), sin_add_pi_div_two]
      push_cast
      ring
    simp [energy, ha, hb]

end Energy

end BCSAmplitude

end LGT

end
