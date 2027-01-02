/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.TransportGenerator

/-!
# One unitary step between two isolated bands

Integrate the first variation against a filter of compact Fourier support.
The exact average carries the new band into the old band. The unitary
constructed from its first variation differs from it by a quadratic
remainder, the error of the local approximations, and a time tail.
This is a finite-step argument related to Bachmann, Michalakis,
Nachtergaele and Sims, arXiv:1102.0842, Proposition 2.4.
-/

open Matrix ManyBody MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {n ι : Type*} [Fintype n] [DecidableEq n] {p : ℕ} {s T ε M : ℝ}
  {H G : Matrix n n ℂ} {F : ℝ → Matrix n n ℂ}

/-- Error from the time cutoff alone. It does not involve the volume. -/
def transportTail (p : ℕ) (s T : ℝ) : ℝ :=
  2 * (filterLocalityConst p s 2 1 *
    Real.exp (-(filterLocalityRate p s 1 1 * T ^ kernelExponent p)))

private theorem norm_pointwise_remainder_le
    (hH : H.IsHermitian) (hG : G.IsHermitian)
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hsmall : M * T ≤ 1)
    (hF : Continuous F) (hf : ∀ t, ‖F t‖ ≤ M)
    (happ : ∀ t, |t| ≤ T → ‖heisenbergEvolution H t (H - G) - F t‖ ≤ ε) (t : ℝ) :
    ‖relativePropagator H G t - (1 + Complex.I • clippedIntegral T F t)‖ ≤
      (‖H - G‖ ^ 2 * T + ε) * T +
        2 * min 2 (2 * Real.exp (1 * |t| - 1 * T)) := by
  rcases le_total |t| T with ht | ht
  · rw [clippedIntegral_of_le ht]
    exact (norm_relativePropagator_sub_linear_le hH hG hε hF happ ht).trans
      (le_add_of_nonneg_right (by positivity))
  · have hh : 2 ≤ 2 * Real.exp (1 * |t| - 1 * T) :=
      le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by linarith))
    rw [min_eq_left hh]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_relativePropagator_le hH hG _)
      (norm_add_le _ _)).trans ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    have hn : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary (one_mem _)
    have hclip := (norm_clippedIntegral_le hT hM hf t).trans hsmall
    linarith [show 0 ≤ (‖H - G‖ ^ 2 * T + ε) * T by positivity]

/-- Comparison of the exact filtered intertwiner with the linear part
of the localized unitary. -/
theorem norm_filteredIntertwiner_sub_linear_le
    (hp : 1 ≤ p) (hs : 0 < s) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hsmall : M * T ≤ 1)
    (hF : Continuous F) (hf : ∀ t, ‖F t‖ ≤ M)
    (happ : ∀ t, |t| ≤ T → ‖heisenbergEvolution H t (H - G) - F t‖ ≤ ε) :
    ‖filteredIntertwiner p s H G - (1 + Complex.I • transportAverage p s T F)‖ ≤
      filterL1 p s * ((‖H - G‖ ^ 2 * T + ε) * T) + transportTail p s T := by
  let k := spectralKernel p s
  let D := clippedIntegral T F
  let R := relativePropagator H G
  let a := (‖H - G‖ ^ 2 * T + ε) * T
  have hk := integrable_spectralKernel hp hs
  have hD := integrable_transportAverage hp hs hT hF hM hf
  have hR : Integrable fun t ↦ k t • R t := by
    simpa only [k, R, Complex.coe_smul] using integrable_filteredIntertwiner hp hs hH hG
  have h₁ : Integrable fun t ↦ k t • (1 : Matrix n n ℂ) := hk.smul_const _
  have h₂ : Integrable fun t ↦ Complex.I • (k t • D t) := hD.smul Complex.I
  have hrepr : filteredIntertwiner p s H G - (1 + Complex.I • transportAverage p s T F) =
      ∫ t : ℝ, k t • (R t - (1 + Complex.I • D t)) := by
    have hsum : Integrable fun t ↦ k t • (1 : Matrix n n ℂ) + Complex.I • (k t • D t) :=
      h₁.add h₂
    simp only [smul_sub, smul_add, smul_comm (k _) Complex.I]
    rw [integral_sub hR hsum, integral_add h₁ h₂, integral_smul_const, integral_smul]
    simp only [k, integral_spectralKernel hp hs, one_smul, filteredIntertwiner, Complex.coe_smul,
      R, D, transportAverage]
  rw [hrepr]
  have htail := integrable_abs_spectralKernel_mul_min hp hs (C := 2) (by norm_num) 1 1 T
  refine (norm_integral_le_of_norm_le
    ((hk.abs.mul_const a).add (htail.const_mul 2)) (.of_forall fun t ↦ ?_)).trans ?_
  · simp only [Pi.add_apply, norm_smul, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left
      (norm_pointwise_remainder_le hH hG hT hε hM hsmall hF hf happ t) (abs_nonneg (k t))
    unfold R D a k at *
    linarith
  · simp only [Pi.add_apply]
    rw [integral_add (hk.abs.mul_const a) (htail.const_mul 2), integral_mul_const,
      integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_abs_spectralKernel_mul_le hp hs (C := 2) (v := 1) (c := 1)
        (by norm_num) zero_lt_one zero_lt_one hT) (by norm_num))

/-- The full one-step error. -/
def transportError (p : ℕ) (s M T ε : ℝ) : ℝ :=
  filterL1 p s * ((M ^ 2 * T + ε) * T) + transportTail p s T +
    (filterL1 p s * (M * T)) ^ 2

theorem norm_filteredIntertwiner_sub_unitary_le
    (hp : 1 ≤ p) (hs : 0 < s) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hM : ‖H - G‖ ≤ M) (hsmall : M * T ≤ 1)
    (hF : Continuous F) (hf : ∀ t, ‖F t‖ ≤ M)
    (hD : (transportAverage p s T F).IsHermitian)
    (happ : ∀ t, |t| ≤ T → ‖heisenbergEvolution H t (H - G) - F t‖ ≤ ε) :
    ‖filteredIntertwiner p s H G - hermitianUnitaryPath (transportAverage p s T F) 1‖ ≤
      transportError p s M T ε := by
  have hm := (norm_nonneg _).trans hM
  have h₁ := norm_filteredIntertwiner_sub_linear_le hp hs hH hG hT hε hm hsmall hF hf happ
  have h₂ := norm_hermitianUnitaryPath_sub_linear_le hD
  rw [norm_sub_rev] at h₂
  unfold transportError
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h₁.trans ?_) (h₂.trans ?_))
  · have := filterL1_nonneg p s
    gcongr
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_transportAverage_le hp hs hT hm hf) 2

end LGT
