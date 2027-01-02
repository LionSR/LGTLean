/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.CubePhase
import LGTLean.Gauge.Lattices.PairWaves

/-!
# Exponentially weighted sums of squared differences on the torus

Let `χ` be a character of `(ℤ/L)^D` with the momentum `k`, `|z|` the distance from `0` in the graph
`hypercubicNeighbours L D` (coordinates differing by at most one), and
`Δ(k) = laplaceWave k = ∑_μ (2 - 2 cos k_μ)`. For `L ≥ 2`, `c > 0` and `v ∈ ℂ^Q` this file proves

    ∑_z ∑_{i,j} e^{-c |z|} |v_i - χ(-z) v_j|²
      ≤ cubeMass D c · ∑_{i,j} |v_i - v_j|² + cubeMoment D c · Δ(k) |∑_i v_i|².

The constants are the sum and the second moment in one direction of the weight `e^{-c |z|}` on
`ℤ^D`, with `|z| = max_μ |z_μ|`; they do not depend on `L`. The estimate bounds the effect of an
error of a hopping matrix that decays exponentially.

## Main definitions

* `LGT.blochVariation`: the right side for `c = 1/4`.
* `LGT.waveCost`: the constant that bounds it by an energy.

## Main results

* `LGT.sum_exp_one_sub_re_le`, `LGT.sum_exp_gradient_le`, `LGT.blochVariation_le`.
-/

open Finset ManyBody

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] {Q : Type*} [Fintype Q]
  {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ} {c : ℝ}

/-- For a character `χ` of momentum `k`, `∑_z e^{-c |z|} (1 - Re χ(-z))` is at most
`cubeMoment D c · ∑_μ (1 - cos k_μ)`, for `c > 0` and every period `L ≥ 2` of the torus. -/
theorem sum_exp_one_sub_re_le
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (hc : 0 < c) :
    ∑ z, Real.exp (-(c * (hypercubicNeighbours L D).dist 0 z)) * (1 - (χ (-z)).re) ≤
      cubeMoment D c * ∑ μ, (1 - Real.cos (k μ)) := by
  refine sum_exp_mul_le_of_layers (g := fun r ↦ (2 * (r : ℝ) + 1) ^ D *
    (r * (r + 1 : ℝ) / 3) * ∑ μ, (1 - Real.cos (k μ))) hc (fun r ↦ ?_) ?_
  · refine le_trans ?_ (sum_one_sub_cos_cube_le r k)
    let f (z : Fin D → ZMod L) (μ : Fin D) := (z μ).valMinAbs
    have hinj : Function.Injective f := by
      intro z w h
      exact funext fun μ ↦ by
        simpa only [f, ZMod.coe_valMinAbs] using congrArg (fun i : ℤ ↦ (i : ZMod L)) (congrFun h μ)
    refine sum_le_sum_of_injOn f hinj.injOn ?_ (fun z _ ↦ ?_)
      (fun _ _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _))
    · intro n hn
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
      refine Fintype.mem_piFinset.mpr fun μ ↦ ?_
      have h : (z μ).valMinAbs.natAbs ≤ r := by
        refine (abs_valMinAbs_le_dist z μ).trans ?_
        rw [SimpleGraph.dist_comm]
        exact (mem_filter.mp hz).2
      rw [mem_Icc]
      unfold f
      omega
    · have h : momentumPairing (fun μ ↦ (k μ : ℂ)) z = ((∑ μ, k μ * f z μ : ℝ) : ℂ) := by
        simp [momentumPairing, f]
      rw [AddChar.map_neg_eq_conj, Complex.conj_re, addChar_eq_exp_momentumPairing hk,
        h, mul_comm, Complex.exp_ofReal_mul_I_re]
  · refine ((cubeMoment_hasSum D hc).mul_right _).congr_fun fun r ↦ ?_
    simp only [mul_assoc]

/-- `∑_μ (2 - 2 cos k_μ) = 2 ∑_μ (1 - cos k_μ)`. -/
theorem laplaceWave_eq (k : Fin D → ℝ) : laplaceWave k = 2 * ∑ μ, (1 - Real.cos (k μ)) := by
  rw [laplaceWave, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

omit [Fact (1 < L)] in
private theorem phase_spread (v : Q → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ i, ∑ j, ‖v i - z * v j‖ ^ 2 = spreadSq v + 2 * (1 - z.re) * ‖∑ i, v i‖ ^ 2 := by
  have h : ∑ i, ∑ j, (v i * starRingEnd ℂ (z * v j)).re = z.re * ‖∑ i, v i‖ ^ 2 := by
    simp_rw [← Complex.re_sum, ← mul_sum, ← sum_mul, ← map_sum, ← mul_sum]
    rw [map_mul, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re]
  have h' (x y : ℂ) : ‖x - z * y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 -
      2 * (x * starRingEnd ℂ (z * y)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, hz, one_mul]
  simp only [spreadSq_eq, h', sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, h, normSqSum]
  ring

/-- **The weighted sum of squared differences.** For a character `χ` of momentum `k` and `v ∈ ℂ^Q`,
the sum of `e^{-c |z|} |v_i - χ(-z) v_j|²` over `z`, `i`, `j` is at most `cubeMass D c · ∑_{i,j}
|v_i - v_j|² + cubeMoment D c · Δ(k) |∑_i v_i|²`. -/
theorem sum_exp_gradient_le
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (hc : 0 < c) (v : Q → ℂ) :
    ∑ z, ∑ i, ∑ j, Real.exp (-(c * (hypercubicNeighbours L D).dist 0 z)) *
      ‖v i - χ (-z) * v j‖ ^ 2 ≤
    cubeMass D c * spreadSq v + cubeMoment D c * laplaceWave k * ‖∑ i, v i‖ ^ 2 := by
  simp_rw [← mul_sum, phase_spread v _ (AddChar.norm_apply _ _), mul_add,
    sum_add_distrib, ← mul_assoc (Real.exp _), ← sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (sum_exp_neg_dist_le_cubeMass hc 0)
    (spreadSq_nonneg v)) ?_
  simp_rw [mul_comm (Real.exp _) 2, mul_assoc (2 : ℝ), ← mul_sum, laplaceWave_eq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_exp_one_sub_re_le hk hc) zero_le_two) (sq_nonneg _)).trans_eq ?_
  ring

/-- The right side of `LGT.sum_exp_gradient_le` for the rate `1/4`. -/
def blochVariation (k : Fin D → ℝ) (v : Q → ℂ) :=
  cubeMass D (1 / 4) * spreadSq v + cubeMoment D (1 / 4) * laplaceWave k * ‖∑ i, v i‖ ^ 2

/-- The constant `b · cubeMass D (1/4) + n / (2 - 2/D) · cubeMoment D (1/4)`. By
`LGT.blochVariation_le` it bounds `blochVariation` by an energy `u`, where `b` is the constant in a
bound of the squared differences by `u`. -/
def waveCost (D n : ℕ) (b : ℝ) := b * cubeMass D (1 / 4) +
  n / waveSlope D * cubeMoment D (1 / 4)

theorem waveCost_pos (hD : 2 ≤ D) (n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < waveCost D n b := by
  have h₁ := cubeMass_pos D (by norm_num : (0 : ℝ) < 1 / 4)
  have h₂ := cubeMoment_nonneg D (by norm_num : (0 : ℝ) < 1 / 4)
  have h₃ := zero_lt_one.trans_le (waveSlope_ge hD)
  unfold waveCost
  positivity

/-- Let `D ≥ 2` and `w ≥ 0`. If `w ∑_{i,j} |v_i - v_j|² ≤ b u` and `w (2 - 2/D) Δ(k) ‖v‖² ≤ u`, then
`w · blochVariation k v ≤ waveCost D |Q| b · u`. -/
theorem blochVariation_le {v : Q → ℂ} {w b u : ℝ} (hD : 2 ≤ D) (hw : 0 ≤ w)
    (h : w * spreadSq v ≤ b * u) (h' : w * (waveSlope D * laplaceWave k) * normSqSum v ≤ u) :
    w * blochVariation k v ≤ waveCost D (Fintype.card Q) b * u := by
  have h1 := mul_le_mul_of_nonneg_left h (cubeMass_pos D (by norm_num : (0 : ℝ) < 1 / 4)).le
  have h2 : ‖∑ i, v i‖ ^ 2 ≤ Fintype.card Q * normSqSum v := by
    have h3 := spreadSq_nonneg v
    rw [spreadSq_eq] at h3
    linarith
  have h3 : w * laplaceWave k * ‖∑ i, v i‖ ^ 2 ≤ Fintype.card Q / waveSlope D * u := by
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hw (laplaceWave_nonneg k))).trans ?_
    have hs := zero_lt_one.trans_le (waveSlope_ge hD)
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))
  have h4 := mul_le_mul_of_nonneg_left h3 (cubeMoment_nonneg D (by norm_num : (0 : ℝ) < 1 / 4))
  unfold blochVariation waveCost
  linarith

end LGT

end
