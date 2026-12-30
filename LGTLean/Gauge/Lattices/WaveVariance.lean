/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.PairWaves

/-!
# Directional variation of the lattice Laplacian

Write `r = ∑ dᵢ`, with `dᵢ = 2 − 2 cos kᵢ`. The loss of a trial
wave is bounded by twice the sum of squared deviations of the
`dᵢ` from their mean, divided by `4D − r`. Remarkably this costs
at most both `r²/(2D)` and `2r/D`, including at the zone corners.
-/

open Finset ManyBody

noncomputable section

namespace LGT

variable {D : ℕ}

/-- Contributions of the individual directions to the lattice Laplacian. -/
def wavePart (k : Fin D → ℝ) (i : Fin D) := 2 - 2 * Real.cos (k i)

theorem wavePart_nonneg (k : Fin D → ℝ) (i : Fin D) : 0 ≤ wavePart k i := by
  unfold wavePart
  linarith [Real.cos_le_one (k i)]

theorem wavePart_le (k : Fin D → ℝ) (i : Fin D) : wavePart k i ≤ 4 := by
  unfold wavePart
  linarith [Real.neg_one_le_cos (k i)]

theorem sum_wavePart (k : Fin D → ℝ) : ∑ i, wavePart k i = laplaceWave k := rfl

/-- Unnormalized variance in the directions. -/
def waveVariance (k : Fin D → ℝ) :=
  ∑ i, (wavePart k i - laplaceWave k / D) ^ 2

theorem waveVariance_eq (hD : 0 < D) (k : Fin D → ℝ) :
    waveVariance k = ∑ i, (wavePart k i) ^ 2 - (laplaceWave k) ^ 2 / D := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  unfold waveVariance
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_wavePart]
  field_simp
  ring

/-- Excess of the fourth moment above the uniform-amplitude value. -/
theorem normSqSum_plusWave_sq (hD : 0 < D) (k : Fin D → ℝ) :
    normSqSum (plusWave k * plusWave k) =
      (4 * D - laplaceWave k) ^ 2 / D + waveVariance k := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have h (i : Fin D) : ‖(plusWave k * plusWave k) i‖ ^ 2 = (4 - wavePart k i) ^ 2 := by
    rw [Pi.mul_apply, norm_mul, ← sq, norm_sq_plusWave, wavePart]
    ring
  rw [waveVariance_eq hD, normSqSum]
  simp_rw [h, sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_wavePart]
  field_simp
  ring

/-- Direction-dependent loss. In dimension two the sole plane has no loss.
Total division assigns zero at the corner `r = 4D`, where all waves vanish. -/
def wavePenalty (k : Fin D → ℝ) : ℝ :=
  if D = 2 then 0 else 2 * waveVariance k / (4 * D - laplaceWave k)

theorem wavePenalty_nonneg (k : Fin D → ℝ) : 0 ≤ wavePenalty k := by
  have hx := sub_nonneg.mpr (laplaceWave_le k)
  unfold wavePenalty waveVariance
  split <;> positivity

theorem wavePenalty_two (k : Fin 2 → ℝ) : wavePenalty k = 0 := by simp [wavePenalty]

theorem wavePenalty_eq_zero (hD : 0 < D) {k : Fin D → ℝ} {c : ℝ}
    (hk : ∀ i, Real.cos (k i) = c) : wavePenalty k = 0 := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h : laplaceWave k / D = 2 - 2 * c := by
    simp only [laplaceWave, hk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp [wavePenalty, waveVariance, h, wavePart, hk]

private theorem wavePenalty_le_of_mul (k : Fin D → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : 2 * waveVariance k ≤ b * (4 * D - laplaceWave k)) : wavePenalty k ≤ b := by
  unfold wavePenalty
  split
  · exact hb
  rcases (laplaceWave_le k).eq_or_lt with he | he
  · simpa [he]
  exact (div_le_iff₀ (sub_pos.mpr he)).mpr h

/-- **Uniform bound**. Adding this term to the sharp slope times
the Laplacian gives at most twice the Laplacian, independently of D. -/
theorem wavePenalty_linear (hD : 0 < D) (k : Fin D → ℝ) :
    wavePenalty k ≤ 2 * laplaceWave k / D := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hr := laplaceWave_nonneg k
  refine wavePenalty_le_of_mul k (by positivity) ?_
  have h : ∑ i, (wavePart k i) ^ 2 ≤ 4 * laplaceWave k := by
    rw [← sum_wavePart, mul_sum]
    exact sum_le_sum fun i _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (wavePart_le k i) (wavePart_nonneg k i)
  rw [waveVariance_eq hD]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h hd.le]

/-- **Quartic in the momentum**, including a gain of one power of D.
The estimate remains valid on the entire Brillouin zone. -/
theorem wavePenalty_quadratic (hD : 0 < D) (k : Fin D → ℝ) :
    wavePenalty k ≤ (laplaceWave k) ^ 2 / (2 * D) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hr := laplaceWave_nonneg k
  rcases le_total 4 (laplaceWave k) with h | h
  · refine (wavePenalty_linear hD k).trans ?_
    field_simp
    nlinarith
  refine wavePenalty_le_of_mul k (by positivity) ?_
  have h1 : ∑ i, (wavePart k i) ^ 2 ≤ (laplaceWave k) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun i _ ↦ wavePart_nonneg k i
  rw [waveVariance_eq hD]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h1 hd.le, mul_le_mul_of_nonneg_left h
    (sq_nonneg (laplaceWave k))]

end LGT

end
