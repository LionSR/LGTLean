/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.PairWaves

/-!
# The variation of the lattice Laplacian between the directions

For `k : Fin D → ℝ` let `d_μ = 2 - 2 cos k_μ ∈ [0, 4]` (`LGT.wavePart k`) and
`Δ = ∑_μ d_μ ∈ [0, 4 D]` (`LGT.laplaceWave k`). Let `V = ∑_μ (d_μ - Δ / D)²` be the sum of the
squared deviations from the mean (`LGT.waveVariance k`), and

  `ε = 2 V / (4 D - Δ)` for `D ≠ 2`, `ε = 0` for `D = 2` (`LGT.wavePenalty k`).

This is the error term in the upper bound `LGT.exists_waveDeficit_le` for the lowest energy of a
plaquette wave. For `D ≥ 1` it satisfies `0 ≤ ε ≤ 2 Δ / D` and `ε ≤ Δ² / (2 D)`, for all `k`, and
it vanishes if all `cos k_μ` are equal. If `Δ = 4 D`, then `V = 0` and `ε = 0`; the division by
zero in the definition gives this value.

## Main definitions

* `LGT.waveVariance` — the sum `V` of the squared deviations.
* `LGT.wavePenalty` — the error term `ε`.

## Main results

* `LGT.normSqSum_plusWave_sq` — the sum `∑_μ |1 + exp (i k_μ)|⁴` in terms of `Δ` and `V`.
* `LGT.wavePenalty_linear`, `LGT.wavePenalty_quadratic` — the two bounds for `ε`.
-/

open Finset ManyBody

noncomputable section

namespace LGT

variable {D : ℕ}

/-- The contribution `2 - 2 cos k_i` of the direction `i` to the symbol of the lattice Laplacian. -/
def wavePart (k : Fin D → ℝ) (i : Fin D) := 2 - 2 * Real.cos (k i)

/-- Each direction contributes at least `0`. -/
theorem wavePart_nonneg (k : Fin D → ℝ) (i : Fin D) : 0 ≤ wavePart k i := by
  unfold wavePart
  linarith [Real.cos_le_one (k i)]

/-- Each direction contributes at most `4`. -/
theorem wavePart_le (k : Fin D → ℝ) (i : Fin D) : wavePart k i ≤ 4 := by
  unfold wavePart
  linarith [Real.neg_one_le_cos (k i)]

/-- The contributions of the directions sum up to the symbol of the lattice Laplacian. -/
theorem sum_wavePart (k : Fin D → ℝ) : ∑ i, wavePart k i = laplaceWave k := rfl

/-- The sum over the directions of the squared deviations of `2 - 2 cos k_i` from their mean. -/
def waveVariance (k : Fin D → ℝ) :=
  ∑ i, (wavePart k i - laplaceWave k / D) ^ 2

/-- For `D ≥ 1`, the sum of the squared deviations is `∑_i d_i² - Δ² / D`, where
`d_i = 2 - 2 cos k_i` and `Δ = ∑_i d_i`. -/
theorem waveVariance_eq (hD : 0 < D) (k : Fin D → ℝ) :
    waveVariance k = ∑ i, (wavePart k i) ^ 2 - (laplaceWave k) ^ 2 / D := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  unfold waveVariance
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_wavePart]
  field_simp
  ring

/-- For `D ≥ 1` and `u_i = 1 + exp (i k_i)`, `∑_i |u_i|⁴ = (4 D - Δ)² / D + waveVariance k`, with
`Δ = laplaceWave k`. -/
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

/-- The number `2 V / (4 D - Δ)`, `V = waveVariance k`, `Δ = laplaceWave k`, and `0` in dimension
two, where there is only one plane. At `Δ = 4 D`, where `V = 0`, it is `0`, as the quotient by zero
in Lean. -/
def wavePenalty (k : Fin D → ℝ) : ℝ :=
  if D = 2 then 0 else 2 * waveVariance k / (4 * D - laplaceWave k)

/-- The error term is nonnegative. -/
theorem wavePenalty_nonneg (k : Fin D → ℝ) : 0 ≤ wavePenalty k := by
  have hx := sub_nonneg.mpr (laplaceWave_le k)
  unfold wavePenalty waveVariance
  split <;> positivity

theorem wavePenalty_two (k : Fin 2 → ℝ) : wavePenalty k = 0 := by simp [wavePenalty]

/-- The error term vanishes if all `cos k_i` are equal. -/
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

/-- **First bound.** For `D ≥ 1`, `wavePenalty k ≤ 2 Δ / D` with `Δ = laplaceWave k`. -/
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

/-- **Second bound.** For `D ≥ 1`, `wavePenalty k ≤ Δ² / (2 D)` with `Δ = laplaceWave k`, which is
of fourth order in `k` at `k = 0`. It holds for all `k`. -/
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
