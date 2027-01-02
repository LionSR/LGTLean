/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.KineticForm
import LGTLean.Net.HypercubicSymmetry

/-!
# The kinetic coefficient of an isotropic band edge

A level `E : ℝ^D → ℝ` has the kinetic coefficient `b > 0` if `E(k) = E(0) + b |k|² + O(|k|⁴)` near
zero; the kinetic mass is `1 / (2b)`. Let `E` be the lowest level of a family `M` of matrices with a
quadratic band edge (`IsQuadraticBand M E w η`, `LGTLean/Reduction/QuadraticBand.lean`) that has an
analytic Hermitian representative (`IsBlochRepresentative M N`) and is invariant under permutations
and reflections of the coordinates. Then `E` has a kinetic coefficient, and with
`waveSlope D = 2 - 2/D`

    |b - w (2 - 2/D)| ≤ η w (2 - 2/D).

Consequently the kinetic mass differs from `1 / (2 w (2 - 2/D))` by a factor between `1/(1 + η)` and
`1/(1 - η)`. The constant in the remainder `O(|k|⁴)` is not controlled and may depend on the family.

## Main definitions

* `LGT.HasKineticCoefficient`.

## Main results

* `LGT.IsQuadraticBand.kinetic`, `LGT.HasKineticCoefficient.relative_mass`.
-/

open Matrix Finset Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
  {M N : (Fin D → ℂ) → Matrix I I ℂ} {E : (Fin D → ℝ) → ℝ} {w η : ℝ}

/-- The level `E` has the kinetic coefficient `b > 0` at zero momentum:
`E k = E 0 + b |k|² + O(‖k‖⁴)`. -/
structure HasKineticCoefficient (E : (Fin D → ℝ) → ℝ) (b : ℝ) : Prop where
  /-- The coefficient is positive. -/
  pos : 0 < b
  /-- The expansion with a remainder of fourth order. -/
  expansion : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in 𝓝 (0 : Fin D → ℝ),
    |E k - E 0 - b * ∑ i, (k i) ^ 2| ≤ C * ‖k‖ ^ 4
  /-- The second order difference quotients in every direction `v` converge to `b |v|²`. -/
  tendsto : ∀ v : Fin D → ℝ, Tendsto (fun t : ℝ ↦ (E (t • v) - E 0) / t ^ 2)
    (𝓝[≠] 0) (𝓝 (b * ∑ i, (v i) ^ 2))

/-- In dimension at least one the kinetic coefficient is unique. -/
theorem HasKineticCoefficient.unique [NeZero D] {b c : ℝ}
    (h : HasKineticCoefficient E b) (h' : HasKineticCoefficient E c) : b = c := by
  have e := tendsto_nhds_unique (h.tendsto (Pi.single 0 1)) (h'.tendsto (Pi.single 0 1))
  simpa [Pi.single_apply] using e

/-- If `|b - y| ≤ η y` with `0 ≤ η < 1`, the ratio of the masses `1 / (2b)` and `1 / (2y)` lies
between `1/(1 + η)` and `1/(1 - η)`. -/
theorem HasKineticCoefficient.relative_mass {b y : ℝ} (h : HasKineticCoefficient E b)
    (hy : 0 < y) (hη : 0 ≤ η) (hη' : η < 1) (hb : |b - y| ≤ η * y) :
    1 / (1 + η) ≤ (1 / (2 * b)) / (1 / (2 * y)) ∧
      (1 / (2 * b)) / (1 / (2 * y)) ≤ 1 / (1 - η) := by
  have hb' := h.pos
  have h1 : 0 < 1 - η := by linarith
  have e : (1 / (2 * b)) / (1 / (2 * y)) = y / b := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) hb', div_le_div_iff₀ hb' h1]
  rw [abs_le] at hb
  constructor <;> linarith

/-- If the characteristic polynomials of the family are invariant under permutations and reflections
of the coordinates, so is the lowest level. -/
theorem IsQuadraticBand.hypercubic (h : IsQuadraticBand M E w η)
    (hs : IsHypercubic (fun k : Fin D → ℝ ↦ (M fun i ↦ k i).charpoly)) : IsHypercubic E :=
  ⟨fun i x ↦ h.congr_energy (hs.reflect i x), fun σ x ↦ h.congr_energy (hs.permute σ x)⟩

/-- **The kinetic coefficient of a quadratic band edge.** If the family has an analytic Hermitian
representative and the level `E` is invariant under permutations and reflections of the coordinates,
then `E` has a kinetic coefficient `b` with `|b - w (2 - 2/D)| ≤ η w (2 - 2/D)`. -/
theorem IsQuadraticBand.kinetic (h : IsQuadraticBand M E w η) (hN : IsBlochRepresentative M N)
    (hs : IsHypercubic E) :
    ∃ b, HasKineticCoefficient E b ∧ |b - w * waveSlope D| ≤ η * (w * waveSlope D) := by
  obtain ⟨B, hB⟩ := exists_quadratic_expansion (h.analytic_zero hN) hs.even
  let i : Fin D := ⟨0, by have := h.dim; omega⟩
  let b := B (fun _ ↦ Pi.single i 1)
  have hb : |b - w * waveSlope D| ≤ η * (w * waveSlope D) := by
    simpa [b, Pi.single_apply] using h.kinetic_bound hB (Pi.single i 1)
  have he (x : Fin D → ℝ) : B (fun _ ↦ x) = b * ∑ j, (x j) ^ 2 := hB.isotropic hs i x
  refine ⟨b, ⟨?_, ?_, fun v ↦ by rw [← he]; exact hB.tendsto v⟩, hb⟩
  · have h1 := mul_pos (sub_pos.mpr h.small)
      (mul_pos h.pos (zero_lt_one.trans_le (waveSlope_ge h.dim)))
    linarith [(abs_le.mp hb).1]
  · obtain ⟨C, hC, h1⟩ := hB
    exact ⟨C, hC, by simpa only [he] using h1⟩

end LGT

end
