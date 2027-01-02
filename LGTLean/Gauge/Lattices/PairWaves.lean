/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairPoincare
import LGTLean.Gauge.Lattices.HypercubicBlocks
import Mathlib.Analysis.Complex.Trigonometric

/-!
# The momentum cost of a plaquette wave

An unsigned link amplitude factors through unordered pairs. Its norm
deficit from the maximum at rest controls both the lattice Laplacian
and the variation between plaquette planes. The first coefficient
approaches 2 with the dimension and the second costs at most (D−1)/2.
This comparison depends only on the geometry of the lattice.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {D : ℕ}

/-- Twice the number of unordered coordinate planes, in scalar estimates. -/
theorem two_mul_card_pairIndex_real (hD : 1 ≤ D) :
    2 * (Fintype.card (PairIndex (Fin D)) : ℝ) = D * (D - 1 : ℝ) := by
  simpa only [Nat.cast_mul, Nat.cast_sub hD, Nat.cast_one, Nat.cast_ofNat]
    using congrArg (fun n : ℕ ↦ (n : ℝ)) (two_mul_card_lt_pairs D)

/-- Unsigned endpoint amplitudes. -/
def plusWave (k : Fin D → ℝ) (μ : Fin D) : ℂ := 1 + Complex.exp (Complex.I * k μ)

/-- Boundary endpoint amplitudes. -/
def minusWave (k : Fin D → ℝ) (μ : Fin D) : ℂ := 1 - Complex.exp (Complex.I * k μ)

/-- Symbol of the positive nearest-neighbour lattice Laplacian. -/
def laplaceWave (k : Fin D → ℝ) := ∑ μ, (2 - 2 * Real.cos (k μ))

theorem norm_sq_plusWave (k : Fin D → ℝ) (μ : Fin D) :
    ‖plusWave k μ‖ ^ 2 = 2 + 2 * Real.cos (k μ) := by
  rw [plusWave, mul_comm Complex.I, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    Complex.normSq_one, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  ring

theorem norm_sq_minusWave (k : Fin D → ℝ) (μ : Fin D) :
    ‖minusWave k μ‖ ^ 2 = 2 - 2 * Real.cos (k μ) := by
  rw [minusWave, mul_comm Complex.I, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_one, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  ring

theorem normSqSum_plusWave (k : Fin D → ℝ) : normSqSum (plusWave k) = 4 * D - laplaceWave k := by
  simp only [normSqSum, norm_sq_plusWave, laplaceWave, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem normSqSum_minusWave (k : Fin D → ℝ) : normSqSum (minusWave k) = laplaceWave k := by
  simp only [normSqSum, norm_sq_minusWave, laplaceWave]

theorem laplaceWave_nonneg (k : Fin D → ℝ) : 0 ≤ laplaceWave k :=
  sum_nonneg fun μ _ ↦ by linarith [Real.cos_le_one (k μ)]

theorem laplaceWave_le (k : Fin D → ℝ) : laplaceWave k ≤ 4 * D :=
  sub_nonneg.mp ((normSqSum_plusWave k) ▸ normSqSum_nonneg (plusWave k))

theorem laplaceWave_zero : laplaceWave (0 : Fin D → ℝ) = 0 := by
  simp [laplaceWave]

/-- Leading coefficient per unit lattice Laplacian. -/
def waveSlope (D : ℕ) : ℝ := 2 - 2 / D

theorem waveSlope_ge (hD : 2 ≤ D) : 1 ≤ waveSlope D := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have h : 2 / (D : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold waveSlope
  linarith

theorem waveSlope_le (D : ℕ) : waveSlope D ≤ 2 := sub_le_self _ (by positivity)

/-- The deficit of the unsigned Gram form relative to its maximum. -/
def waveDeficit (k : Fin D → ℝ) (v : PairIndex (Fin D) → ℂ) :=
  8 * (D - 1 : ℝ) * normSqSum v - normSqSum ((pairFactor 1 (plusWave k))ᴴ *ᵥ v)

/-- A lower bound with the sharp small-momentum coefficient. -/
theorem laplace_le_waveDeficit (hD : 2 ≤ D) (k : Fin D → ℝ) (v : PairIndex (Fin D) → ℂ) :
    waveSlope D * laplaceWave k * normSqSum v ≤ waveDeficit k v := by
  have h := pairFactor_adjoint_bound (I := Fin D) (by simpa using hD) (plusWave k) v
  rw [Fintype.card_fin, normSqSum_plusWave] at h
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have h1 : (2 - 2 / (D : ℝ)) * (4 * D - laplaceWave k) =
      8 * (D - 1 : ℝ) - waveSlope D * laplaceWave k := by
    rw [waveSlope]
    field_simp
    ring
  rw [h1] at h
  unfold waveDeficit
  linarith

/-- The angular part of the deficit. Splitting every endpoint wave into
the constant and phase parts retains half the zero-momentum cost. -/
theorem spread_le_waveDeficit (hD : 2 ≤ D) (k : Fin D → ℝ) (v : PairIndex (Fin D) → ℂ) :
    2 * spreadSq v ≤ (D - 1 : ℝ) * waveDeficit k v := by
  let u : Fin D → ℂ := fun i ↦ Complex.exp (Complex.I * k i)
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have hp : 0 < (D : ℝ) := by linarith
  have hu : normSqSum u = D := by
    simp [u, normSqSum, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have h : pairFactor 1 (plusWave k) = pairIncidence (Fin D) + pairFactor 1 u := by
    ext q i
    simp only [pairFactor, pairIncidence, Matrix.add_apply, Matrix.of_apply, plusWave, u, one_mul]
    split_ifs <;> ring
  have h1 := pairFactor_adjoint_bound (I := Fin D) (by simpa using hD) u v
  rw [Fintype.card_fin, hu] at h1
  have h2 : (2 - 2 / (D : ℝ)) * D = 2 * (D - 1 : ℝ) := by
    field_simp
  rw [h2] at h1
  have h3 := pairIncidence_spread (I := Fin D) (by simpa using hD) v
  have h4 := two_mul_card_pairIndex_real (by omega : 1 ≤ D)
  rw [Fintype.card_fin, h4, mul_assoc] at h3
  have h5 := le_of_mul_le_mul_left h3 hp
  have h6 := normSqSum_add_le ((pairIncidence (Fin D))ᴴ *ᵥ v) ((pairFactor 1 u)ᴴ *ᵥ v)
  rw [waveDeficit, h, conjTranspose_add, add_mulVec]
  have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ (D - 1 : ℝ))
  have h8 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ (D - 1 : ℝ))
  linarith

/-- The combined estimate costs only D, with the convention used by
`LGT.sum_exp_mul_norm_sub_sq_le` for unordered plaquette planes. -/
theorem energy_le_waveDeficit (hD : 2 ≤ D) (k : Fin D → ℝ) (v : PairIndex (Fin D) → ℂ) :
    laplaceWave k * normSqSum v + 2 * spreadSq v ≤ D * waveDeficit k v := by
  have h1 := mul_le_mul_of_nonneg_right (waveSlope_ge hD)
    (mul_nonneg (laplaceWave_nonneg k) (normSqSum_nonneg v))
  linarith [laplace_le_waveDeficit hD k v, spread_le_waveDeficit hD k v]

end LGT

end
