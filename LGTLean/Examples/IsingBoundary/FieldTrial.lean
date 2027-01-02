/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldMagnetization
import LGTLean.Examples.IsingBoundary.BlockSpin

/-!
# A trial vector from macroscopic order

If the mean pair correlation in the zero-field ground state is at
least ε, a longitudinal field u increases the top eigenvalue by at
least εuL²/4, once εuL⁴ ≥ 2b. Test the vector (L² + S)Ω, where S
is the total spin. The spectral first moment costs at most 2bL².
-/

open Filter Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L : ℕ} [NeZero L] {a b ε u : ℝ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_addField (𝕄) spinTotal
local notation "n" => (L : ℝ) ^ 2

private theorem spin_trial_sq (v : 𝕌 → ℝ) (hv : ∑ U, v U ^ 2 = 1) :
    ∑ U, (((n) + spinTotal U) * v U) ^ 2 ≤ 4 * (n) ^ 2 := by
  calc
    _ ≤ ∑ U, (2 * (n)) ^ 2 * v U ^ 2 := by
      refine sum_le_sum fun U _ ↦ ?_
      rw [mul_pow]
      have h := abs_le.mp (abs_spinTotal_le U)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      gcongr <;> linarith
    _ = _ := by rw [← mul_sum, hv]; ring

private theorem spin_trial_moment (v : 𝕌 → ℝ) (hv : ∀ U, v (flipAll U) = v U) :
    ∑ U, spinTotal U * (((n) + spinTotal U) * v U) ^ 2 =
      2 * (n) * ∑ U, (spinTotal U * v U) ^ 2 := by
  have he := sum_flipAll fun U ↦ spinTotal U * (((n) + spinTotal U) * v U) ^ 2
  simp only [spinTotal_flipAll, hv] at he
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [two_mul]
  conv_lhs => lhs; rw [← he]
  rw [← sum_add_distrib, ← mul_assoc, mul_sum]
  exact sum_congr rfl fun U _ ↦ by ring

theorem spin_lower {i : 𝕌} (hp : ∀ p q, ε ≤ groundPair L a b i p q) :
    ε * (n) ^ 2 ≤ ∑ U, (spinTotal U * (𝕄).eigenfunction i U) ^ 2 := by
  have h := sum_le_sum (s := univ) fun p _ ↦ sum_le_sum (s := univ) fun q _ ↦ hp p q
  rw [sum_groundPair] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow] at h
  exact le_trans (le_of_eq (by ring)) h

private theorem trial_algebra {x y z v e e' : ℝ} (he : e ≤ e')
    (hv : v ≤ 4 * z ^ 2) (hx : ε * z ^ 2 ≤ x) (hb : e * v - y ≤ 2 * b * z)
    (hy : y + u * (2 * z * x) ≤ e' * v)
    (hu : 0 ≤ u) (hz : 0 < z) (hc : 2 * b ≤ ε * u * z ^ 2) :
    e + ε / 4 * u * z ≤ e' := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4 * z ^ 2)
  linarith only [hb, hy, mul_le_mul_of_nonneg_left hc hz.le,
    mul_le_mul_of_nonneg_left hx (mul_nonneg hu hz.le),
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr he)]

/-- A positive field detects order with no hypothesis on level
spacings. Only the zero-field correlations enter the trial vector. -/
theorem field_rise (hb : 0 < b) (hu : 0 < u) {i j : 𝕌}
    (hi : ∀ k, (𝕄).eigenvalues k ≤ (𝕄).eigenvalues i)
    (hj : ∀ k, (ℍ u).eigenvalues k ≤ (ℍ u).eigenvalues j)
    (hp : ε * (n) ^ 2 ≤ ∑ U, (spinTotal U * (𝕄).eigenfunction i U) ^ 2)
    (hc : 2 * b ≤ ε * u * ((L : ℝ) ^ 2) ^ 2) :
    (𝕄).eigenvalues i + ε / 4 * u * L ^ 2 ≤ (ℍ u).eigenvalues j := by
  let v := (𝕄).eigenfunction i
  have hn : ∑ U, v U ^ 2 = 1 := sum_eigenfunction_sq a b i
  have hv : ∀ U, v (flipAll U) = v U := (twistedMatrix_top _ a hb hi).2
  have hd := sum_rule_of_le a hb.le ((𝕄).mulVec_eigenfunction i) hn
    (fun U ↦ (n) + spinTotal U) (fun _ ↦ 4) fun p U ↦ by
      rw [add_sub_add_left_eq_sub]
      exact (sq_spinTotal_sub p U).le
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, show b / 2 * ((n) * 4) = 2 * b * (n) by ring] at hd
  have hf := form_le_max _ hj fun U ↦ ((n) + spinTotal U) * v U
  rw [form_addField, spin_trial_moment v hv] at hf
  have hl := NeZero.pos L
  exact trial_algebra (top_zero_le_field hb hi hj) (spin_trial_sq v hn) hp
    hd hf hu.le (by positivity) hc

end LGT.Ising.Boundary
