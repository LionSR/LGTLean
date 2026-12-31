/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.CubicalCounts
import LGTLean.Models.DualWeights.WilsonExpansion

/-!
# A sharp lower bound in terms of area

Keep just the first smoothing in the positive expansion. Do this for *both*
colors of the cubes: reversing all the orientations leaves the real weight
unchanged. Multiplying the two estimates gives `W³ N^(4A) ≥ 1`, where `A` is
the number of faces. A second estimate is `W N^(4C) ≥ 1` for `C` chosen cubes.
-/

open MeasureTheory Finset
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights.Cubical

variable {L N : ℕ} [NeZero L]

theorem weight_opposite (hN : 2 ≤ N) (h : Region L) :
    weight N (boundary (opposite h) true) (boundary (opposite h) false) =
      weight N (boundary h true) (boundary h false) := by
  have hc := Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (weight_boundary_pos hN h)).2.symm
  refine Eq.trans ?_ hc
  rw [weight, weight, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only [map_prod]
  refine prod_congr rfl fun p _ ↦ ?_
  have ho : outward (opposite h) p = !outward h p := by
    unfold outward opposite
    split <;> rfl
  simp only [boundary, active_opposite, ho, tr_inv, map_mul, map_pow, Complex.conj_conj]
  cases outward h p <;> simp [mul_comm]

theorem prod_padding (N : ℕ) (h : Region L) :
    (∏ p, padding N h p) = (N : ℂ) ^ padPower h := by
  rw [padPower, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun p _ ↦ by unfold padding; split <;> simp

theorem prod_coefficient_first (N : ℕ) (h : Region L) :
    ∏ e, coefficient N (pattern (ringColors h e)) false = ((N : ℂ) ^ (2 * area h))⁻¹ := by
  rw [← sum_pairs, ← prod_pow_eq_pow_sum, ← prod_inv_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  cases pattern (ringColors h e) <;> simp [coefficient, pairs]

theorem channelWeight_first (hN : 2 ≤ N) (h : Region L) :
    (N : ℂ) ^ normalPower h * channelWeight N h (fun _ ↦ false) = (N : ℂ) ^ firstPower h := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hs (v : TorusSite 3 L) : localLabels (fun _ ↦ false) v = fun _ ↦ false := rfl
  simp only [channelWeight, prod_padding, prod_coefficient_first, hs, vertex_first hN,
    prod_pow_eq_pow_sum, normalPower, firstPower, pow_add]
  field_simp

/-- Keeping the first smoothing gives a concrete lower bound before estimating
the number of color loops. -/
theorem firstPower_le (hN : 2 ≤ N) (h : Region L) :
    (N : ℝ) ^ firstPower h ≤ (N : ℝ) ^ normalPower h *
      (weight N (boundary h true) (boundary h false)).re := by
  have hc := Complex.conj_eq_iff_re.mp
    (Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (weight_boundary_pos hN h)).2.symm)
  rw [← Complex.real_le_real, Complex.ofReal_mul, hc, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_natCast, ← channelWeight_first hN h, boundary_formula hN]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (fun s _ ↦ channelWeight_nonneg hN h s) (mem_univ _)) (by positivity)

/-- The boundary weight is at least the product of the individual elementary
cube weights `N^(-4)`, even if the cubes touch or share faces. -/
theorem weight_lower_cubes (hN : 2 ≤ N) (h : Region L) :
    1 ≤ (N : ℝ) ^ (4 * cubeCount h) * (weight N (boundary h true) (boundary h false)).re := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < (N : ℝ) := by linarith
  apply (mul_le_mul_iff_right₀ (pow_pos hp (normalPower h))).mp
  rw [mul_one]
  refine (pow_le_pow_right₀ hn (firstPower_bounds h).1).trans ?_
  rw [pow_add, mul_comm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (firstPower_le hN h) (by positivity)

/-- **The area exponent `4/3`** for outward cubical boundaries, uniformly in
the rank, the region, and the extent. The integral is unnormalized in color. -/
theorem weight_lower_area (hN : 2 ≤ N) (h : Region L) :
    1 ≤ (N : ℝ) ^ (4 * area h) * (weight N (boundary h true) (boundary h false)).re ^ 3 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < (N : ℝ) := by linarith
  have h₁ := firstPower_le hN h
  have h₂ := firstPower_le hN (opposite h)
  rw [normalPower_opposite, weight_opposite hN] at h₂
  have hu := mul_le_mul h₁ h₂ (by positivity)
    ((by positivity : (0 : ℝ) ≤ N ^ firstPower h).trans h₁)
  rw [← pow_add, ← sq, mul_pow] at hu
  have hw := (Complex.pos_iff.mp (weight_boundary_pos hN h)).1
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 2 ≠ 0)).mp
  apply (mul_le_mul_iff_right₀ (pow_pos hp (6 * normalPower h))).mp
  rw [one_pow, mul_one]
  refine (pow_le_pow_right₀ hn (firstPower_bounds h).2).trans ?_
  rw [pow_add, mul_comm, Nat.mul_comm 3, pow_mul _ _ 3]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 3)
    (by positivity : (0 : ℝ) ≤ N ^ (8 * area h))).trans_eq ?_
  ring

end LGT.DualWeights.Cubical
