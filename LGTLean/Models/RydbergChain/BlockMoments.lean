/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# The length of a cluster with the vacuum behind it

A cluster of charges of the constrained Rydberg chain is a run of `a + 2` atoms in the ground state,
and it is followed by `v` runs of a single atom. Together with the excited atoms after each run this
is a block of `a + 3 + 2 v` atoms. With the weight `r` for each atom the total weight of all blocks
is `blockMass r = r³ / ((1 - r) (1 - r²))`, and the length has the mean `blockMean r` and the
variance `blockVar r` (`hasSum_block`). For `r = φ⁻¹` the total weight is `1`, the mean is `√5 φ²`
and the variance is `6 + √5` (`blockMass_golden`, `blockMean_golden`, `blockVar_golden`). -/

open scoped goldenRatio

namespace LGT.RydbergChain

/-- The total weight of all blocks with the weight `r` for each atom. -/
noncomputable def blockMass (r : ℝ) : ℝ := r ^ 3 * ((1 - r)⁻¹ * (1 - r ^ 2)⁻¹)

/-- The mean length of a block with the weight `r` for each atom. -/
noncomputable def blockMean (r : ℝ) : ℝ := 3 + r / (1 - r) + 2 * (r ^ 2 / (1 - r ^ 2))

/-- The variance of the length of a block with the weight `r` for each atom. -/
noncomputable def blockVar (r : ℝ) : ℝ := r / (1 - r) ^ 2 + 4 * (r ^ 2 / (1 - r ^ 2) ^ 2)

/-- The moments of a geometric distribution about its mean. -/
theorem hasSum_centered_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ ∧
      HasSum (fun n : ℕ ↦ ((n : ℝ) - r / (1 - r)) * r ^ n) 0 ∧
      HasSum (fun n : ℕ ↦ ((n : ℝ) - r / (1 - r)) ^ 2 * r ^ n) ((1 - r)⁻¹ * (r / (1 - r) ^ 2)) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hne : 1 - r ≠ 0 := by linarith
  have s0 := hasSum_geometric_of_lt_one h0 h1
  have s1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have s2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  refine ⟨s0, ?_, ?_⟩
  · convert s1.sub (s0.mul_left (r / (1 - r))) using 1
    · ext n; ring
    · field_simp; ring
  · convert ((s2.mul_left 2).sub (s1.mul_left (3 + 2 * (r / (1 - r))))).add
      (s0.mul_left ((r / (1 - r)) ^ 2 - 2)) using 1
    · ext n
      have : ((n + 2).choose 2 : ℝ) = (n + 2) * (n + 1) / 2 := by
        rw [Nat.cast_choose_two]; push_cast; ring
      rw [this]
      ring
    · field_simp
      ring

/-- The second moment of the length of a block about any point `b`. -/
theorem hasSum_block {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (α b : ℝ) :
    HasSum (fun p : ℕ × ℕ ↦ r ^ (p.1 + 3 + 2 * p.2) *
        (α + (((p.1 + 3 + 2 * p.2 : ℕ) : ℝ) - b) ^ 2))
      (blockMass r * (α + blockVar r + (blockMean r - b) ^ 2)) := by
  have h2 : r ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  obtain ⟨f0, f1, f2⟩ := hasSum_centered_geometric h0.le h1
  obtain ⟨g0, g1, g2⟩ := hasSum_centered_geometric (sq_nonneg r) h2
  have mul {f g : ℕ → ℝ} {s t : ℝ} (hf : HasSum f s) (hg : HasSum g t) :
      HasSum (fun p : ℕ × ℕ ↦ f p.1 * g p.2) (s * t) :=
    hf.mul hg (summable_mul_of_summable_norm hf.summable.abs hg.summable.abs)
  let d := blockMean r - b
  have key := ((((((mul f0 g0).mul_left (α + d ^ 2)).add (mul f2 g0)).add
    ((mul f0 g2).mul_left 4)).add ((mul f1 g0).mul_left (2 * d))).add
    ((mul f0 g1).mul_left (4 * d))).add ((mul f1 g1).mul_left 4)
  convert key.mul_left (r ^ 3) using 1
  · ext ⟨a, v⟩
    simp only [d, blockMean]
    push_cast
    rw [pow_add, pow_add, pow_mul]
    ring
  · simp only [blockMass, blockVar, d]
    ring

theorem hasSum_block_mass {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    HasSum (fun p : ℕ × ℕ ↦ r ^ (p.1 + 3 + 2 * p.2)) (blockMass r) := by
  have h2 : r ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  have f0 := hasSum_geometric_of_lt_one h0.le h1
  have g0 := hasSum_geometric_of_lt_one (sq_nonneg r) h2
  rw [blockMass]
  convert (f0.mul g0 (summable_mul_of_summable_norm f0.summable.abs
    g0.summable.abs)).mul_left (r ^ 3) using 1
  ext ⟨a, v⟩
  rw [pow_add, pow_add, pow_mul]
  ring

theorem golden_inv_pos : 0 < φ⁻¹ := inv_pos.2 Real.goldenRatio_pos

theorem golden_inv_lt_one : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

theorem one_sub_golden_inv : 1 - φ⁻¹ = φ⁻¹ ^ 2 := by
  have h := Real.goldenRatio_sq
  have h0 := Real.goldenRatio_pos
  generalize φ = g at *
  field_simp
  linarith

theorem one_sub_golden_inv_sq : 1 - φ⁻¹ ^ 2 = φ⁻¹ := by
  linarith [one_sub_golden_inv]

/-- With the weight `φ⁻¹` for each atom the blocks are a probability distribution. -/
theorem blockMass_golden : blockMass φ⁻¹ = 1 := by
  have h0 := Real.goldenRatio_pos
  rw [blockMass, one_sub_golden_inv, one_sub_golden_inv_sq]
  generalize φ = g at *
  field_simp

theorem sqrt_five_eq : √5 = 2 * φ - 1 := by rw [Real.goldenRatio]; ring

theorem blockMean_golden : blockMean φ⁻¹ = √5 * φ ^ 2 := by
  have h0 := Real.goldenRatio_pos
  have h := Real.goldenRatio_sq
  rw [blockMean, one_sub_golden_inv, one_sub_golden_inv_sq, sqrt_five_eq]
  generalize φ = g at *
  field_simp
  linear_combination (-(2 * g ^ 2) - g - 2) * h

theorem blockVar_golden : blockVar φ⁻¹ = 6 + √5 := by
  have h0 := Real.goldenRatio_pos
  have h := Real.goldenRatio_sq
  rw [blockVar, one_sub_golden_inv, one_sub_golden_inv_sq, sqrt_five_eq]
  generalize φ = g at *
  field_simp
  linear_combination (g + 1) * h

end LGT.RydbergChain
