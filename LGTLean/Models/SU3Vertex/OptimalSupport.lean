/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundCondition
import LGTLean.Models.SU3Vertex.BinaryFidelity

/-!
# Sharp worst-case support of ground-state compression

At dimension d = N+1, equal legs with excess t² ≥ 16N³
force order min(d, √(d log(1/ε))) naive kets for ε ≤ 1/8.
The `binary_ground` construction has this scaling uniformly
in the labels. Size here refers to naive kets only.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

open ManyBody ManyBody.InversePositive ManyBody.ThreeTerm

variable (n t : ℕ) (S : Finset (Fin (n + 2))) {y : Fock}

/-- A Gaussian obstruction to arbitrary sparse approximation.
The support can be disconnected and complex amplitudes are unrestricted. -/
theorem sparse_lower (ht : 16 * (n + 1) ^ 3 ≤ t ^ 2) (hy : y ∈ subspace n t S)
    (hn : y ≠ 0) (hs : 4 * S.card ≤ n + 1) :
    let x := equalLegs.ground false (n + 1) t
    Real.exp (-(12 * (S.card : ℝ) ^ 2 / (n + 1))) / 4 ≤
      1 - ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have h := infidelity_lower n t S ht hy hn (equalLegs_omission n t S hs)
  rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- **Lower bound matching the two-parameter support scaling.**
Here N = n+1 and ε is the infidelity tolerance. The logarithmic
bound becomes informative at ε < 1/4. -/
theorem support_lower (ht : 16 * (n + 1) ^ 3 ≤ t ^ 2) (hy : y ∈ subspace n t S)
    (hn : y ≠ 0) {ε : ℝ} (he : 0 < ε)
    (hf : let x := equalLegs.ground false (n + 1) t
          1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)) :
    min ((n + 1 : ℝ) / 4) (Real.sqrt ((n + 1 : ℝ) * (-Real.log (4 * ε)) / 12)) ≤ S.card := by
  by_cases hs : 4 * S.card ≤ n + 1
  · apply min_le_of_right_le
    rw [Real.sqrt_le_left (by positivity)]
    have hh := sparse_lower n t S ht hy hn hs
    dsimp only at hf hh
    have he' : Real.exp (-(12 * (S.card : ℝ) ^ 2 / (n + 1))) ≤ 4 * ε := by
      linarith only [hh, hf]
    rw [← Real.le_log_iff_exp_le (by positivity), neg_le, le_div_iff₀ (by positivity)] at he'
    linarith only [he']
  · apply min_le_of_left_le
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by omega : n + 1 ≤ S.card * 4)

/-- One explicit family realizing the lower bound, in every dimension ≥ 2. -/
theorem witness (n : ℕ) : 16 * (n + 1) ^ 3 ≤ (4 * (n + 1) ^ 2) ^ 2 := by
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by decide))

end LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

end
