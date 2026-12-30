/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.EffectiveCost

/-!
# Relative estimates for the discounted exterior cost

The cost of one occupied link has an absolute uncertainty bounded by a
fraction of the fundamental Casimir. For a charge growing with the rank,
the bare cost is much larger. We give a range in which the relative
uncertainty is at most `2/N`, even after arbitrary splitting.
-/

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {w r ρ : ℝ} {q : ZMod N}

omit [NeZero N] in
/-- Reduce inhomogeneous link costs to a common relative deduction. -/
theorem mul_effectiveFluxCost_le (hw : 0 ≤ w) (hr : r ≤ w * ρ) (q : ZMod N) :
    w * effectiveFluxCost 1 ρ q ≤ effectiveFluxCost w r q := by
  by_cases hq : q = 0
  · simp [hq, effectiveFluxCost_zero]
  rw [effectiveFluxCost, ite_eq_right hq, effectiveFluxCost, ite_eq_right hq, one_mul,
    one_mul, mul_min_of_nonneg _ _ hw, mul_sub, mul_left_comm w, mul_sub]
  exact min_le_min (sub_le_sub le_rfl hr)
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hr) (by positivity))

/-- If `m (k+1) ≥ N-1` then the entire range of the usual strong-coupling
criterion lies on the unsplit branch. -/
theorem fundamentalCasimir_div_le {k : ℕ}
    (hm : N - 1 ≤ (k + 1) * q.valMinAbs.natAbs) :
    fundamentalCasimir (Fin N) / (k + 1) ≤
      (((N : ℝ) + 1) / N) / 2 * q.valMinAbs.natAbs := by
  have h : (N : ℝ) - 1 ≤ (k + 1 : ℝ) * q.valMinAbs.natAbs := by
    have h' : ((N - 1 : ℕ) : ℝ) ≤ (k + 1 : ℝ) * q.valMinAbs.natAbs := by exact_mod_cast hm
    rwa [Nat.cast_sub (NeZero.one_le : 1 ≤ N), Nat.cast_one] at h'
  rw [div_le_iff₀ (by positivity), ← exteriorCasimir_one, exteriorCasimir, Nat.cast_one]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (((N : ℝ) + 1) / N) / 2 by positivity)
  convert h' using 1 <;> ring

/-- The scale where the ordinary strong-coupling criterion already
guarantees a positive binding margin for every fragmentation. -/
theorem fundamentalCasimir_div_lt {k : ℕ}
    (hm : N - 1 < (k + 1) * (q.valMinAbs.natAbs - 1)) :
    fundamentalCasimir (Fin N) / (k + 1) <
      (((N : ℝ) + 1) / N) / 2 * ((q.valMinAbs.natAbs : ℝ) - 1) := by
  have hq : 1 ≤ q.valMinAbs.natAbs := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le, mul_zero] at hm
    omega
  have h : ((N - 1 : ℕ) : ℝ) < (k + 1 : ℝ) * ((q.valMinAbs.natAbs - 1 : ℕ) : ℝ) :=
    by exact_mod_cast hm
  rw [Nat.cast_sub (NeZero.one_le : 1 ≤ N), Nat.cast_sub hq, Nat.cast_one] at h
  rw [div_lt_iff₀ (by positivity), ← exteriorCasimir_one, exteriorCasimir, Nat.cast_one]
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h' := mul_lt_mul_of_pos_left h (show 0 < (((N : ℝ) + 1) / N) / 2 by positivity)
  convert h' using 1 <;> ring

/-- In the unsplit range the relative loss is at most `1/(N-m) ≤ 2/N`. -/
theorem relative_le_effectiveFluxCost (hq : q ≠ 0)
    (hr : ρ ≤ (((N : ℝ) + 1) / N) / 2 * q.valMinAbs.natAbs) :
    (1 - 2 / (N : ℝ)) * fluxCost q ≤ effectiveFluxCost 1 ρ q := by
  rw [effectiveFluxCost_eq_sub hq (by linarith only [hr]), one_mul, sub_mul, one_mul]
  refine sub_le_sub le_rfl (hr.trans ?_)
  have h : (2 : ℝ) * q.valMinAbs.natAbs ≤ N := by
    exact_mod_cast (show 2 * q.valMinAbs.natAbs ≤ N by
      have := ZMod.natAbs_valMinAbs_le q
      omega)
  rw [fluxCost_eq_minAbs, exteriorCasimir]
  have hs := mul_le_mul_of_nonneg_left
    (show (N : ℝ) ≤ 2 * (N - (q.valMinAbs.natAbs : ℝ)) by linarith)
    (show 0 ≤ (q.valMinAbs.natAbs : ℝ) by positivity)
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  field_simp
  linarith only [hs]

/-- The loss on the discrete curvature of the Casimir is at most twice
the deduction if the latter is at most half the curvature. -/
theorem fluxCost_add_curvature_le_effectiveFluxCost (hq : q ≠ 0)
    (hr : 2 * ρ ≤ ((N : ℝ) + 1) / N) :
    fluxCost (q + 1) + fluxCost (q - 1) + (((N : ℝ) + 1) / N - 2 * ρ) ≤
      2 * effectiveFluxCost 1 ρ q := by
  have hm : (1 : ℝ) ≤ q.valMinAbs.natAbs := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (show q.valMinAbs.natAbs ≠ 0 by simpa using hq)
  have h := le_mul_of_one_le_right (show 0 ≤ ((N : ℝ) + 1) / N by positivity) hm
  rw [effectiveFluxCost_eq_sub hq (by rw [one_mul]; exact hr.trans h), one_mul]
  linarith only [fluxCost_second_difference q hq]

end LGT.RepFunctions
