/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingLongTime

/-!
# Correlations of block spins at two times

Consider the classical ferromagnetic Ising model on the space-time torus `(ℤ/L)² × ℤ/N`, with bond
parameter `tanh y` on spatial bonds and `w` on temporal bonds, for `0 ≤ w < 1` and `y ≥ 0`.
`timePair L N w y` is its two-point function and `pt L N p u` is the vertex at position `p` and time
`u`. For a finite set `D` of positions let
`B_D(u, v) = ⟨(∑_{p ∈ D} σ_{(p,u)}) (∑_{q ∈ D} σ_{(q,v)})⟩` (`timeBlock w y D u v`).

This function depends on `v − u` only and satisfies `0 ≤ B_D(u, v) ≤ B_D(0, 0)`. The upper bound is
`2xy ≤ x² + y²` under the expectation, together with translation invariance in time.

## Main definitions

* `LGT.Ising.Boundary.timeBlock`: the correlation of the block spins at two times.

## Main results

* `LGT.Ising.Boundary.timeBlock_shift`: invariance under translations in time.
* `LGT.Ising.Boundary.timeBlock_le`: the bound by the value at equal times.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement

variable {L N : ℕ} [NeZero L] [NeZero N] {w y : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)

/-- The correlation `∑_{p,q ∈ D} ⟨σ_{(p,u)} σ_{(q,v)}⟩` of the sums of the spins over `D` at the
times `u` and `v`. -/
def timeBlock (w y : ℝ) (D : Finset (𝕍)) (u v : ZMod N) :=
  ∑ p ∈ D, ∑ q ∈ D, timePair L N w y (pt L N p u) (pt L N q v)

theorem timeBlock_comm (w y : ℝ) (D : Finset (𝕍)) (u v : ZMod N) :
    timeBlock w y D u v = timeBlock w y D v u := by
  unfold timeBlock
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ timePair_comm _ _ _ _

/-- Translation invariance in time: `B_D(u, v) = B_D(0, v − u)`. -/
theorem timeBlock_shift (w y : ℝ) (D : Finset (𝕍)) (u v : ZMod N) :
    timeBlock w y D u v = timeBlock w y D 0 (v - u) := by
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  simpa only [add_zero, zero_add, sub_add_cancel] using timePair_add w y p q 0 0 (v - u) u

private theorem timeBlock_eq (w y : ℝ) (D : Finset (𝕍)) (u v : ZMod N) :
    timeBlock w y D u v = mean (bsrc (sides L N)) (bdst (sides L N))
      (dirCoupling _ (spaceTime (Real.tanh y) w))
      (fun σ ↦ (∑ p ∈ D, spin {pt L N p u} σ) * (∑ p ∈ D, spin {pt L N p v} σ)) := by
  unfold timeBlock timePair mean coupledMean
  simp only [← sum_div]
  congr 1
  rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
  exact sum_congr rfl fun _ _ ↦ by rw [sum_mul_sum, sum_mul]; simp only [sum_mul]

variable (hw : 0 ≤ w) (hw₁ : w < 1) (hy : 0 ≤ y)

include hw hw₁ hy

theorem timeBlock_nonneg (D : Finset (𝕍)) (u v : ZMod N) : 0 ≤ timeBlock w y D u v :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ timePair_nonneg hw hw₁ hy _ _

/-- For `0 ≤ w < 1` and `y ≥ 0`, the correlation of a block spin at two times is at most its second
moment at one time. -/
theorem timeBlock_le (D : Finset (𝕍)) (u v : ZMod N) :
    timeBlock w y D u v ≤ timeBlock w y D (0 : ZMod N) 0 := by
  have hh : 2 * timeBlock w y D u v ≤ timeBlock w y D u u + timeBlock w y D v v := by
    rw [timeBlock_eq, timeBlock_eq, timeBlock_eq, mean, mean, mean, coupledMean, coupledMean,
      coupledMean, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (circleSum_pos hw hy).le
    refine sum_le_sum fun σ _ ↦ ?_
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (coupledWeight_nonneg
      (t := dirCoupling (sides L N) (spaceTime (Real.tanh y) w))
      (fun e ↦ (spaceTime_mem hw hw₁ hy e.2).1) (fun e ↦ (spaceTime_mem hw hw₁ hy e.2).2.le) σ)
    linarith only [sq_nonneg ((∑ p ∈ D, spin {pt L N p u} σ) - (∑ p ∈ D, spin {pt L N p v} σ))]
  rw [timeBlock_shift _ _ _ u u, timeBlock_shift _ _ _ v v, sub_self, sub_self] at hh
  linarith

end LGT.Ising.Boundary
