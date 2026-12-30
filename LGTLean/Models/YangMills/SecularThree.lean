/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ModesThree

/-!
# Evaluating the SU(3) second-order spectral polynomial in linear work

The common sum of squared amplitudes is read once before the fold.
The scalar factors can have quadratic multiplicity. Splitting each
power into two with exponents bounded by D gives a linear work bound
even when using repeated multiplication. This is a count of scalar
operations after supplying the D cosines, not a bound on bit cost or
on the accuracy of floating point evaluation.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

open Polynomial

/-- Split a potentially large exponent into a base-b quotient and remainder. -/
def splitPower (z : ℂ) (b n : ℕ) : ℂ := (z ^ b) ^ (n / b) * z ^ (n % b)

theorem splitPower_eq (z : ℂ) (b n : ℕ) : splitPower z b n = z ^ n := by
  rw [splitPower, ← pow_mul, ← pow_add, Nat.div_add_mod]

/-- All inner and outer exponents of both scalar factors are at most D. -/
theorem splitPower_bounds (hD : 1 ≤ D) {n : ℕ} (hn : n ≤ D.choose 2) :
    n / D ≤ D ∧ n % D < D := by
  have h : n ≤ D * D := by
    rw [Nat.choose_two_right] at hn
    exact hn.trans ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  exact ⟨(Nat.div_le_div_right h).trans_eq (Nat.mul_div_cancel _ hD), Nat.mod_lt _ hD⟩

/-- Two passes over the directions, without a matrix or a list of modes.
The first sums the Laplacian. The second evaluates the secular factor.
In D = 2 the two scalar branches already give the answer. -/
def blochValueThree (a β : ℝ) (k : Fin D → ℝ) (z : ℂ) : ℂ :=
  let r := laplaceWave k
  let e := evenCenter D a β
  let o := oddCenter D a β
  let t := evenHopping a β
  let moving := o + oddHopping a β * r
  if D = 2 then (z - (e + t * (8 - r) : ℝ)) * (z - moving)
  else
    let s := 4 * D - r
    let c := fun μ ↦ 2 + 2 * Real.cos (k μ)
    let f := secularValue (fun i ↦ ((e + t * (s - 2 * c i) : ℝ) : ℂ))
      (fun i ↦ ((t * c i : ℝ) : ℂ)) z (List.finRange D)
    splitPower (z - e) D (D.choose 2 - D) * f *
      (splitPower (z - o) D (D.choose 2 - (D - 1)) * (z - moving) ^ (D - 1))

/-- **The linear-work evaluation is the full characteristic polynomial**
of a matrix of size D(D−1), including every repeated factor. -/
theorem blochValueThree_eq (hD : 2 ≤ D) (a β : ℝ) (k : Fin D → ℝ) (z : ℂ) :
    blochValueThree a β k z = (blochThree a β fun μ ↦ k μ).charpoly.eval z := by
  by_cases h : D = 2
  · subst D
    simp only [blochValueThree, ite_true, charpoly_blochThree_two, eval_mul, eval_sub, eval_X,
      eval_C, evenSquare, oddMoving]
  · rw [eval_charpoly_blochThree (by omega)]
    unfold pairDiagonal pairWeight
    simp only [blochValueThree, h, ite_false, normSqSum_plusWave, norm_sq_plusWave,
      oddMoving, splitPower_eq]

end LGT.YangMills

end
