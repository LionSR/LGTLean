/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundConcavity
import LGTLean.Net.LogConcavity.Tails

/-!
# Gaussian tails of the coefficients of the zero eigenvector

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

On the sector of dimension `d = n + 2`, the zero eigenvector of the seventh Casimir operator is
`Σ_i (-1)^i z_i k_i` with `z_i > 0` (`Q.amplitude n t i`).

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.curvature`: `exp(2/(d + 1)) z_i z_{i+2} ≤ z_{i+1}²` for
  `0 ≤ i < n`.
* `LGT.SU3Vertex.LoopChart.LoopChain.ground_tail`: if `z_m` is a maximum, then

    Σ_{|i - m| > k} z_i ≤ exp(-k(k + 1)/(d + 1)) Σ_i z_i.

The bounds depend only on `d`, not on `x`, `y`, `t`. For the first, log-concavity holds with the
additional factors `V(x + j + 1) / V(x + j)`, `j = i + 1`, and the analogue for `y`, where
`V(x + j) = (x₀ + j)(x₁ + j)(x₂ + j)`. An entry of `x` is zero, which alone contributes the factor
`(j + 1)/j`, and one of the two distances `i + 1`, `n - i` is at most `(n + 1)/2`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.LogConcavity

/-- If an entry of `x` is zero, then `(j + 1) V(x + j) ≤ j V(x + j + 1)`. -/
theorem volAt_step (x : Fin 3 → ℕ) (hz : ∃ i, x i = 0) (j : ℕ) :
    ((j : ℝ) + 1) * volAt x j ≤ j * volAt x (j + 1) := by
  obtain ⟨i, hi⟩ := hz
  have h0 : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 := by
    fin_cases i <;> first | exact .inl hi | exact .inr (.inl hi) | exact .inr (.inr hi)
  rw [← sub_nonneg]
  rcases h0 with h | h | h <;>
    simp only [volAt, volume, counts, rise, h, zero_add, Nat.cast_add, Nat.cast_one] <;>
    ring_nf <;> positivity

/-- `exp(2/(N + 2)) j ≤ j + 1` for `2j ≤ N`. -/
private theorem exp_factor {N j : ℕ} (hj : 2 * j ≤ N) :
    Real.exp (2 * (1 / ((N : ℝ) + 2))) * j ≤ (j : ℝ) + 1 := by
  let a := 2 * (1 / ((N : ℝ) + 2))
  have he := Real.add_one_le_exp (-a)
  rw [Real.exp_neg] at he
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos a).le
  rw [mul_inv_cancel₀ (Real.exp_pos a).ne'] at hm
  have hj' : (2 : ℝ) * j ≤ N := by exact_mod_cast hj
  have hu : (j : ℝ) ≤ (-a + 1) * (j + 1 : ℝ) := by
    dsimp only [a]
    field_simp
    linarith
  exact (mul_le_mul_of_nonneg_left hu (Real.exp_pos a).le).trans (by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hm)

/-- If an entry of `x` is zero, `j > 0` and `2j ≤ N`, then
`exp(2/(N + 2)) V(x + j) ≤ V(x + j + 1)`. -/
theorem volAt_exp (x : Fin 3 → ℕ) (hz : ∃ i, x i = 0) {N j : ℕ}
    (hj : 0 < j) (hle : 2 * j ≤ N) :
    Real.exp (2 * (1 / ((N : ℝ) + 2))) * volAt x j ≤ volAt x (j + 1) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hj)
  rw [← mul_assoc, mul_comm (j : ℝ)]
  exact (mul_le_mul_of_nonneg_right (exp_factor hle) (volAt_pos x hj).le).trans
    (volAt_step x hz j)

/-- **Uniform log-concavity.** `exp(2/(n + 3)) z_i z_{i+2} ≤ z_{i+1}²` for `i < n`, where `n + 2`
is the dimension of the sector. -/
theorem curvature :
    Curvature (n + 1) (1 / ((n + 1 : ℕ) + 2 : ℝ)) (Q.amplitude n t) where
  nonneg := by positivity
  pos _ := Q.amplitude_pos n t
  ratio i hi := by
    obtain ⟨hx, hy⟩ := Q.amplitude_volume n t (i := i) (by omega)
    have hp := mul_pos (Q.amplitude_pos n t (i := i) (by omega))
      (Q.amplitude_pos n t (i := i + 2) hi)
    by_cases he : 2 * (i + 1) ≤ n + 1
    · apply le_of_mul_le_mul_left _ (volAt_pos Q.x (Nat.succ_pos i))
      rw [← mul_assoc, mul_comm (volAt _ _)]
      exact (mul_le_mul_of_nonneg_right
        (volAt_exp Q.x Q.hx (Nat.succ_pos i) he) hp.le).trans hx.le
    · have hj : 0 < n - i := by omega
      apply le_of_mul_le_mul_left _ (volAt_pos Q.y hj)
      rw [← mul_assoc, mul_comm (volAt _ _)]
      exact (mul_le_mul_of_nonneg_right (volAt_exp Q.y Q.hy hj (N := n + 1) (by omega))
        hp.le).trans hy.le

/-- The bound `exp(-k(k + 1)/(n + 3))` for the relative weight at distance more than `k` from a
maximum, on a sector of dimension `n + 2`. -/
def tailBudget (n k : ℕ) := Real.exp (-(k : ℝ) * (k + 1) / (n + 3))

/-- The bound in the form with the constant `1/((n + 1) + 2)` of `curvature`. -/
theorem tailBudget_eq (k : ℕ) : Real.exp (-(1 / ((n + 1 : ℕ) + 2 : ℝ)) * k * (k + 1)) =
    tailBudget n k := by
  unfold tailBudget
  congr 1
  push_cast
  ring

/-- **Gaussian tail.** If `z_m` is a maximum of `z`, then
`Σ_{|i - m| > k} z_i ≤ exp(-k(k + 1)/(n + 3)) Σ_i z_i` for every `k`. -/
theorem ground_tail {m : ℕ} (hm : ManyBody.LogConcavity.Mode (n + 1) (Q.amplitude n t) m) (k : ℕ) :
    ∑ i ∈ (window (n + 1) m k)ᶜ, Q.amplitude n t i ≤
      tailBudget n k * ∑ i : Fin (n + 2), Q.amplitude n t i := by
  rw [← tailBudget_eq]
  exact (Q.curvature n t).tail hm k

end LGT.SU3Vertex.LoopChart.LoopChain

end
