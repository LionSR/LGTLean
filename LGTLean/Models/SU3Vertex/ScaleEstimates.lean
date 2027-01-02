/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ColumnBound
import LGTLean.Models.SU3Vertex.EdgeGrowth
import LGTLean.Models.SU3Vertex.EnergyPolynomials
import LGTLean.Models.SU3Vertex.LoopMatrix

/-!
# Comparison of the matrix entries with one scale

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The nonzero spectrum of the seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` on the sector with
`n + 2` kets is that of `M_A M_B / (H_A H_B)`. Here `M_s = Q.mat s n t`, of order `n + 1`, is the
matrix of `T_s T_s†` in the signed kets `(-1)^j k_j` with excess `t` for `s = false` (`A`) and
`t + 1` for `s = true` (`B`), multiplied by the number `H_s = Q.scale s n t` that clears the
denominators. Put `V(X) = X₀ X₁ X₂` (`volume`), `d_s = center s`, `p_s = adjacent s`. The nonzero
entries of column `j`, where `X = x + j` and `Y = y + n - j`, are

    row j: d_s(X, Y),   row j - 1: -V(X) p_s(X, Y),   row j - 2: -V(X) V(X - 1),
                        row j + 1: -V(Y) p_s(Y, X),   row j + 2: -V(Y) V(Y - 1).

The unit for the estimates of both matrices is `T = H_B/2` (`Q.stepScale n t`). It is the value
`H(X, Y)/2` of the product `H(X, Y) = ∏_i (t + 3 + Σ_{k ≠ i} (X_k + Y_k))` (`unitScale`) at the
triples of any column, since `X_k + Y_k` does not depend on the column.

## Main results

* `LGT.SU3Vertex.LoopChart.volume_eighth`: `8 V(X) ≤ H(X, Y)` for real `X, Y, t ≥ 0`.
* `left_volume`, `right_volume` (in `LGT.SU3Vertex.LoopChart.LoopChain`): `4 V(x + i) ≤ T` and
  `4 V(y + n - i) ≤ T` for `0 ≤ i ≤ n`.
* `LGT.SU3Vertex.LoopChart.LoopChain.backward_scale`: `T < p_s(y + n - i, x + i)`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

variable {x y : Fin 3 → ℝ} {t : ℝ}

/-- The product `H(x, y)` is symmetric in its two triples. -/
theorem unitScale_symm (x y : Fin 3 → ℝ) (t : ℝ) :
    unitScale x y t = unitScale y x t := by
  rw [unitScale, unitScale, factors_symm]

/-- `8 x₀ x₁ x₂ ≤ ∏_i (t + 3 + Σ_{k ≠ i} (x_k + y_k))` for real `x, y, t ≥ 0`. -/
theorem volume_eighth (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    8 * volume x ≤ unitScale x y t := by
  let z : Fin 3 → ℝ := ![x 1 + x 2, x 2 + x 0, x 0 + x 1]
  have hp : 0 ≤ z := by
    intro i
    fin_cases i
    · exact add_nonneg (hx 1) (hx 2)
    · exact add_nonneg (hx 2) (hx 0)
    · exact add_nonneg (hx 0) (hx 1)
  have h : z ≤ factors x y (t + 2) := by
    have h₀ : 0 ≤ y 0 := hy 0
    have h₁ : 0 ≤ y 1 := hy 1
    have h₂ : 0 ≤ y 2 := hy 2
    intro i
    fin_cases i <;> simp [z, factors] <;> linarith
  apply le_trans _ (volume_mono hp h)
  apply sub_nonneg.mp
  have hp' (i j k : Fin 3) := mul_nonneg (show 0 ≤ x i from hx i) (sq_nonneg (x j - x k))
  apply (add_nonneg (add_nonneg (hp' 0 1 2) (hp' 1 2 0)) (hp' 2 0 1)).trans_eq
  simp [z, volume]
  ring

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The unit `T = H_B/2`, half of the denominator `Q.scale true n t` of the matrix of
`T_B T_B†`. -/
def stepScale : ℝ := Q.scale true n t / 2

theorem stepScale_pos : 0 < Q.stepScale n t := half_pos (Q.scale_pos _ _ _)

/-- `T = H(x + i, y + n - i)/2` for every `0 ≤ i ≤ n`. -/
theorem stepScale_eq {i : ℕ} (hi : i ≤ n) :
    Q.stepScale n t =
      unitScale (counts (rise Q.x i)) (counts (rise Q.y (n - i))) (t : ℝ) / 2 := by
  rw [stepScale, scale_eq _ _ _ _ hi]
  simp only [denominator, rates, unitScale, ite_true]

/-- `4 V(x + i) ≤ T` for `0 ≤ i ≤ n`. -/
theorem left_volume {i : ℕ} (hi : i ≤ n) :
    4 * volume (counts (rise Q.x i)) ≤ Q.stepScale n t := by
  rw [stepScale_eq _ _ _ hi]
  linarith only [volume_eighth (counts_nonneg (rise Q.x i))
    (counts_nonneg (rise Q.y (n - i))) (Nat.cast_nonneg t)]

/-- `4 V(y + n - i) ≤ T` for `0 ≤ i ≤ n`. -/
theorem right_volume {i : ℕ} (hi : i ≤ n) :
    4 * volume (counts (rise Q.y (n - i))) ≤ Q.stepScale n t := by
  rw [stepScale_eq _ _ _ hi, unitScale_symm]
  linarith only [volume_eighth (counts_nonneg (rise Q.y (n - i)))
    (counts_nonneg (rise Q.x i)) (Nat.cast_nonneg t)]

/-- `T < p_s(y + n - i, x + i)` for `0 ≤ i ≤ n` and both species. -/
theorem backward_scale {i : ℕ} (hi : i ≤ n) :
    Q.stepScale n t < adjacent s (rise Q.y (n - i)) (rise Q.x i) t := by
  rw [stepScale_eq _ _ _ hi, unitScale_symm, ← edgeValue_counts]
  exact edge_scale _ (counts_nonneg _) (counts_nonneg _) (Nat.cast_nonneg _)

end LoopChain

end LGT.SU3Vertex.LoopChart

end
