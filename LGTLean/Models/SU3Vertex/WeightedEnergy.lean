/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BackwardBands
import LGTLean.Models.SU3Vertex.ProductBound

/-!
# An eigenvector of the integer product is determined by two boundary values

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

Let `T = H_B/2` (`Q.stepScale n t`). Let `M̃_s` (`Q.weighted s n t`) be `M_s` after conjugation by
a diagonal matrix that does not depend on `s`, and let `K_s` (`shifted`) be `M̃_s` without its last
row and first column.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.energy`:
  `2 (T² + K_s(i, i)) + Σ_{j ≠ i} |K_s(i, j) + K_s(j, i)| < 0` for every row `i`. Hence
  `⟨h, K_s h⟩ < -T² ‖h‖²` for real `h ≠ 0`.
* `LGT.SU3Vertex.LoopChart.LoopChain.two_boundary`: let `r` be real and `v ∈ ℂ^{n+1}` with
  `M_A M_B v = r v`. If `v_0 = 0` and `(M_B v)_0 = 0`, then `v = 0`.

For the second statement put `u = M_B v`, so that `M_A u = r v`. As the first entries vanish, the
inequality for `K_B` gives that `v` is small compared to `u`, and the one for `K_A` the converse,
which is impossible since `|r| ≤ T⁴` (`product_bound`). The Perron–Frobenius theorem for order
`n + 1` is the argument `pf`, proved as `ManyBody.InversePositive.perronFor`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- With `h = T²` the inequality `h + |M̃_s(j, j) - h| + (L_i + R_i)/4 < -M̃_s(i, i + 1)` holds for
`j = i` and `j = i + 1`, where `L_i` (`leftAllowance`) bounds four times the entries of row `i` of
`K_s` two or three places to the left of the diagonal, and `R_i` (`rightAllowance`) four times those
of column `i` two or three places below it. -/
theorem local_energy (i : Fin n) (before : Bool) :
    let h := Q.stepScale n t
    let M := Q.weighted s n t
    let j := if before then i.castSucc else i.succ
    h ^ 2 + |M j j - h ^ 2| + (Q.leftAllowance s n t i + Q.rightAllowance s n t i) / 4 <
      -M i.castSucc i.succ := by
  have he := edge_energy s before (counts_nonneg (rise Q.x i.val))
    (counts_nonneg (rise Q.y (n - i.succ.val))) (Nat.cast_nonneg t)
  have hy : rise Q.y (n - i.val) = rise Q.y (n - i.succ.val) + 1 := by
    rw [show n - i.val = n - i.succ.val + 1 by simp; omega, rise_succ]
  have hx : rise Q.x i.succ.val = rise Q.x i.val + 1 := rise_succ _ _
  have hc : Q.stepScale n t =
      unitScale (counts (rise Q.x i.val) + 1) (counts (rise Q.y (n - i.succ.val))) (t : ℝ) / 2 := by
    rw [Q.stepScale_eq n t (show i.succ.val ≤ n by omega), hx, counts_add_one]
  dsimp only
  rw [Q.weighted_first s _ _ _ _ rfl, Q.weighted_diag, hc, leftAllowance, rightAllowance]
  dsimp only [leftCost, rightCost] at he
  rw [mul_comm (volume _) (edgeValue _ _ _ _), mul_comm (volume _) (edgeValue _ _ _ _)] at he
  cases before <;>
    simp only [Fin.val_castSucc, Bool.false_eq_true, ite_true, ite_false, rise_succ, hy, hx,
      firstEntry, ← edgeValue_counts, ← siteValue_counts, counts_add_one] <;>
    exact he

/-- **Negative quadratic form.** The matrix `K_s`, obtained from `M̃_s` by deleting the last row
and the first column, satisfies `2 (T² + K_s(i, i)) + Σ_{j ≠ i} |K_s(i, j) + K_s(j, i)| < 0` for
every `i`. -/
theorem energy : NegativeEnergy (shifted (Q.weighted s n t)) (Q.stepScale n t ^ 2) := by
  apply EdgeBudget.energy (l := Q.leftAllowance s n t) (u := Q.rightAllowance s n t)
  constructor
  · intro i j h
    rw [weighted, scaled_apply, (Q.fiveZ s n t).far i j h, zero_mul, zero_div]
  · exact Q.weighted_second s n t
  · exact fun _ ↦ firstEntry_nonneg _ _ _ _
  · exact fun _ ↦ firstEntry_nonneg _ _ _ _
  · exact fun i ↦ Q.local_energy s n t i true
  · exact fun i ↦ Q.local_energy s n t i false
  · exact Q.backward_bands s n t

/-- **Two boundary values.** If `M_A M_B v = r v` with `r` real, `v_0 = 0` and `(M_B v)_0 = 0`,
then `v = 0`. -/
theorem two_boundary (pf : PerronFor (Fin (n + 1))) {r : ℝ} {v : Fin (n + 1) → ℂ}
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) (h₀ : v 0 = 0)
    (h₁ : ((Q.mat true n t).map Complex.ofRealHom *ᵥ v) 0 = 0) : v = 0 :=
  complex_boundary (Q.weights_pos n t) (Q.energy false n t) (Q.energy true n t)
    (sq_nonneg _) (fun _ ↦ Q.product_bound n t pf) h₀ h₁ he

end LGT.SU3Vertex.LoopChart.LoopChain

end
