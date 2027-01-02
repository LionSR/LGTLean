/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RatioParameters

/-!
# The equations of the zero eigenvector as a system for ratios

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

On the chain with `n + 2` kets, the absolute values `z_0, …, z_{n+1}` of the coordinates of the
zero eigenvector of the seventh Casimir operator satisfy the equations, for `0 ≤ i ≤ n`,

    Y_i Y_{i-1} z_{i-1} + Y_i p_i z_i = X_{i+1} q_i z_{i+1} + X_{i+1} X_{i+2} z_{i+2},
    X_i = V(x + i),  Y_i = V(y + n + 1 - i),
    p_i = edgeNear (y + n - i) (x + i) t,  q_i = edgeNear (x + i) (y + n - i) t,

where `V(x) = x₀ x₁ x₂`. Here `z_{-1} = z_{n+2} = 0`: the first equation has no first term and the
last has no fourth term. Since each triple has a zero entry, `X_0 = 0` and `Y_{n+1} = 0`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.ratioData`: these coefficients as a
  `ManyBody.FourTerm.RatioData n`. This structure includes the inequalities
  `16 X_{i+1} q_i ≤ p_i p_{i+1}` and `16 Y_{i+1} p_{i+1} ≤ q_i q_{i+1}`, by which the iteration for
  the ratios `z_{i+1} / z_i` is a contraction.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.ratios_regular`: for every chain the coefficients satisfy
  `ManyBody.FourTerm.RatioData.Regular`, the inequalities between consecutive rows, read in both
  directions, that imply log-concavity of `z`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

/-- The product `V(x + j) = (x₀ + j)(x₁ + j)(x₂ + j)`, as a real number. -/
def volAt (x : Fin 3 → ℕ) (j : ℕ) : ℝ := volume (counts (rise x j))

/-- The coefficient `p_i = edgeNear (y + n - i) (x + i) t`. -/
def ratioP (i : ℕ) : ℝ := edgeNear (rise Q.y (n - i)) (rise Q.x i) t

/-- The coefficient `q_i = edgeNear (x + i) (y + n - i) t`. -/
def ratioQ (i : ℕ) : ℝ := edgeNear (rise Q.x i) (rise Q.y (n - i)) t

/-- `V(x + j) > 0` for `j > 0`. -/
theorem volAt_pos (x : Fin 3 → ℕ) {j : ℕ} (hj : 0 < j) :
    0 < volAt x j := volume_pos _ (rise_pos x hj)

/-- `V(x) = 0` if one of the entries of `x` is zero. -/
theorem volAt_zero (x : Fin 3 → ℕ) (h : ∃ i, x i = 0) : volAt x 0 = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [volAt, rise_zero, volume_zero _ hi]

/-- `16 X_{i+1} q_i ≤ p_{i+1} p_i` for consecutive rows `i, i + 1`. -/
theorem small_left {i : ℕ} (hi : i < n) :
    16 * (volAt Q.x (i + 1) * Q.ratioQ n t i) ≤ Q.ratioP n t (i + 1) * Q.ratioP n t i := by
  simp only [volAt, ratioP, ratioQ, show n - i = n - (i + 1) + 1 by omega, rise_succ]
  exact Ratios.small _ _ _

/-- `16 Y_{i+1} p_{i+1} ≤ q_i q_{i+1}` for consecutive rows `i, i + 1`. -/
theorem small_right {i : ℕ} (hi : i < n) :
    16 * (volAt Q.y (n + 1 - (i + 1)) * Q.ratioP n t (i + 1)) ≤
      Q.ratioQ n t i * Q.ratioQ n t (i + 1) := by
  simp only [volAt, ratioP, ratioQ, Nat.add_sub_add_right, show n - i = n - (i + 1) + 1 by omega,
    rise_succ]
  exact Ratios.small _ _ _

/-- The coefficients `X_i, Y_i, p_i, q_i` of the equations for the `n + 2` coordinates of the zero
eigenvector, with their signs, boundary values and smallness conditions. -/
def ratioData : RatioData n where
  x := volAt Q.x
  y := fun i ↦ volAt Q.y (n + 1 - i)
  p := Q.ratioP n t
  q := Q.ratioQ n t
  left := volAt_zero _ Q.hx
  right := by rw [Nat.sub_self, volAt_zero _ Q.hy]
  xp i _ := volAt_pos _ (Nat.succ_pos _)
  yp i hi := volAt_pos _ (by omega)
  pp _ _ := edgeNear_pos _ _ _
  qp _ _ := edgeNear_pos _ _ _
  smallX _ := Q.small_left n t
  smallY _ := Q.small_right n t

/-- **Regularity.** For every loop chain, every `n` and `t`, consecutive rows of the coefficients
satisfy the inequalities `ManyBody.FourTerm.Forward` in both directions. -/
theorem ratios_regular : (Q.ratioData n t).Regular := by
  intro i hi
  simp only [ratioData, volAt, ratioP, ratioQ,
    show n + 1 - i = n - (i + 1) + 1 + 1 by omega,
    show n + 1 - (i + 1) = n - (i + 1) + 1 by omega,
    show n + 1 - (i + 2) = n - (i + 1) by omega, show n - i = n - (i + 1) + 1 by omega,
    rise_succ]
  exact ⟨Ratios.forward _ _ _, Ratios.forward _ _ _⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
