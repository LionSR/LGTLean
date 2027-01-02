/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RatioCertificates

/-!
# Consecutive rows of the zero equations at natural numbers

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The absolute values `z_i` of the coordinates of the zero eigenvector of the seventh Casimir
operator satisfy a linear equation with four terms for each `i`, with coefficients that are
products of `V(X) = X₀ X₁ X₂` and `edgeNear`. Here the polynomial inequalities of
`RatioCertificates.lean` are evaluated at natural numbers, for two consecutive rows with the
triples `(x, y + 1)` and `(x + 1, y)`. Entries of `x` and `y` may be zero. Put

    p_i = edgeNear (y + 1) x t,   p_{i+1} = edgeNear y (x + 1) t,
    q_i = edgeNear x (y + 1) t,   q_{i+1} = edgeNear (x + 1) y t.

## Main results

* `LGT.SU3Vertex.LoopChart.Ratios.small`: `16 V(x + 1) q_i ≤ p_i p_{i+1}`.
* `LGT.SU3Vertex.LoopChart.Ratios.forward`: the numbers `V(x), V(x + 1), V(x + 2)`,
  `V(y + 1), V(y)` and `p_i, p_{i+1}, q_i, q_{i+1}` satisfy the inequalities
  `ManyBody.FourTerm.Forward`, from which the monotonicity of the ratios `z_{i+1} / z_i`, up to
  explicit factors, is derived.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Ratios

open ManyBody.PolynomialCertificate ManyBody.FourTerm

variable (x y : Fin 3 → ℕ) (t : ℕ)

/-- At natural numbers, `start` is the coefficient `p_i = edgeNear (y + 1) x t`. -/
theorem start_counts :
    start (counts x) (counts y) (t : ℝ) = edgeNear (y + 1) x t := by
  simp only [start, edgeNear, rates, ite_true, counts_add_one]

/-- At natural numbers, `finish` is the coefficient `p_{i+1} = edgeNear y (x + 1) t`. -/
theorem finish_counts :
    finish (counts x) (counts y) (t : ℝ) = edgeNear y (x + 1) t := by
  simp only [finish, edgeNear, rates, ite_true, counts_add_one]

/-- `16 V(x + 1) q_i ≤ p_i p_{i+1}`: the interaction between consecutive equations is small. -/
theorem small :
    16 * (volume (counts (x + 1)) * edgeNear x (y + 1) t) ≤
      edgeNear y (x + 1) t * (edgeNear (y + 1) x t : ℝ) := by
  have h := (data (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)).2.2
  rwa [start_counts, finish_counts, finish_counts, ← counts_add_one] at h

/-- `V(x + 1) < V(x + 2)` for every triple of natural numbers. -/
theorem volume_grows :
    (volume (counts (x + 1)) : ℝ) < volume (counts (x + 1 + 1)) := by
  have h (j) : 0 < (counts (x + 1) j : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [counts_add_one (x + 1), volume, volume]
  simp only [Pi.add_apply, Pi.one_apply]
  have := h 0
  have := h 1
  have := h 2
  gcongr <;> linarith

/-- **The inequalities for two consecutive rows**, in the form `ManyBody.FourTerm.Forward`: growth
of the coefficients `p`, `V(x + 1) < V(x + 2)`, and the two slope inequalities with the constants
`3` and `5`. -/
theorem forward :
    Forward (volume (counts x)) (volume (counts (x + 1))) (volume (counts (x + 1 + 1)))
      (volume (counts (y + 1))) (volume (counts y)) (edgeNear (y + 1) x t)
      (edgeNear y (x + 1) t) (edgeNear x (y + 1) t) (edgeNear (x + 1) y t) := by
  have h := data (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  have hh := slopes (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  simp only [start_counts, finish_counts, ← counts_add_one] at h hh
  exact ⟨⟨volume_nonneg _, volume_pos _ fun _ ↦ Nat.succ_pos _, edgeNear_pos _ _ _,
    h.1, edgeNear_pos _ _ _, h.2.1⟩, volume_grows _, hh.1, hh.2⟩

end LGT.SU3Vertex.LoopChart.Ratios

end
