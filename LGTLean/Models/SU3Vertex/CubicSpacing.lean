/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EqualLegs
import LGTLean.Models.SU3Vertex.ChainGram
import LGTLean.Net.Krylov.DiagonalMass

/-!
# The cubic operator on a vertex with three equal legs

The naive kets of a sector of a trivalent `SU(3)` vertex form a chain on which the cubic operator
`X = tr E₀E₀E₁ + tr E₁E₀E₀ - tr E₀E₁E₁ - tr E₁E₁E₀` (`cubicOperator`) is tridiagonal.

This file treats equal legs: the residual counts are zero (`equalLegs : LoopChain`), so ket `i` of
the chain with `N + 1` kets has the power `i` of each of the three links of one cyclic
orientation, the power `N - i` of the other three, and `t` unpaired determinants. Each leg carries
the irreducible representation `(N + t, N)`. The signed ket is `e_i = (-1)^i ket_i`
(`ketAt N t i`).

The cubic operator acts by

  `X e_i = d_i e_i + 4 i³ e_{i-1} - 4 (N - i)³ e_{i+1}`,

and the diagonal satisfies `d_i - d_{i+1} ≥ 4 t²`. So for large `t` the diagonal dominates.

Let `z_i > 0` be the coefficients of the zero mode of the seventh Casimir operator in the `e_i`
(`equalLegs.amplitude`), for `N = n + 1`. The off-diagonal coefficients remain bounded by `4 N³`
after rescaling the kets by `z_i`. This is the second result. Both are used in
`CubicOverlapEstimate.lean` to bound the overlaps of different kets.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.down`,
  `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.up`,
  `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.diag` — the coefficients `4 i³`, `4 (N - i)³`,
  `d_i`.
* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.ketAt` — the signed ket `e_i`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.action` — the action of the cubic operator.
* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.gap` — the spacing of the diagonal.
* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.residual` — the bound on the rescaled off-diagonal
  coefficients.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

open ManyBody ManyBody.InversePositive ManyBody.ThreeTerm

variable (N n t : ℕ)

/-- The coefficient `4 i³` of `e_{i-1}` in the cubic operator applied to the signed ket `e_i`. -/
def down (i : ℕ) := 4 * (i : ℝ) ^ 3

/-- The number `4 (N - i)³`. The coefficient of `e_{i+1}` in the cubic operator applied to `e_i`
is its negative. -/
def up (i : ℕ) := down (N - i)

/-- The diagonal coefficient `d_i` of the cubic operator on ket `i`, as a real number. -/
def diag (i : ℕ) := (chainDiagonal t 0 0 0 N N N i).re

/-- The signed ket `e_i = (-1)^i ket_i` of the chain with `N + 1` kets, equal legs and excess `t`.
-/
def ketAt := equalLegs.signedKet false N t

/-- Let `z_i` be the coefficients of the zero mode of the seventh Casimir operator for
`N = n + 1`, and `R = 4 N³`. The numbers `4 i³` and `4 (N - i)³` are at most `R`, and
`4 (i + 1)³ z_{i+1} ≤ R z_i`, `4 (N - i)³ z_i ≤ R z_{i+1}` for `i < N`. -/
theorem residual :
    ResidualBand (n + 1) down (up (n + 1)) (equalLegs.amplitude n t) (down (n + 1)) where
  pos _ := equalLegs.amplitude_pos n t
  nn := by unfold down; positivity
  left := by simp [down]
  right := by simp [up, down]
  down i hi := by unfold down; exact ⟨by positivity, by gcongr⟩
  up i hi := by unfold up down; exact ⟨by positivity, by gcongr; omega⟩
  prev i hi := by
    unfold down
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((equalLegs_profile n t).prev hi) (by norm_num)
  next i hi := by
    unfold up down
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((equalLegs_profile n t).next hi) (by norm_num)

/-- The diagonal of the cubic operator decreases by at least `4 t²` from ket `i` to ket `i + 1`. -/
theorem gap (i : ℕ) (hi : i < N) : 4 * (t : ℝ) ^ 2 ≤ diag N t i - diag N t (i + 1) :=
  (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 28)).trans
    (chainDiagonal_charge t 0 0 0 N N N (by simpa [chainLength] using hi))

/-- The signed ket `e_i` is `(-1)^i` times the `i`-th ket of the chain that starts at the powers
`0, 0, 0, N, N, N`. -/
theorem ketAt_eq (i : ℕ) :
    ketAt N t i = alt ℂ (chainKet false t 0 0 0 N N N) i := by
  simp [ketAt, signedKet, equalLegs, alt, state, chainKet, triangle, rise]

/-- The signed ket `e_i` is a harmonic polynomial. -/
theorem harmonicAt (i : ℕ) : ketAt N t i ∈ harmonic := by
  rw [ketAt_eq, alt]
  exact Submodule.smul_mem _ _ (chainKet_mem_harmonic _ _ _ _ _ _ _ _ _)

/-- For `i ≤ N` the cubic operator maps `e_i` to `d_i e_i + 4 i³ e_{i-1} - 4 (N - i)³ e_{i+1}`. -/
theorem action {i : ℕ} (hi : i ≤ N) :
    cubicOperator (ketAt N t i) = (diag N t i : ℂ) • ketAt N t i +
      (down i : ℂ) • ketAt N t (i - 1) - (up N i : ℂ) • ketAt N t (i + 1) := by
  have hd (j : ℕ) : (down j : ℂ) = chainLower 0 0 0 j := by
    simp [down, chainLower]; ring
  have hu (j : ℕ) : (up N j : ℂ) = chainUpper N N N j := by
    simp [up, down, chainUpper]; ring
  simp only [ketAt_eq, diag, chainDiagonal_real, hd, hu, alt, map_smul]
  cases i with
  | zero =>
    rw [cubicOperator_chainKet_zero false t N N N (by decide), chainLower_zero (by decide)]
    module
  | succ i =>
    rw [cubicOperator_chainKet_succ _ _ _ _ _ _ _ _ (by simpa [chainLength] using hi),
      Nat.add_sub_cancel, pow_succ, pow_succ]
    module

end LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

end
