/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicFactorLimit

/-!
# The transition matrix between eigenbases for `t` and `t + 1` determinants has positive entries

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of order
`n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`. For `ζ = 1` and `ρ = s.rho n t = (t + 1) (w + t + 2)`,
`w = 3 n + a + b + c + d`, the matrix `4 C` plus a constant is that of the cubic operator
(`cubicOperator`) in the `n + 1` naive kets of a sector of a trivalent `SU(3)` vertex with `t`
unpaired determinants.

The columns of `V_n(t) = s.basis n 1 (s.rho n t)` are the eigenvectors of `C`, ordered by
decreasing eigenvalue and normalised by `∑ i, (-1)^i V_{ij} = (-1)^j`.

Main result: for every `t ≥ 0` all entries of `P(t) = V_n(t + 1)⁻¹ V_n(t)` (`s.first n t`) are
positive.

The proof is by continuity in `z = 1/(t + 1) ∈ [0, 1]`. Let `M(z)` be the rescaled matrix of the
companion, whose off-diagonal entries are positive for `z ≠ 0` (`CubicPartnerSigns.lean`). The
quadratic equation for the rows of `P` (`Excess.first_modes`) becomes

  `c_{ij}(z) (Pᵀ)_{ij} = 2 (z u + z) z³ (Mᵀ Pᵀ)_{ij}`,   `c_{ij}(0) = 2 (i - j)²`,

with `u = s.ratioGap n t`.

At `z = 0` the matrix `P` is the identity, and `c_{ij}(0) > 0` at each of its zeros. So the
entries of `P` cannot become negative near `z = 0`. For `z > 0` a zero in a nonnegative column
would force the column to vanish, which is impossible since `P` is invertible
(`ManyBody.CommutingPencil.continue_columns`).

This proves the first sign condition on the factors in the stronger question of
`docs/conjectures/seventh_casimir.md` (motivation,
arXiv:2407.19181v2, lines 883–885).

## Main definitions

* `LGT.SU3Vertex.Excess.firstCoefficient` — the function `c_{ij}(z)`.

## Main results

* `LGT.SU3Vertex.Excess.first_equation` — the equation for `Pᵀ`.
* `LGT.SU3Vertex.Excess.first_pos` — the entries of `P(t)` are positive for `t ≥ 0`.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

/-- The coefficient `c_{ij}(z)` in the rescaled quadratic equation for the entries of `Pᵀ`. -/
def firstCoefficient (i j : Fin (n + 1)) : ℝ :=
  let u := s.movingRatio n z
  let m := s.movingValue n 1 z j
  modeCoefficient z (s.potential n 0 z) (u + z) (s.movingValue n 0 z i)
    (2 * (z : ℝ) ^ 3 * s.bias n - 2 * u * m)
    ((u - z) * m ^ 2 - 2 * (z : ℝ) ^ 3 * s.bias n * m)

theorem continuous_firstCoefficient (i j : Fin (n + 1)) :
    Continuous (fun z ↦ s.firstCoefficient n z i j) := by
  have hi := s.continuous_movingValue n 0 i
  have hj := s.continuous_movingValue n 1 j
  have hp := s.continuous_potential n 0
  simp only [firstCoefficient, movingRatio, modeCoefficient]
  fun_prop

/-- At `z = 0` the coefficient is `c_{ij}(0) = 2 (i - j)²`. -/
theorem firstCoefficient_zero (i j : Fin (n + 1)) :
    s.firstCoefficient n 0 i j = 2 * ((i.val : ℝ) - j.val) ^ 2 := by
  simp [firstCoefficient, movingRatio, modeCoefficient, movingValue_zero, potential_zero, grid]
  ring

/-- For `z ≠ 0`, `c_{ij}(z) (Pᵀ)_{ij} = 2 (z u + z) z³ (Mᵀ Pᵀ)_{ij}`, where
`Pᵀ = s.movingFirst n z`, `M = s.movingPartner n z`, and `z u = s.movingRatio n z`. -/
theorem first_equation (hz : z ≠ 0) (i j : Fin (n + 1)) :
    s.firstCoefficient n z i j * s.movingFirst n z i j =
      2 * (s.movingRatio n z + z) * (z : ℝ) ^ 3 *
        ((s.movingPartner n z)ᵀ * s.movingFirst n z) i j := by
  have he := (s.first_modes n (magnitude_nonneg hz)).rescale z (s.rho n (magnitude z)) i j
  rw [s.movingFirst_eq n z hz, s.movingPartner_eq n z hz, transpose_smul, transpose_sub,
    transpose_smul, diagonal_transpose]
  simp only [firstCoefficient, s.movingRatio_eq n z hz, s.potential_base n z hz,
    s.movingValue_eq n 1 z zero_le_one hz, s.movingValue_eq n 0 z le_rfl hz, add_zero]
  unfold modeCoefficient firstSlope firstConstant at he
  unfold modeCoefficient
  linear_combination he

/-- For `z ≠ 0` all entries of `Pᵀ = s.movingFirst n z` are positive. -/
theorem movingFirst_pos (hz : z ≠ 0) : ∀ i j, 0 < s.movingFirst n z i j := by
  refine continue_columns 0 (fun u ↦ (s.movingPartner n u)ᵀ) (s.movingFirst n)
    (fun u ↦ 2 * (s.movingRatio n u + u) * (u : ℝ) ^ 3) (s.firstCoefficient n)
    (s.continuous_movingPartner n).matrix_transpose (s.continuous_movingFirst n)
    (by unfold movingRatio; fun_prop) (s.continuous_firstCoefficient n) (by simp) ?_
    (fun u hu i j hij ↦ s.movingPartner_pos n u hu j i (Ne.symm hij))
    (s.movingFirst_nonzero n) ?_ (s.first_equation n) z hz
  · intro i j
    rw [s.movingFirst_zero, s.firstCoefficient_zero]
    by_cases h : i = j
    · subst j
      simp
    have hn : (i.val : ℝ) ≠ j.val := by exact_mod_cast (show i.val ≠ j.val from mt Fin.ext h)
    rw [Matrix.one_apply_ne h]
    exact ⟨le_rfl, fun _ ↦ mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))⟩
  · intro u hu
    have hu' := parameter_pos hu
    rw [s.movingRatio_eq n u hu]
    have hp := s.ratioGap_pos n (magnitude_nonneg hu)
    positivity

/-- For every real `t ≥ 0` all entries of `P = V_n(t + 1)⁻¹ V_n(t)`, the transition matrix between
the ordered eigenbases of the cubic matrix for `t` and `t + 1`, are positive. -/
theorem first_pos {t : ℝ} (ht : 0 ≤ t) (i j : Fin (n + 1)) : 0 < s.first n t i j := by
  obtain ⟨u, hu, rfl⟩ := exists_parameter ht
  have he := s.movingFirst_pos n u hu j i
  rwa [s.movingFirst_eq n u hu, transpose_apply] at he

end LGT.SU3Vertex.Excess
