/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicFactorLimit

/-!
# The transition matrix between eigenbases of adjacent chains has positive entries

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of order
`n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`. For `ζ = 1` and `ρ = s.rho n t = (t + 1) (w + t + 2)`,
`w = 3 n + a + b + c + d`, the matrix `4 C` plus a constant is that of the cubic operator
(`cubicOperator`) in the `n + 1` naive kets of a sector of a trivalent `SU(3)` vertex with `t`
unpaired determinants.

The columns of `V_n(t) = s.basis n 1 (s.rho n t)` are the eigenvectors of `C`, ordered by
decreasing eigenvalue and normalised by `∑ i, (-1)^i V_{ij} = (-1)^j`.

Let `E = pairInclusion n` be the `(n + 2) × (n + 1)` matrix with ones at `i = j` and `i = j + 1`.
Main result: for every `t ≥ 0` all entries of `Q(t) = V_{n+1}(t)⁻¹ E V_n(t + 1)` (`s.second n t`)
are positive.

The proof is by continuity in `z = 1/(t + 1) ∈ [0, 1]`. Let `M(z)` be the rescaled matrix of the
companion for the longer chain, whose off-diagonal entries are positive for `z ≠ 0`
(`CubicPartnerSigns.lean`), and `r(z) = (1 + (w' + 1) z)` with `w'` the sum of the powers in the
longer chain. The quadratic equation for the columns of `Q` (`Excess.second_modes`) becomes

  `c_{ij}(z) Q_{ij} = 2 r(z) z³ (M Q)_{ij}`,   `c_{ij}(0) = (i - j) (i - j - 1)`.

At `z = 0` one has `Q = E`, and `c_{ij}(0) > 0` wherever `E_{ij} = 0`. The entries cannot become
negative near `z = 0`. For `z > 0` a zero in a nonnegative column would force the column to
vanish, which is excluded (`ManyBody.CommutingPencil.continue_columns`).

This is the second sign condition in the stronger question of
`docs/conjectures/seventh_casimir.md` (motivation,
arXiv:2407.19181v2, lines 883–885).

## Main definitions

* `LGT.SU3Vertex.Excess.secondCoefficient` — the function `c_{ij}(z)`.

## Main results

* `LGT.SU3Vertex.Excess.second_equation` — the equation for `Q`.
* `LGT.SU3Vertex.Excess.second_pos` — the entries of `Q(t)` are positive for `t ≥ 0`.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

/-- The constant `c₃ = s.mixedConst n t` of the identity for adjacent lengths, multiplied by `z⁵`,
as a polynomial in `z = 1/(t + 1)`. -/
def movingConstant : ℝ :=
  let r := s.potential n 0 z
  (-(r ^ 3)) * (1 - (z : ℝ) ^ 2) / 4 -
    (z : ℝ) ^ 2 * r ^ 2 * (1 - (z : ℝ)) * (s.linA n - s.linB n) / 2 +
    (z : ℝ) ^ 3 * r * (1 - (z : ℝ)) * (s.constA n + s.constB n) +
    (z : ℝ) ^ 4 * (2 * (z : ℝ) - r) * s.q n ^ 2 / 4 -
    (z : ℝ) ^ 5 * s.q n * (s.constB n - s.constA n)

/-- For `z ≠ 0` and `t = 1/z - 1`, `r_0(z) = z (w + t + 2)`. -/
theorem potential_scale (hz : z ≠ 0) :
    s.potential n 0 z = (z : ℝ) * s.scale n (magnitude z) := by
  have hn := unitInterval.coe_ne_zero.mpr hz
  unfold potential scale magnitude
  field_simp
  ring

/-- For `z ≠ 0` and `t = 1/z - 1` the function is `z⁵ c₃`, with `c₃ = s.mixedConst n t`. -/
theorem movingConstant_eq (hz : z ≠ 0) :
    s.movingConstant n z = (z : ℝ) ^ 5 * s.mixedConst n (magnitude z) := by
  have hn := unitInterval.coe_ne_zero.mpr hz
  have he : (z : ℝ) * (magnitude z + 1) = 1 := by simp [magnitude, hn]
  have ht : 1 - (z : ℝ) = (z : ℝ) * magnitude z := by linarith
  have h₂ : 1 - (z : ℝ) ^ 2 = (z : ℝ) ^ 2 * ((magnitude z + 1) ^ 2 - 1) := by
    rw [mul_sub, ← mul_pow, he]
    ring
  simp only [movingConstant, s.potential_scale n z hz, h₂, ht, mixedConst]
  ring

/-- The coefficient `c_{ij}(z)` in the rescaled quadratic equation for the entries of `Q`. -/
def secondCoefficient (i : Fin (n + 2)) (j : Fin (n + 1)) : ℝ :=
  let r := s.potential (n + 1) 0 z
  let m := s.movingValue n 1 z j
  modeCoefficient z r r (s.movingValue (n + 1) 0 z i)
    ((z : ℝ) ^ 3 * s.mixedLeft (n + 1) - 2 * (r + z) * m)
    ((r + 2 * (z : ℝ)) * m ^ 2 + (z : ℝ) ^ 3 * s.mixedRight (n + 1) * m +
      s.movingConstant (n + 1) z)

theorem continuous_secondCoefficient (i : Fin (n + 2)) (j : Fin (n + 1)) :
    Continuous (fun z ↦ s.secondCoefficient n z i j) := by
  have hi := s.continuous_movingValue (n + 1) 0 i
  have hj := s.continuous_movingValue n 1 j
  have hp := s.continuous_potential (n + 1) 0
  have hc : Continuous (s.movingConstant (n + 1)) := by
    unfold movingConstant
    fun_prop
  simp only [secondCoefficient, modeCoefficient]
  fun_prop

/-- At `z = 0` the coefficient is `c_{ij}(0) = (i - j) (i - j - 1)`. -/
theorem secondCoefficient_zero (i : Fin (n + 2)) (j : Fin (n + 1)) :
    s.secondCoefficient n 0 i j = ((i.val : ℝ) - j.val) * ((i.val : ℝ) - j.val - 1) := by
  simp [secondCoefficient, movingConstant, modeCoefficient, movingValue_zero, potential_zero,
    grid, s.origin_succ]
  ring

/-- For `z ≠ 0`, `c_{ij}(z) Q_{ij} = 2 r(z) z³ (M Q)_{ij}`, where `Q = s.movingSecond n z`,
`M = s.movingPartner (n + 1) z` and `r(z) = s.potential (n + 1) 0 z`. -/
theorem second_equation (hz : z ≠ 0) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    s.secondCoefficient n z i j * s.movingSecond n z i j =
      2 * s.potential (n + 1) 0 z * (z : ℝ) ^ 3 *
        (s.movingPartner (n + 1) z * s.movingSecond n z) i j := by
  have he := (s.second_modes n (magnitude_nonneg hz)).rescale z
    (s.rho (n + 1) (magnitude z)) i j
  rw [← s.potential_base (n + 1) z hz, ← s.potential_scale (n + 1) z hz] at he
  rw [s.movingSecond_eq n z hz, s.movingPartner_eq (n + 1) z hz]
  simp only [secondCoefficient, s.movingConstant_eq (n + 1) z hz,
    s.movingValue_eq n 1 z zero_le_one hz, s.movingValue_eq (n + 1) 0 z le_rfl hz, add_zero]
  unfold modeCoefficient secondSlope secondConstant at he
  unfold modeCoefficient
  rw [s.potential_scale (n + 1) z hz] at he ⊢
  linear_combination he

/-- For `z ≠ 0` all entries of `Q = s.movingSecond n z` are positive. -/
theorem movingSecond_pos (hz : z ≠ 0) : ∀ i j, 0 < s.movingSecond n z i j := by
  refine continue_columns 0 (s.movingPartner (n + 1)) (s.movingSecond n)
    (fun u ↦ 2 * s.potential (n + 1) 0 u * (u : ℝ) ^ 3) (s.secondCoefficient n)
    (s.continuous_movingPartner (n + 1)) (s.continuous_movingSecond n)
    (by unfold potential; fun_prop) (s.continuous_secondCoefficient n) (by simp) ?_
    (s.movingPartner_pos (n + 1)) (s.movingSecond_nonzero n) ?_ (s.second_equation n) z hz
  · intro i j
    rw [s.movingSecond_zero, s.secondCoefficient_zero]
    exact inclusion_initial n i j
  · intro u hu
    exact mul_pos (mul_pos (by norm_num) (s.potential_pos _ _ _ le_rfl))
      (pow_pos (parameter_pos hu) 3)

/-- For every real `t ≥ 0` all entries of `Q = V_{n+1}(t)⁻¹ E V_n(t + 1)`, the matrix between the
ordered eigenbases of the cubic matrices of adjacent chains, are positive. -/
theorem second_pos {t : ℝ} (ht : 0 ≤ t) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    0 < s.second n t i j := by
  obtain ⟨u, hu, rfl⟩ := exists_parameter ht
  have he := s.movingSecond_pos n u hu i j
  rwa [s.movingSecond_eq n u hu] at he

end LGT.SU3Vertex.Excess
