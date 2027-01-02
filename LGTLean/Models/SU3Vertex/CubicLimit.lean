/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicStep
import LGTLean.Net.Krylov.OrderedBasis
import Mathlib.Topology.UnitInterval

/-!
# The eigenbasis of the cubic matrix for a large number of determinants

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of order
`n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`. For `ζ = 1` and `ρ = s.rho n t = (t + 1) (w + t + 2)`,
`w = 3 n + a + b + c + d`, the matrix `4 C` plus a constant is that of the cubic operator
(`cubicOperator`) in the `n + 1` naive kets of a sector of a trivalent `SU(3)` vertex with `t`
unpaired determinants.

The columns of `V_n(t) = s.basis n 1 (s.rho n t)` are the eigenvectors of `C`, ordered by
decreasing eigenvalue and normalised by `∑ i, (-1)^i V_{ij} = (-1)^j`.

Put `z = 1 / (t + 1)`, so that `z` runs over `(0, 1]` for `t ≥ 0`, and `t = ∞` corresponds to
`z = 0`.

Multiplying `C` by `z²` changes neither the eigenvectors nor their order. For a fixed increment
`h ≥ 0`,

  `z² C(1, ρ(t + h)) = C(z², r_h(z))`,   `r_h(z) = (1 + h z) (1 + (w + 1 + h) z)`,

and the right-hand side is defined for all `z ∈ [0, 1]`. So the eigenbasis `V_n(t + h)` and the
rescaled centred eigenvalues `z² (values - scalar)` extend continuously to `z = 0`. The limits do
not depend on `h`: the eigenbasis tends to the identity, and the `i`-th eigenvalue tends to
`-(p + i)`, minus the centred coordinate of site `i`, with `p = (a + b - 3 n - c - d) / 6`. This
is the starting point of the continuity arguments in `CubicPartnerSigns.lean`, `CubicFirst.lean`
and `CubicSecond.lean`.

Motivation: the stronger question in `docs/conjectures/seventh_casimir.md`, arXiv:2407.19181v2,
lines 883–885.

## Main definitions

* `LGT.SU3Vertex.Excess.magnitude` — `t = 1/z - 1` as a function of `z`.
* `LGT.SU3Vertex.Excess.potential` — the function `r_h`.
* `LGT.SU3Vertex.Excess.movingBasis`, `LGT.SU3Vertex.Excess.movingValue` — the eigenbasis and the
  rescaled eigenvalues as functions of `z ∈ [0, 1]`.

## Main results

* `LGT.SU3Vertex.Excess.movingBasis_eq`, `LGT.SU3Vertex.Excess.movingValue_eq` — their values for
  `z ≠ 0`.
* `LGT.SU3Vertex.Excess.movingBasis_zero`, `LGT.SU3Vertex.Excess.movingValue_zero` — their values
  at `z = 0`.
* `LGT.SU3Vertex.Excess.continuous_movingBasis`, `LGT.SU3Vertex.Excess.continuous_movingValue`.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ)

/-- Multiplying both parameters `ζ ≥ 0`, `ρ > 0` by `c > 0` multiplies the eigenvalues by `c` and
does not change the normalised eigenbasis. -/
theorem rescale {ζ ρ c : ℝ} (hζ : 0 ≤ ζ) (hρ : 0 < ρ) (hc : 0 < c) :
    s.values n (c * ζ) (c * ρ) = c • s.values n ζ ρ ∧
    s.basis n (c * ζ) (c * ρ) = s.basis n ζ ρ := by
  have he : s.cubic n (c * ζ) (c * ρ) = c • s.cubic n ζ ρ := by
    ext i j
    simp only [cubic, tri, diagonalAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have ha := mul_nonneg hc.le hζ
  have hb := mul_pos hc hρ
  apply ManyBody.ordered_basis_unique (s.basis_isUnit n ha hb)
    (w := fun i : Fin (n + 1) ↦ (-1 : ℝ) ^ i.val) (fun _ ↦ pow_ne_zero _ (by simp))
    (funext (s.alternating_sum n (c * ζ) (c * ρ))) (funext (s.alternating_sum n ζ ρ))
    (s.values_strictAnti n ha hb) _ (s.cubic_basis n ha hb)
  · rw [he, Matrix.smul_mul, s.cubic_basis n hζ hρ, diagonal_smul, Matrix.mul_smul]
  · exact fun _ _ h ↦ mul_lt_mul_of_pos_left (s.values_strictAnti n hζ hρ h) hc

/-- The number `t = 1/z - 1` that corresponds to `z ∈ (0, 1]`. -/
def magnitude (z : unitInterval) : ℝ := (z : ℝ)⁻¹ - 1

theorem parameter_pos {z : unitInterval} (hz : z ≠ 0) : 0 < (z : ℝ) :=
  unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hz)

theorem magnitude_nonneg {z : unitInterval} (hz : z ≠ 0) : 0 ≤ magnitude z :=
  sub_nonneg.mpr ((one_le_inv₀ (parameter_pos hz)).mpr z.property.2)

/-- Every `t ≥ 0` is `1/z - 1` for some nonzero `z` in the unit interval. -/
theorem exists_parameter {t : ℝ} (ht : 0 ≤ t) :
    ∃ z : unitInterval, z ≠ 0 ∧ magnitude z = t := by
  have h : 0 < t + 1 := by linarith
  let z : unitInterval := ⟨(t + 1)⁻¹, (inv_pos.mpr h).le, inv_le_one_of_one_le₀ (by linarith)⟩
  exact ⟨z, unitInterval.coe_ne_zero.mp (ne_of_gt (inv_pos.mpr h)), by simp [z, magnitude]⟩

variable (h : ℝ) (z : unitInterval)

/-- The function `r_h(z) = (1 + h z) (1 + (w + 1 + h) z)`. For `z ≠ 0` it is `z² ρ(t + h)`, with
`t = 1/z - 1`. -/
def potential : ℝ := (1 + h * z) * (1 + (s.w n + 1 + h) * z)

theorem potential_pos (hh : 0 ≤ h) : 0 < s.potential n h z := by
  have hw : 0 ≤ s.w n := le_trans (by positivity) (s.w_bound n)
  have hz := z.property.1
  unfold potential
  positivity

theorem continuous_potential : Continuous (s.potential n h) := by
  unfold potential
  fun_prop

theorem potential_zero : s.potential n h 0 = 1 := by simp [potential]

/-- For `z ≠ 0` and `t = 1/z - 1`, `r_h(z) = z² ρ(t + h)`. -/
theorem potential_eq (hz : z ≠ 0) :
    s.potential n h z = (z : ℝ) ^ 2 * s.rho n (magnitude z + h) := by
  have hn := unitInterval.coe_ne_zero.mpr hz
  unfold potential rho magnitude
  field_simp
  ring

/-- The normalised eigenbasis of `C(z², r_h(z))`. For `z ≠ 0` and `h ≥ 0` it is the eigenbasis
`V_n(t + h)`, `t = 1/z - 1`. -/
def movingBasis : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  s.basis n ((z : ℝ) ^ 2) (s.potential n h z)

/-- The `i`-th eigenvalue of `C(z², r_h(z))` minus the constant term of the diagonal. For `z ≠ 0`
and `h ≥ 0` it is `z²` times the centred eigenvalue for `t + h`, `t = 1/z - 1`. -/
def movingValue (i : Fin (n + 1)) : ℝ :=
  s.values n ((z : ℝ) ^ 2) (s.potential n h z) i -
    ((z : ℝ) ^ 2 * (s.constB n - s.constA n) + s.potential n h z * s.origin n)

/-- At `z = 0` the eigenbasis is the identity. -/
theorem movingBasis_zero : s.movingBasis n h 0 = 1 := by
  simp [movingBasis, potential_zero, s.basis_zero n one_pos]

/-- At `z = 0` the `i`-th rescaled eigenvalue is `-(p + i)`, minus the centred coordinate of site
`i`. -/
theorem movingValue_zero (i : Fin (n + 1)) :
    s.movingValue n h 0 i = -grid n (s.origin n) i := by
  simp [movingValue, potential_zero, s.values_zero n one_pos, grid]
  ring

/-- For `h ≥ 0` the eigenbasis is continuous in `z ∈ [0, 1]`. -/
theorem continuous_movingBasis (hh : 0 ≤ h) : Continuous (s.movingBasis n h) :=
  s.continuous_basis n (continuous_subtypeVal.pow 2) (s.continuous_potential n h)
    (fun _ ↦ sq_nonneg _) (fun z ↦ s.potential_pos n h z hh)

/-- For `h ≥ 0` the inverse of the eigenbasis is continuous in `z ∈ [0, 1]`. -/
theorem continuous_movingBasis_inv (hh : 0 ≤ h) :
    Continuous (fun z ↦ (s.movingBasis n h z)⁻¹) :=
  s.continuous_basis_inv n (continuous_subtypeVal.pow 2) (s.continuous_potential n h)
    (fun _ ↦ sq_nonneg _) (fun z ↦ s.potential_pos n h z hh)

/-- The rescaled eigenvalues are continuous in `z ∈ [0, 1]`. -/
theorem continuous_movingValue (i : Fin (n + 1)) :
    Continuous (fun z ↦ s.movingValue n h z i) :=
  (s.continuous_values n (continuous_subtypeVal.pow 2) (s.continuous_potential n h) i).sub
    (((continuous_subtypeVal.pow 2).mul continuous_const).add
      ((s.continuous_potential n h).mul continuous_const))

/-- For `z ≠ 0`, `h ≥ 0` and `t = 1/z - 1` the matrix `s.movingBasis n h z` is the eigenbasis
`V_n(t + h)`. -/
theorem movingBasis_eq (hh : 0 ≤ h) (hz : z ≠ 0) :
    s.movingBasis n h z = s.basis n 1 (s.rho n (magnitude z + h)) := by
  have hr := s.rho_pos n (add_nonneg (magnitude_nonneg hz) hh)
  have he := (s.rescale n zero_le_one hr (pow_pos (parameter_pos hz) 2)).2
  rwa [mul_one, ← s.potential_eq n h z hz] at he

/-- For `z ≠ 0`, `h ≥ 0` and `t = 1/z - 1` the rescaled eigenvalue is `z²` times the centred
eigenvalue for `t + h`. -/
theorem movingValue_eq (hh : 0 ≤ h) (hz : z ≠ 0) (i : Fin (n + 1)) :
    s.movingValue n h z i = (z : ℝ) ^ 2 * s.spectrum n (magnitude z + h) i := by
  have hr := s.rho_pos n (add_nonneg (magnitude_nonneg hz) hh)
  have he := (s.rescale n zero_le_one hr (pow_pos (parameter_pos hz) 2)).1
  rw [mul_one] at he
  rw [movingValue, s.potential_eq n h z hz, he, Pi.smul_apply, smul_eq_mul, spectrum, scalar]
  ring

end LGT.SU3Vertex.Excess
