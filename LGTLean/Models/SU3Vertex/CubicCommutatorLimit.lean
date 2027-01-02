/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicLimit

/-!
# The companion of the cubic matrix for a large number of determinants

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of order
`n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`. For `ζ = 1` and `ρ = s.rho n t = (t + 1) (w + t + 2)`,
`w = 3 n + a + b + c + d`, the matrix `4 C` plus a constant is that of the cubic operator
(`cubicOperator`) in the `n + 1` naive kets of a sector of a trivalent `SU(3)` vertex with `t`
unpaired determinants.

Let `y_j = p + j`, `p = (a + b - 3 n - c - d) / 6`, be the centred coordinates of the sites,
`K = s.K n` the diagonal matrix of the `y_j`, and `H(t) = s.H n t` the matrix `C` for these `ζ, ρ`
minus the constant term `s.scalar n t` of its diagonal as a polynomial in `y_j`. With
`u = w + 2 t + 3` (`s.ratioGap n t`) and `β = s.bias n` let
`J(t) = (1 + u)/2 • K H + (1 - u)/2 • H K + (u² - 1)/2 • K² + β • K` (`s.J n t`), called the
companion of `H`.

Let `V = V_n(t) = s.basis n 1 (s.rho n t)` be the matrix of the eigenvectors of `C`, in decreasing
order of the eigenvalue and normalised by `∑ i, (-1)^i V_{ij} = (-1)^j`, and let
`Y(t) = V⁻¹ J(t) V` be the matrix of the companion in this basis (`s.partner n t`).

Put `z = 1 / (t + 1)`, so that `z` runs over `(0, 1]` for `t ≥ 0`, and `t = ∞` corresponds to
`z = 0`.

One has `H(t) = H₀ - ρ(t) K` with `H₀ = H(-1)`. The companion `J(t)` grows as `t²`. However, the
matrix

  `z³ (ρ(t) J(t) - H(t)²)`

extends to a polynomial function of `z ∈ [0, 1]` (`s.movingOperator n z`), with the value
`[K, H₀]` at `z = 0`. In the eigenbasis its off-diagonal entries are those of `Y(t)` times the
positive number `z³ ρ(t)`. So the positivity of the off-diagonal entries of `Y(t)` can be studied
for

  `M(z) = V⁻¹ (z³ (ρ J - H²)) V`   (`s.movingPartner n z`),

which is continuous on `[0, 1]`. At `z = 0` the eigenbasis is the identity, and `M(0) = [K, H₀]`
is zero except next to the diagonal, where the entries are positive.

This supplies the starting signs for the continuation in `docs/conjectures/seventh_casimir.md`
(motivation, arXiv:2407.19181v2, lines 883–885).

## Main definitions

* `LGT.SU3Vertex.Excess.movingOperator` — the extension of `z³ (ρ J - H²)` to `z = 0`.
* `LGT.SU3Vertex.Excess.movingPartner` — its matrix `M(z)` in the eigenbasis.

## Main results

* `LGT.SU3Vertex.Excess.movingPartner_offDiag` — the off-diagonal entries for `z ≠ 0`.
* `LGT.SU3Vertex.Excess.movingPartner_initial` — the signs at `z = 0`.
* `LGT.SU3Vertex.Excess.continuous_movingPartner` — continuity on `[0, 1]`.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

/-- The function `2 + (w + 1) z`. For `z ≠ 0` it is `z u(t)` with `u = s.ratioGap n t`,
`t = 1/z - 1`. -/
def movingRatio : ℝ := 2 + (s.w n + 1) * z

/-- For `z ≠ 0` and `t = 1/z - 1` one has `2 + (w + 1) z = z (w + 2 t + 3)`. -/
theorem movingRatio_eq (hz : z ≠ 0) :
    s.movingRatio n z = (z : ℝ) * s.ratioGap n (magnitude z) := by
  have hn := unitInterval.coe_ne_zero.mpr hz
  unfold movingRatio ratioGap magnitude
  field_simp
  ring

theorem potential_base (hz : z ≠ 0) :
    s.potential n 0 z = (z : ℝ) ^ 2 * s.rho n (magnitude z) := by
  simpa only [add_zero] using s.potential_eq n 0 z hz

/-- The centred cubic matrix is `H(t) = H₀ - ρ(t) K`, where `H₀ = H(-1)` does not depend on `t`. -/
theorem remove_potential (t : ℝ) :
    s.H n t = s.H n (-1) - s.rho n t • s.K n := by
  ext i j
  simp only [H, K, cubic, tri, diagonalAt, scalar, rho, Matrix.of_apply, grid,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, diagonal_apply]
  split_ifs <;> ring

/-- A polynomial function of `z ∈ [0, 1]` with matrix values, equal to `z³ (ρ(t) J(t) - H(t)²)`
for `z ≠ 0`, `t = 1/z - 1`. -/
def movingOperator : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  s.potential n 0 z •
    (((3 * (z : ℝ) + s.movingRatio n z) / 2) • (s.K n * s.H n (-1)) +
     ((3 * (z : ℝ) - s.movingRatio n z) / 2) • (s.H n (-1) * s.K n) +
     ((z : ℝ) * s.w n * (s.w n + 2) / 2) • (s.K n * s.K n) +
     ((z : ℝ) * s.bias n) • s.K n) -
  (z : ℝ) ^ 3 • (s.H n (-1) * s.H n (-1))

/-- The matrix `M(z)` of `s.movingOperator n z` in the ordered eigenbasis of the cubic matrix at
the same value of `z`. -/
def movingPartner : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  coordinates (s.movingBasis n 0 z) (s.movingBasis n 0 z) (s.movingOperator n z)

theorem continuous_movingOperator : Continuous (s.movingOperator n) := by
  unfold movingOperator potential movingRatio
  fun_prop

/-- The matrix `M(z)` is continuous in `z ∈ [0, 1]`. -/
theorem continuous_movingPartner : Continuous (s.movingPartner n) :=
  (s.continuous_movingBasis_inv n 0 le_rfl).matrix_mul
    ((s.continuous_movingOperator n).matrix_mul (s.continuous_movingBasis n 0 le_rfl))

/-- For `z ≠ 0` and `t = 1/z - 1`, `s.movingOperator n z = z³ (ρ(t) J(t) - H(t)²)`. -/
theorem movingOperator_eq (hz : z ≠ 0) :
    s.movingOperator n z = (z : ℝ) ^ 3 •
      (s.rho n (magnitude z) • s.J n (magnitude z) -
        s.H n (magnitude z) * s.H n (magnitude z)) := by
  rw [movingOperator, s.potential_base n z hz, s.movingRatio_eq n z hz, J,
    s.remove_potential n (magnitude z)]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, rho, ratioGap]
  module

/-- For `z ≠ 0` and `t = 1/z - 1`, `M(z) = z³ (ρ(t) Y(t) - X(t)²)`, with `X(t)` the diagonal
matrix of eigenvalues. -/
theorem movingPartner_eq (hz : z ≠ 0) :
    s.movingPartner n z = (z : ℝ) ^ 3 •
      (s.rho n (magnitude z) • s.partner n (magnitude z) -
        diagonal (fun i ↦ s.spectrum n (magnitude z) i ^ 2)) := by
  have hv := s.basis_isUnit n zero_le_one (s.rho_pos n (magnitude_nonneg hz))
  rw [movingPartner, s.movingBasis_eq n 0 z le_rfl hz, add_zero, s.movingOperator_eq n z hz,
    map_smul, map_sub, map_smul, coordinates_mul _ hv _,
    coordinates_eigen hv (s.H_basis n (magnitude_nonneg hz)), diagonal_mul_diagonal]
  simp only [partner, sq]

/-- For `z ≠ 0`, `t = 1/z - 1` and `i ≠ j` one has `M(z)_{ij} = z³ ρ(t) Y(t)_{ij}`. -/
theorem movingPartner_offDiag (hz : z ≠ 0) {i j : Fin (n + 1)} (hij : i ≠ j) :
    s.movingPartner n z i j =
      ((z : ℝ) ^ 3 * s.rho n (magnitude z)) * s.partner n (magnitude z) i j := by
  rw [s.movingPartner_eq n z hz]
  simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_ne _ hij, smul_eq_mul,
    sub_zero, mul_assoc]

/-- At `z = 0` the matrix `M` is the commutator `K H₀ - H₀ K`, with `H₀ = H(-1)`. -/
theorem movingPartner_zero :
    s.movingPartner n 0 = s.K n * s.H n (-1) - s.H n (-1) * s.K n := by
  rw [movingPartner, s.movingBasis_zero, coordinates_apply]
  norm_num [movingOperator, potential_zero, movingRatio, sub_eq_add_neg]

/-- The off-diagonal entries of `M(0)` are nonnegative, and an off-diagonal entry `(i, j)` can
vanish only if `(i - j)² > 1`. -/
theorem movingPartner_initial (i j : Fin (n + 1)) (hij : i ≠ j) :
    0 ≤ s.movingPartner n 0 i j ∧ (s.movingPartner n 0 i j = 0 →
      1 < ((i.val : ℝ) - j.val) ^ 2) := by
  rw [s.movingPartner_zero, K, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
    smul_eq_mul, mul_zero, sub_zero, cubic, tri, Matrix.of_apply, ite_eq_right hij, grid]
  by_cases h : i.val = j.val + 1
  · have h' : j.val ≠ i.val + 1 := by omega
    have hp := s.B_pos n (x := j.val) (by exact_mod_cast (show j.val < n by omega))
    rw [ite_eq_left h, ite_eq_right h', h, Nat.cast_add_one]
    constructor <;> [skip; intro he] <;> nlinarith
  by_cases h' : j.val = i.val + 1
  · have hp := s.A_pos (x := (i.val : ℝ) + 1) (by positivity)
    rw [ite_eq_right h, ite_eq_left h', h', Nat.cast_add_one]
    constructor <;> [skip; intro he] <;> nlinarith
  rw [ite_eq_right h, ite_eq_right h']
  have hi : i.val ≠ j.val := fun e ↦ hij (Fin.ext e)
  constructor
  · simp
  intro _
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hd : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast (show i.val + 2 ≤ j.val by omega)
    nlinarith [sq_nonneg ((i.val : ℝ) - j.val + 2)]
  · have hd : (j.val : ℝ) + 2 ≤ i.val := by exact_mod_cast (show j.val + 2 ≤ i.val by omega)
    nlinarith [sq_nonneg ((j.val : ℝ) - i.val + 2)]

end LGT.SU3Vertex.Excess
