/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicMixed
import LGTLean.Net.CommutingPencil.QuadraticModes
import LGTLean.Net.CommutingPencil.CauchyBinet

/-!
# Factorisation of determinant creation in the eigenbases of the cubic operator

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of
order `n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`.

Let `V_n(t) = s.basis n 1 (s.rho n t)` be the matrix of the eigenvectors of `C` for `ζ = 1` and
`ρ = s.rho n t = (t + 1) (w + t + 2)`, `w = 3 n + a + b + c + d`, in decreasing order of the
eigenvalue and normalised by `∑ i, (-1)^i V_{ij} = (-1)^j`. Its columns are ordered eigenvectors of
the cubic operator `X` of a trivalent `SU(3)` vertex (`cubicOperator`) in the `n + 1` naive kets of
a sector with `t` unpaired determinants. Let `E = pairInclusion n` be the `(n + 2) × (n + 1)` matrix
with ones at `i = j` and `i = j + 1`. It is the matrix of the product `T_B† T_A†` of the two
determinant creators in the naive kets. Put

  `P(t) = V_n(t + 1)⁻¹ V_n(t)`   (`s.first n t`),
  `Q(t) = V_{n+1}(t)⁻¹ E V_n(t + 1)`   (`s.second n t`),

so that `Q P = V_{n+1}(t)⁻¹ E V_n(t)` (`s.creation n t`) is the matrix of `T_B† T_A†` in the
ordered eigenbases of `X`.

The file reduces the positivity of all minors of `Q P` to the positivity of single entries. Let
`H(t)` (`s.H n t`) be `C` minus the constant term of its diagonal in the centred coordinate, `J(t)`
its companion (`CubicPartner.lean`) and `Y(t)` the matrix of `J(t)` in the eigenbasis
(`s.partner n t`). The rows of `P` and the columns of `Q` satisfy equations

  `2 d (Y Z)_{ij} = (d x_i² + u_j x_i + v_j) Z_{ij}`   (`ManyBody.CommutingPencil.QuadraticModes`),

where the `x_i` are the eigenvalues of `H`, `d > 0`, and the slopes `u_j` increase strictly with
`j`. Here `Z = Pᵀ`, with `Yᵀ` in place of `Y`, or `Z = Q` with `Y` at length `n + 1`. They come
from the quadratic identities `Excess.same_interval` and `Excess.next_interval`. If the
off-diagonal entries of `Y` and all entries of `Z` are positive, a criterion of
`Net/CommutingPencil` gives positivity of all minors of `Z`. By the Cauchy–Binet formula the
product `Q P` inherits it. The positivity of the entries is proved in `CubicPartnerSigns.lean`,
`CubicFirst.lean` and `CubicSecond.lean`.

Motivation: the strict total positivity problem in `docs/conjectures/seventh_casimir.md`
(arXiv:2407.19181v2, lines 883–885).

## Main definitions

* `LGT.SU3Vertex.Excess.first`, `LGT.SU3Vertex.Excess.second` — the matrices `P` and `Q`.

## Main results

* `LGT.SU3Vertex.Excess.creation_factor` — the matrix of determinant creation is `Q P`.
* `LGT.SU3Vertex.Excess.first_modes`, `LGT.SU3Vertex.Excess.second_modes` — the quadratic
  equations.
* `LGT.SU3Vertex.Excess.creation_pos_of_entries` — if the entries of `P`, `Q` and the off-diagonal
  entries of `Y` at lengths `n` and `n + 1` are positive, every minor of `Q P` is positive.
-/

open Matrix ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (t : ℝ)

/-- The matrix `P = V_n(t + 1)⁻¹ V_n(t)` between the ordered cubic eigenbases for `t` and `t + 1`
at the same length. -/
def first : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  coordinates (s.basis n 1 (s.rho n (t + 1))) (s.basis n 1 (s.rho n t)) 1

/-- The matrix `Q = V_{n+1}(t)⁻¹ E V_n(t + 1)`, from the eigenbasis of the shorter chain at
`t + 1` to that of the longer chain at `t`. Here `E = pairInclusion n`. -/
def second : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  coordinates (s.basis (n + 1) 1 (s.rho (n + 1) t)) (s.basis n 1 (s.rho n (t + 1)))
    (pairInclusion n)

/-- For `t ≥ 0` the matrix of the two determinant creators in the ordered eigenbases is the
product `Q P`. -/
theorem creation_factor (ht : 0 ≤ t) : s.creation n t = s.second n t * s.first n t := by
  have hw := s.basis_isUnit n zero_le_one (s.rho_pos n (show 0 ≤ t + 1 by linarith))
  rw [first, second, ← coordinates_mul _ hw, Matrix.mul_one]
  rfl

/-- The slope `2 β - 2 u x` in the quadratic equation for `Pᵀ`, at the eigenvalue `x` for `t + 1`.
-/
def firstSlope (x : ℝ) : ℝ := 2 * s.bias n - 2 * s.ratioGap n t * x

/-- The constant term `(u - 1) x² - 2 β x` in the quadratic equation for `Pᵀ`. -/
def firstConstant (x : ℝ) : ℝ := (s.ratioGap n t - 1) * x ^ 2 - 2 * s.bias n * x

/-- The slope `c₁ - 2 (L + 1) x` in the quadratic equation for `Q`, with `L = s.scale n t`. -/
def secondSlope (x : ℝ) : ℝ := s.mixedLeft n - 2 * (s.scale n t + 1) * x

/-- The constant term `(L + 2) x² + c₂ x + c₃` in the quadratic equation for `Q`. -/
def secondConstant (x : ℝ) : ℝ :=
  (s.scale n t + 2) * x ^ 2 + s.mixedRight n * x + s.mixedConst n t

variable {t}

/-- For `t ≥ 0` the rows of `P` satisfy
`2 (u + 1) (Yᵀ Pᵀ)_{ij} = ((u + 1) x_i² + u_j x_i + v_j) (Pᵀ)_{ij}`, where the `x_i` are the
eigenvalues for `t`, `u = s.ratioGap n t`, and the slope `u_j` and constant `v_j` depend on the
`j`-th eigenvalue for `t + 1`. -/
theorem first_modes (ht : 0 ≤ t) :
    QuadraticModes (s.spectrum n t) (s.partner n t)ᵀ (s.first n t)ᵀ (s.ratioGap n t + 1)
      (fun j ↦ s.firstSlope n t (s.spectrum n (t + 1) j))
      (fun j ↦ s.firstConstant n t (s.spectrum n (t + 1) j)) := by
  let V := s.basis n 1 (s.rho n (t + 1))
  let W := s.basis n 1 (s.rho n t)
  have ht' : 0 ≤ t + 1 := by linarith
  have hv : IsUnit V := s.basis_isUnit n zero_le_one (s.rho_pos n ht')
  have hw : IsUnit W := s.basis_isUnit n zero_le_one (s.rho_pos n ht)
  let A := diagonal (s.spectrum n (t + 1))
  let B := diagonal (s.spectrum n t)
  have hl : coordinates V V (s.H n (t + 1)) = A := coordinates_eigen hv (s.H_basis n ht')
  have hr : coordinates W W (s.H n t) = B := coordinates_eigen hw (s.H_basis n ht)
  have hy : coordinates V W (s.J n t) = s.first n t * s.partner n t := by
    change _ = coordinates V W 1 * coordinates W W (s.J n t)
    rw [← coordinates_mul _ hw, one_mul]
  have hx : coordinates V W (s.H n (t + 1)) = A * s.first n t := by
    change _ = A * coordinates V W 1
    rw [← hl, ← coordinates_mul _ hv, mul_one]
  have hz : coordinates V W (s.H n t) = s.first n t * B := by
    change _ = coordinates V W 1 * B
    rw [← hr, ← coordinates_mul _ hw, one_mul]
  have he := congrArg (coordinates V W) (s.same_interval n t)
  rw [map_smul, hy, map_add, map_add, map_sub, map_smul, map_smul, map_smul, map_smul,
    map_sub, coordinates_mul V hv W, coordinates_mul V hv W, coordinates_mul V hw W,
    hl, hr, hx, hz] at he
  intro i j
  have e := Matrix.ext_iff.mpr he j i
  simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    diagonal_mul, mul_diagonal] at e
  simp only [← transpose_mul, transpose_apply, firstSlope, firstConstant]
  linear_combination e

/-- For `t ≥ 0` the columns of `Q` satisfy `2 L (Y Q)_{ij} = (L x_i² + u_j x_i + v_j) Q_{ij}`,
where `x_i` and `Y` belong to the longer chain, `L = s.scale (n + 1) t`, and the slope `u_j` and
constant `v_j` depend on the `j`-th eigenvalue of the shorter chain at `t + 1`. -/
theorem second_modes (ht : 0 ≤ t) :
    QuadraticModes (s.spectrum (n + 1) t) (s.partner (n + 1) t) (s.second n t)
      (s.scale (n + 1) t)
      (fun j ↦ s.secondSlope (n + 1) t (s.spectrum n (t + 1) j))
      (fun j ↦ s.secondConstant (n + 1) t (s.spectrum n (t + 1) j)) := by
  let V := s.basis (n + 1) 1 (s.rho (n + 1) t)
  let W := s.basis n 1 (s.rho n (t + 1))
  have ht' : 0 ≤ t + 1 := by linarith
  have hv : IsUnit V := s.basis_isUnit (n + 1) zero_le_one (s.rho_pos (n + 1) ht)
  have hw : IsUnit W := s.basis_isUnit n zero_le_one (s.rho_pos n ht')
  have hl := coordinates_eigen hv (s.H_basis (n + 1) ht)
  have hr := coordinates_eigen hw (s.H_basis n ht')
  have he := congrArg (coordinates V W) (s.next_interval n t)
  simp only [map_add, map_sub, map_smul] at he
  rw [coordinates_mul V hv W, coordinates_mul V hv W, coordinates_mul V hw W] at he
  simp only [map_sub, coordinates_mul V hv W (s.H (n + 1) t),
    coordinates_mul V hw W (pairInclusion n), hl, hr,
    show coordinates V V (s.J (n + 1) t) = s.partner (n + 1) t from rfl,
    show coordinates V W (pairInclusion n) = s.second n t from rfl] at he
  intro i j
  have e := Matrix.ext_iff.mpr he i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    diagonal_mul, mul_diagonal] at e
  simp only [secondSlope, secondConstant]
  linear_combination e

/-- The number `u = w + 2 t + 3` is positive for `t ≥ 0`. -/
theorem ratioGap_pos (ht : 0 ≤ t) : 0 < s.ratioGap n t := by
  rw [s.gap_eq]
  linarith [s.scale_pos n t ht]

/-- The slopes in the equation for `Pᵀ` are strictly increasing in the column index, for `t ≥ 0`. -/
theorem first_order (ht : 0 ≤ t) :
    StrictMono (fun j ↦ s.firstSlope n t (s.spectrum n (t + 1) j)) := by
  intro i j hij
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (s.spectrum_strictAnti n (show 0 ≤ t + 1 by linarith) hij)
    (mul_pos (by norm_num) (s.ratioGap_pos n ht))) _

/-- The slopes in the equation for `Q` are strictly increasing in the column index, for `t ≥ 0`. -/
theorem second_order (ht : 0 ≤ t) :
    StrictMono (fun j ↦ s.secondSlope (n + 1) t (s.spectrum n (t + 1) j)) := by
  intro i j hij
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (s.spectrum_strictAnti n (show 0 ≤ t + 1 by linarith) hij)
    (mul_pos (by norm_num) (add_pos (s.scale_pos (n + 1) t ht) one_pos))) _

/-- If `t ≥ 0`, the off-diagonal entries of `Y` and all entries of `P` are positive, then every
minor of `P` is positive. -/
theorem first_pos_of_entries (ht : 0 ≤ t)
    (hY : ∀ i j, i ≠ j → 0 < s.partner n t i j)
    (hP : ∀ i j, 0 < s.first n t i j) : (s.first n t).IsStrictlyTotallyPos := by
  have hp := (s.first_modes n ht).strictlyTotallyPos (s.diagonal_pair n ht).transpose
    (s.spectrum_strictAnti n ht) (fun i j h ↦ hY j i (Ne.symm h)) (fun i j ↦ hP j i)
    (add_pos (s.ratioGap_pos n ht) one_pos) (s.first_order n ht)
  simpa only [transpose_transpose] using hp.transpose

/-- If `t ≥ 0`, the off-diagonal entries of `Y` for the longer chain and all entries of `Q` are
positive, then every minor of `Q` is positive. -/
theorem second_pos_of_entries (ht : 0 ≤ t)
    (hY' : ∀ i j, i ≠ j → 0 < s.partner (n + 1) t i j)
    (hQ : ∀ i j, 0 < s.second n t i j) : (s.second n t).IsStrictlyTotallyPos :=
  (s.second_modes n ht).strictlyTotallyPos (s.diagonal_pair (n + 1) ht)
    (s.spectrum_strictAnti (n + 1) ht) hY' hQ (s.scale_pos (n + 1) t ht) (s.second_order n ht)

/-- If `t ≥ 0`, the off-diagonal entries of `Y` at both lengths and all entries of `P` and `Q` are
positive, then every minor of the matrix `Q P` of the two determinant creators is positive. -/
theorem creation_pos_of_entries (ht : 0 ≤ t)
    (hY : ∀ i j, i ≠ j → 0 < s.partner n t i j)
    (hY' : ∀ i j, i ≠ j → 0 < s.partner (n + 1) t i j)
    (hP : ∀ i j, 0 < s.first n t i j) (hQ : ∀ i j, 0 < s.second n t i j) :
    (s.creation n t).IsStrictlyTotallyPos := by
  rw [s.creation_factor n t ht]
  exact (s.second_pos_of_entries n ht hY' hQ).mul (s.first_pos_of_entries n ht hY hP) (by omega)

end LGT.SU3Vertex.Excess
