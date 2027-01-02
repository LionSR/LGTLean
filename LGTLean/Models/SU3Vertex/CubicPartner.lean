/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicCentre
import LGTLean.Net.CommutingPencil.CubicPair

/-!
# A double commutator identity for the cubic matrix of an `SU(3)` vertex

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

The main result is the identity

  `[H, [H, J]] = 6 J² + p₂ H² + a₂ J + v H + f`

with scalars `p₂, a₂, v, f` (`ManyBody.CommutingPencil.IsCubicPair`). It has the form of
arXiv:2110.03521v1, equation (51b). In a basis of eigenvectors of `H`, with `X` the diagonal
matrix of its eigenvalues and `Y` the matrix of `J`, the matrix `T = 6 Y + a₂ / 2 - 3 X²`
satisfies `[X, T²] = [F, T]` with `F = -2 X³`. This is the hypothesis of the criterion for total
positivity in `Net/CommutingPencil/Order.lean`.

The identity for `J` is checked on functions of a real variable: a matrix acts on the restriction
of a function to the sites (`ManyBody.ThreeTerm.Acts`), and both sides become difference operators
with polynomial coefficients. No identification of `J` with an element of the enveloping algebra
is made.

## Main definitions

* `LGT.SU3Vertex.Excess.K`, `LGT.SU3Vertex.Excess.H`, `LGT.SU3Vertex.Excess.J` — position, centred
  cubic matrix, companion.
* `LGT.SU3Vertex.Excess.spectrum` — the eigenvalues of `H` in decreasing order.
* `LGT.SU3Vertex.Excess.partner` — the matrix `Y` of `J` in the ordered eigenbasis of `H`.

## Main results

* `LGT.SU3Vertex.Excess.cubicPair` — the double commutator identity, for all real `t`.
* `LGT.SU3Vertex.Excess.diagonal_pair`, `LGT.SU3Vertex.Excess.quadratic` — its two forms in the
  eigenbasis, for `t ≥ 0`.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ)

/-- The diagonal matrix `K` of the centred coordinates `p + j` of the sites `j = 0, …, n`. -/
def K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := diagonal (grid n (s.origin n))

/-- The cubic matrix minus the constant term of its diagonal in the centred coordinate. -/
def H (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  s.cubic n 1 (s.rho n t) - s.scalar n t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

/-- The companion `J = (1 + u)/2 • K H + (1 - u)/2 • H K + (u² - 1)/2 • K² + β • K` of the centred
cubic matrix `H`, with `u = s.ratioGap n t` and `β = s.bias n`. On every edge the ratios of its
entries to those of `H` are affine functions of the position with the same slope. -/
def J (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  ((1 + s.ratioGap n t) / 2) • (s.K n * s.H n t) +
    ((1 - s.ratioGap n t) / 2) • (s.H n t * s.K n) +
    ((s.ratioGap n t ^ 2 - 1) / 2) • (s.K n * s.K n) + s.bias n • s.K n

/-- The entry `-A(x - p)` of the cubic matrix in the column at the centred coordinate `x`, one row
above the diagonal. -/
def left (x : ℝ) : ℝ := -s.A (x - s.origin n)

/-- The entry `B(x - p)` of the cubic matrix in the column at the centred coordinate `x`, one row
below the diagonal. -/
def right (x : ℝ) : ℝ := s.B n (x - s.origin n)

/-- The matrix `K` acts on functions of the centred coordinate by multiplication with `x`. -/
theorem K_acts : Acts (grid n (s.origin n)) (grid n (s.origin n)) (s.K n)
    (fun z x ↦ x * z x) :=
  acts_diagonal _ id

/-- The transpose of `H` acts on functions of the centred coordinate `x` as a three-term
difference operator. -/
theorem H_acts (t : ℝ) : Acts (grid n (s.origin n)) (grid n (s.origin n)) (s.H n t)
    ((s.edge n t).act (s.left n) (s.right n)) := by
  let d := fun x ↦ s.diagonalAt n 1 (s.rho n t) (x - s.origin n)
  have he : Acts (grid n (s.origin n)) (grid n (s.origin n)) (s.cubic n 1 (s.rho n t))
      (fun z x ↦ s.left n x * z (x - 1) + d x * z x + s.right n x * z (x + 1)) := by
    have hh := acts_tri n (s.origin n) (s.right n) d (s.left n)
      (by simp [right, B_last]) (by simp [left, A_zero])
    simpa [left, right, d, cubic, add_assoc] using hh
  refine (he.sub ((acts_one _).smul (s.scalar n t))).congr ?_
  intro z x
  simp only [d, Sextic.act, ← s.edge_diagonal]
  ring

/-- The transpose of the companion acts on functions of the centred coordinate as a three-term
difference operator. -/
theorem J_acts (t : ℝ) : Acts (grid n (s.origin n)) (grid n (s.origin n)) (s.J n t)
    ((s.edge n t).companion (s.left n) (s.right n)) := by
  have hk := s.K_acts n
  have hh := s.H_acts n t
  refine (((((hk.mul hh).smul ((1 + s.ratioGap n t) / 2)).add
    ((hh.mul hk).smul ((1 - s.ratioGap n t) / 2))).add
    ((hk.mul hk).smul ((s.ratioGap n t ^ 2 - 1) / 2))).add (hk.smul (s.bias n))).congr ?_
  intro z x
  simp only [Sextic.act, Sextic.companion, Sextic.g, Sextic.up, Sextic.down,
    show (s.edge n t).u = s.ratioGap n t from rfl, show (s.edge n t).b = s.bias n from rfl]
  ring

/-- **The double commutator.** `[H, [H, J]] = 6 J² + p₂ H² + a₂ J + v H + f` for scalars
`p₂, v, f` and `a₂ = (s.edge n t).a`, for every real `t`. -/
theorem cubicPair (t : ℝ) : IsCubicPair (s.H n t) (s.J n t) (s.edge n t).a :=
  Sextic.isCubicPair (s.edge_product n t) (s.H_acts n t) (s.J_acts n t)

/-- The eigenvalues of the centred cubic matrix `H` in decreasing order. -/
def spectrum (t : ℝ) (i : Fin (n + 1)) : ℝ :=
  s.values n 1 (s.rho n t) i - s.scalar n t

/-- For `t ≥ 0` the eigenvalues of `H` are strictly decreasing in their index. -/
theorem spectrum_strictAnti {t : ℝ} (ht : 0 ≤ t) : StrictAnti (s.spectrum n t) :=
  fun _ _ h ↦ sub_lt_sub_right (s.values_strictAnti n zero_le_one (s.rho_pos n ht) h) _

/-- The eigenvalue equation `H V = V diag(spectrum)` for `V = V_n(t)`, `t ≥ 0`. -/
theorem H_basis {t : ℝ} (ht : 0 ≤ t) :
    s.H n t * s.basis n 1 (s.rho n t) =
      s.basis n 1 (s.rho n t) * diagonal (s.spectrum n t) := by
  rw [H, Matrix.sub_mul, s.cubic_basis n zero_le_one (s.rho_pos n ht), Matrix.smul_mul, one_mul]
  ext i j
  rw [Matrix.sub_apply, mul_diagonal, mul_diagonal, Matrix.smul_apply, smul_eq_mul, spectrum]
  ring

/-- The matrix `Y = V⁻¹ J V` of the companion in the ordered eigenbasis `V` of the cubic matrix. -/
def partner (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  coordinates (s.basis n 1 (s.rho n t)) (s.basis n 1 (s.rho n t)) (s.J n t)

/-- The double commutator identity for the diagonal matrix `X` of eigenvalues and
`Y = s.partner n t`, `t ≥ 0`. -/
theorem diagonal_pair {t : ℝ} (ht : 0 ≤ t) :
    IsCubicPair (diagonal (s.spectrum n t)) (s.partner n t) (s.edge n t).a :=
  (s.cubicPair n t).change (s.basis_isUnit n zero_le_one (s.rho_pos n ht)) (s.H_basis n ht)

/-- For `t ≥ 0` the matrix `T = 6 Y + a₂ / 2 - 3 X²` satisfies `[X, T²] = [F, T]` with
`F = -2 X³`, where `X` is the diagonal matrix of the eigenvalues of `H` and `Y = s.partner n t`. -/
theorem quadratic {t : ℝ} (ht : 0 ≤ t) :
    IsQuadratic (pencil (s.spectrum n t) (s.partner n t) (s.edge n t).a)
      (s.spectrum n t) (fun i ↦ -2 * s.spectrum n t i ^ 3) :=
  (s.diagonal_pair n ht).isQuadratic

end LGT.SU3Vertex.Excess
