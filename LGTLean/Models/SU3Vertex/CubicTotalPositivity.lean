/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicFirst
import LGTLean.Models.SU3Vertex.CubicSecond

/-!
# Strict total positivity of the product of the two determinant creators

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

Main result: for all nonnegative real `a, b, c, d` and `t`, every minor of `P(t)`, of `Q(t)` and
of `Q(t) P(t)`, with rows and columns in increasing order, is positive
(`Matrix.IsStrictlyTotallyPos` in `Net/CommutingPencil/Cauchy.lean`).

The entries of `P`, `Q` and the off-diagonal entries of the companion in the eigenbasis are
positive (`CubicFirst.lean`, `CubicSecond.lean`, `CubicPartnerSigns.lean`). By
`CubicTransfer.lean` this suffices.

Motivation: the stronger form of the seventh Casimir problem in
`docs/conjectures/seventh_casimir.md`, arXiv:2407.19181v2,
lines 883–885.

## Main results

* `LGT.SU3Vertex.Excess.first_strictlyTotallyPos`,
  `LGT.SU3Vertex.Excess.second_strictlyTotallyPos` — the two factors.
* `LGT.SU3Vertex.Excess.creation_strictlyTotallyPos` — the product.
-/

open Matrix ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) {t : ℝ}

/-- For `t ≥ 0` every minor of `P = V_n(t + 1)⁻¹ V_n(t)` is positive. -/
theorem first_strictlyTotallyPos (ht : 0 ≤ t) : (s.first n t).IsStrictlyTotallyPos :=
  s.first_pos_of_entries n ht (s.partner_pos n ht) (s.first_pos n ht)

/-- For `t ≥ 0` every minor of `Q = V_{n+1}(t)⁻¹ E V_n(t + 1)` is positive. -/
theorem second_strictlyTotallyPos (ht : 0 ≤ t) : (s.second n t).IsStrictlyTotallyPos :=
  s.second_pos_of_entries n ht (s.partner_pos (n + 1) ht) (s.second_pos n ht)

/-- **Strict total positivity.** For `t ≥ 0` every minor of the matrix `V_{n+1}(t)⁻¹ E V_n(t)` of
the two determinant creators in the ordered eigenbases of the cubic matrices is positive. -/
theorem creation_strictlyTotallyPos (ht : 0 ≤ t) :
    (s.creation n t).IsStrictlyTotallyPos :=
  s.creation_pos_of_entries n ht (s.partner_pos n ht) (s.partner_pos (n + 1) ht)
    (s.first_pos n ht) (s.second_pos n ht)

end LGT.SU3Vertex.Excess
