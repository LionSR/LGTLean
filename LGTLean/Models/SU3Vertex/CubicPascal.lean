/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.SignedPascal

/-!
# The cubic operator of an `SU(3)` vertex in signed Pascal coordinates

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of
order `n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`.

For suitable `ρ` and `ζ = 1` this is, up to a factor and an additive constant, the matrix of the
cubic missing-label operator of a trivalent `SU(3)` vertex in the naive kets of a sector (see
`CubicExcess.lean`). The factor `ζ` deforms it to the diagonal matrix with entries `-ρ j`.

For `ζ > 0` the two entries `C_{j+1,j}` and `C_{j,j+1}` have opposite signs, so `C` is not similar
to a real symmetric matrix by a diagonal change of basis. Let `P` be the signed Pascal matrix
`P_{ij} = (-1)^j (j choose i)` (`ManyBody.ThreeTerm.pascal`). The main result is the identity
`P C = C' P`, where `C'` is tridiagonal with

  `C'_{i+1,i} = -ζ B(i)`,   `C'_{i,i+1} = -(i + 1) (ρ + ζ i (w + 1 - i))`,
  `C'_{i,i} = -i (ρ + ζ ((i + a) (i + b) + B(i) - B(i - 1)))`,

and `w = 3 n + a + b + c + d`.

For `ζ, ρ > 0` both entries beside the diagonal are negative, so `C'` is diagonally similar to a
real symmetric tridiagonal matrix. This gives real distinct eigenvalues for `C`. The upper entries
remain negative at `ζ = 0`.

Motivation: the stronger question in `docs/conjectures/seventh_casimir.md` (arXiv:2407.19181v2,
lines 687–691 and 883–885).

## Main definitions

* `LGT.SU3Vertex.Excess` — the four numbers `a, b, c, d`.
* `LGT.SU3Vertex.Excess.cubic` — the matrix `C`.
* `LGT.SU3Vertex.Excess.lower`, `LGT.SU3Vertex.Excess.middle`, `LGT.SU3Vertex.Excess.upper` — the
  entries of `C'`.

## Main results

* `LGT.SU3Vertex.Excess.pascal_cubic` — `P C = C' P` for all real `ζ, ρ`.
* `LGT.SU3Vertex.Excess.lower_neg`, `LGT.SU3Vertex.Excess.upper_neg` — the off-diagonal entries of
  `C'` are negative.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace LGT.SU3Vertex

/-- Four nonnegative real numbers `a, b, c, d`. They describe the kets of a sector: in ket `j` of
a chain of `n + 1` kets the powers of the three links of one cyclic orientation are
`j, j + a, j + b`, and those of the other orientation are `n - j, n - j + c, n - j + d`. -/
structure Excess where
  /-- The first excess of the increasing triple. -/
  a : ℝ
  /-- The second excess of the increasing triple. -/
  b : ℝ
  /-- The first excess of the decreasing triple. -/
  c : ℝ
  /-- The second excess of the decreasing triple. -/
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d

namespace Excess

variable (s : Excess) (n : ℕ)

/-- The sum `w = 3 n + a + b + c + d` of the six link powers. It is the same for all kets of the
chain. -/
def w : ℝ := 3 * n + s.a + s.b + s.c + s.d

/-- The product `A(x) = x (x + a) (x + b)` of the three powers that increase along the chain. -/
def A (x : ℝ) : ℝ := x * (x + s.a) * (x + s.b)

/-- The product `B(x) = (n - x) (n - x + c) (n - x + d)` of the three powers that decrease. -/
def B (x : ℝ) : ℝ := (n - x) * (n - x + s.c) * (n - x + s.d)

theorem w_bound : 3 * (n : ℝ) ≤ s.w n := by
  unfold w
  linarith [s.ha, s.hb, s.hc, s.hd]

theorem A_zero : s.A 0 = 0 := by simp [A]

theorem B_last : s.B n n = 0 := by simp [B]

theorem A_pos {x : ℝ} (hx : 0 < x) : 0 < s.A x :=
  mul_pos (mul_pos hx (add_pos_of_pos_of_nonneg hx s.ha)) (add_pos_of_pos_of_nonneg hx s.hb)

theorem B_pos {x : ℝ} (hx : x < n) : 0 < s.B n x :=
  mul_pos (mul_pos (sub_pos.mpr hx) (add_pos_of_pos_of_nonneg (sub_pos.mpr hx) s.hc))
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hx) s.hd)

variable (ζ ρ : ℝ)

/-- The function `ζ (B(x) - A(x)) - ρ x`, whose values at `0, …, n` are the diagonal entries of
`C`. -/
def diagonalAt (x : ℝ) : ℝ := ζ * (s.B n x - s.A x) - ρ * x

/-- The tridiagonal matrix `C` of order `n + 1` with diagonal entries `ζ (B(j) - A(j)) - ρ j`,
`C_{j+1,j} = ζ B(j)` and `C_{j-1,j} = -ζ A(j)`. -/
def cubic : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  tri n (fun i ↦ ζ * s.B n i) (fun i ↦ s.diagonalAt n ζ ρ i)
    (fun i ↦ -ζ * s.A (i + 1))

/-- The entry `-ζ B(i)` in row `i + 1` and column `i` of `C' = P C P⁻¹`, with `P` the signed
Pascal matrix. -/
def lower (i : ℕ) : ℝ := -ζ * s.B n i

/-- The diagonal entry `-i (ρ + ζ ((i + a) (i + b) + B(i) - B(i - 1)))` of `C' = P C P⁻¹`. -/
def middle (i : ℕ) : ℝ :=
  -(i : ℝ) * (ρ + ζ * (((i : ℝ) + s.a) * (i + s.b) + s.B n i - s.B n (i - 1)))

/-- The entry `-(i + 1) (ρ + ζ i (w + 1 - i))` in row `i` and column `i + 1` of `C' = P C P⁻¹`. -/
def upper (i : ℕ) : ℝ :=
  -((i : ℝ) + 1) * (ρ + ζ * i * (s.w n + 1 - i))

/-- For `ζ > 0` the entries of `C'` below the diagonal are negative. -/
theorem lower_neg (hζ : 0 < ζ) (i : ℕ) (hi : i < n) : s.lower n ζ i < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos hζ) (s.B_pos n (by exact_mod_cast hi))

/-- For `ζ ≥ 0` and `ρ > 0` the entries of `C'` above the diagonal are negative. -/
theorem upper_neg (hζ : 0 ≤ ζ) (hρ : 0 < ρ) (i : ℕ) (hi : i < n) :
    s.upper n ζ ρ i < 0 := by
  have hw : 0 ≤ s.w n + 1 - i := by
    have e : (i : ℝ) < n := by exact_mod_cast hi
    linarith [s.w_bound n, Nat.cast_nonneg (α := ℝ) n]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (add_pos_of_pos_of_nonneg hρ
    (mul_nonneg (mul_nonneg hζ (Nat.cast_nonneg i)) hw))

private theorem pascal_entry (i j : ℕ) :
    - (ζ * s.B n j) * previous j i +
        (s.diagonalAt n ζ ρ j - ζ * s.B n j -
          (-ζ * ((j : ℝ) + s.a) * (j + s.b)) * (j - (i : ℝ))) * j.choose i =
      s.lower n ζ (i - 1) * previous j i + s.middle n ζ ρ i * j.choose i +
        s.upper n ζ ρ i * j.choose (i + 1) := by
  let x := (i : ℝ) - 1
  let y := (j : ℝ)
  let f := (n - y) ^ 2 + (n - y) * (n - x) + (n - x) ^ 2 +
    (s.c + s.d) * (n - y + (n - x)) + s.c * s.d
  have hl : s.lower n ζ (i - 1) * previous j i =
      -ζ * s.B n x * previous j i := by
    by_cases h : 0 < i
    · simp [lower, x, Nat.cast_sub h]
    · simp [previous, h]
  rw [hl]
  have hb : s.B n j = s.B n x - ((j : ℝ) - i + 1) * f := by
    unfold B f x y
    ring
  have hf : ((j : ℝ) + s.a) * (j + s.b) - f =
      ((i : ℝ) + s.a) * (i + s.b) + s.B n i - s.B n x +
        (j - (i : ℝ)) * (s.w n + 1 - i) := by
    unfold B f x y w
    ring
  unfold diagonalAt A middle upper
  change _ = -ζ * s.B n x * previous j i + -(i : ℝ) * (ρ +
    ζ * (((i : ℝ) + s.a) * (i + s.b) + s.B n i - s.B n x)) * j.choose i + _
  linear_combination
    -ζ * previous j i * hb +
    ζ * f * previous_raise j i -
    ζ * i * (j.choose i : ℝ) * hf -
    (ρ + ζ * i * (s.w n + 1 - i)) * choose_raise j i

/-- **Signed Pascal coordinates.** For all real `ζ, ρ` one has `P C = C' P`, where
`P_{ij} = (-1)^j (j choose i)` and `C'` is the tridiagonal matrix with entries `lower`, `middle`,
`upper`. -/
theorem pascal_cubic :
    pascal n * s.cubic n ζ ρ =
      tri n (s.lower n ζ) (s.middle n ζ ρ) (s.upper n ζ ρ) * pascal n := by
  have hu : (fun i : ℕ ↦ -ζ * s.A (i + 1)) =
      (fun i : ℕ ↦ ((i : ℝ) + 1) *
        (fun k : ℕ ↦ -ζ * ((k : ℝ) + s.a) * (k + s.b)) (i + 1)) := by
    funext i
    simp only [A, Nat.cast_add, Nat.cast_one]
    ring
  ext i j
  unfold cubic
  rw [hu, pascal_mul_tri (fun k : ℕ ↦ -ζ * ((k : ℝ) + s.a) * (k + s.b))
    (fun k ↦ ζ * s.B n k) _ (by simp [s.B_last]), tri_mul_pascal]
  exact congrArg ((-1 : ℝ) ^ j.val * ·) (s.pascal_entry n ζ ρ i j)

end Excess
end LGT.SU3Vertex
