/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.SignedPascal

/-!
# Signed Pascal coordinates for the cubic at a trivalent vertex

Consider the three-term matrix in the stronger question in
`docs/conjectures/seventh_casimir.md` (motivation, arXiv:2407.19181v2,
lines 687–691 and 883–885). In column `j`, the two triples of powers are
`(j,j+a,j+b)` and `(n-j,n-j+c,n-j+d)`. We allow all four excesses to be
nonnegative reals. The factor `ζ` permits a deformation from a diagonal
matrix. The diagonal also includes the term `-ρ j`.

In the original matrix the two entries across an edge have opposite signs.
In signed Pascal coordinates both are negative when `ζ, ρ > 0`. Indeed one
band remains cubic, while the other factors into a linear term and a quadratic
term which is positive even at `ζ = 0`.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace LGT.SU3Vertex

/-- The two pairs of excesses within the two oriented triples at a vertex. -/
structure Excess where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d

namespace Excess

variable (s : Excess) (n : ℕ)

/-- Sum of the six powers in every column. -/
def w : ℝ := 3 * n + s.a + s.b + s.c + s.d

def A (x : ℝ) : ℝ := x * (x + s.a) * (x + s.b)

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

def diagonalAt (x : ℝ) : ℝ := ζ * (s.B n x - s.A x) - ρ * x

/-- The matrix in the monomial basis, with a choice of scale and scalar term. -/
def cubic : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  tri n (fun i ↦ ζ * s.B n i) (fun i ↦ s.diagonalAt n ζ ρ i)
    (fun i ↦ -ζ * s.A (i + 1))

/-- Lower band in the new coordinates. -/
def lower (i : ℕ) : ℝ := -ζ * s.B n i

/-- Diagonal in the new coordinates. -/
def middle (i : ℕ) : ℝ :=
  -(i : ℝ) * (ρ + ζ * (((i : ℝ) + s.a) * (i + s.b) + s.B n i - s.B n (i - 1)))

/-- Upper band in the new coordinates. -/
def upper (i : ℕ) : ℝ :=
  -((i : ℝ) + 1) * (ρ + ζ * i * (s.w n + 1 - i))

theorem lower_neg (hζ : 0 < ζ) (i : ℕ) (hi : i < n) : s.lower n ζ i < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos hζ) (s.B_pos n (by exact_mod_cast hi))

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

/-- Signed Pascal conjugation, also valid at the diagonal endpoint. -/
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
