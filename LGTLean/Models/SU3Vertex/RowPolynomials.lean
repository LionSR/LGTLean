/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SymmetricRow

/-!
# The coefficients of the zero equations as functions of the row index

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The zero eigenvector of the seventh Casimir operator satisfies one equation for each row
`0 ≤ i ≤ n`, whose coefficients are products of `V(x) = x₀ x₁ x₂` and `edgeNear` at the triples
`x + i`, `y + n - i`. Put `S(x) = x₀ + x₁ + x₂`, `P(x) = x₀x₁ + x₁x₂ + x₂x₀`, and let
`F = intercept` and `D = decrement` be the polynomials of `SymmetricRow.lean`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.VolumeCubic`: the cubic polynomial `i (i (i + a) + b)`, stored as the
  pair of integers `a`, `b`.
* `LGT.SU3Vertex.LoopChart.compileVolume`: the cubic with `a = S(x)` and `b = P(x)`.

## Main results

* `LGT.SU3Vertex.LoopChart.eval_volume`: if an entry of `x` is zero, the value of this cubic at `i`
  is `V(x + i)`.
* `affine_left`, `affine_right` (in `LGT.SU3Vertex.LoopChart`): for `0 ≤ i ≤ n`, with `D` at
  `(x, y + n)`,

    edgeNear (x + i) (y + n - i) t = F(x, y + n) - D i - V(x + i) + 2 V(y + n - i),
    edgeNear (y + n - i) (x + i) t = F(y + n, x) + D i - V(y + n - i) + 2 V(x + i).
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.FourTerm

/-- The cubic polynomial `i (i (i + quadratic) + linear)` with integer coefficients. -/
structure VolumeCubic where
  /-- The coefficient of `i`. -/
  linear : ℤ
  /-- The coefficient of `i²`. -/
  quadratic : ℤ
deriving Repr

/-- The cubic with the coefficients `P(x) = x₀x₁ + x₁x₂ + x₂x₀` and `S(x) = x₀ + x₁ + x₂`. -/
def compileVolume (x : Fin 3 → ℕ) :=
  (⟨second (counts x), perimeter (counts x)⟩ : VolumeCubic)

/-- The value `i (i (i + quadratic) + linear)` of the cubic at a natural number `i`. -/
def VolumeCubic.eval (x : VolumeCubic) (i : ℕ) :=
  (i : ℤ) * (i * (i + x.quadratic) + x.linear)

/-- The triple `x + i` in a ring, for a natural number `i`. -/
theorem counts_rise {R : Type*} [CommRing R] (x : Fin 3 → ℕ) (i : ℕ) :
    (counts (rise x i) : Fin 3 → R) = counts x + fun _ ↦ (i : R) := by
  funext j
  simp [counts, rise]

/-- The triple `x + (n - i)` is `(x + n) - i` in a ring, for `i ≤ n`. -/
theorem counts_rise_sub {R : Type*} [CommRing R] (x : Fin 3 → ℕ) {i n : ℕ} (hi : i ≤ n) :
    (counts (rise x (n - i)) : Fin 3 → R) = counts (rise x n) - fun _ ↦ (i : R) := by
  rw [counts_rise, counts_rise, Nat.cast_sub hi]
  funext j
  simp [add_sub_assoc]

/-- If an entry of `x` is zero, the cubic of `x` has the value `V(x + i)` at `i`. -/
theorem eval_volume (x : Fin 3 → ℕ) (hx : ∃ k, x k = 0) (i : ℕ) :
    (compileVolume x).eval i = volume (counts (rise x i)) := by
  obtain ⟨k, hk⟩ := hx
  rw [counts_rise, volume_shift, volume_zero _ hk, zero_add]
  rfl

/-- `edgeNear (x + i) (y + n - i) t = F(x, y + n) - D i - V(x + i) + 2 V(y + n - i)` for
`i ≤ n`. -/
theorem affine_left (x y : Fin 3 → ℕ) (t : ℕ) {n i : ℕ} (hi : i ≤ n) :
    edgeNear (rise x i) (rise y (n - i)) t =
      intercept (counts x) (counts (rise y n)) (t : ℤ) -
      decrement (counts x) (counts (rise y n)) (t : ℤ) * i -
      volume (counts (rise x i)) + 2 * volume (counts (rise y (n - i))) := by
  rw [edgeNear_symmetric, counts_rise_sub y hi, counts_rise x i, intercept_shift]

/-- `edgeNear (y + n - i) (x + i) t = F(y + n, x) + D i - V(y + n - i) + 2 V(x + i)` for
`i ≤ n`. -/
theorem affine_right (x y : Fin 3 → ℕ) (t : ℕ) {n i : ℕ} (hi : i ≤ n) :
    edgeNear (rise y (n - i)) (rise x i) t =
      intercept (counts (rise y n)) (counts x) (t : ℤ) +
      decrement (counts x) (counts (rise y n)) (t : ℤ) * i -
      volume (counts (rise y (n - i))) + 2 * volume (counts (rise x i)) := by
  have h := intercept_shift (counts (rise y n)) (counts x) (t : ℤ) (-(i : ℤ))
  have h₁ : counts (rise y n) + (fun _ ↦ -(i : ℤ)) = counts (rise y (n - i)) := by
    rw [counts_rise_sub y hi]; rfl
  have h₂ : counts x - (fun _ ↦ -(i : ℤ)) = counts (rise x i) := by
    rw [counts_rise]
    funext j
    simp
  rw [h₁, h₂, decrement_symm, mul_neg, sub_neg_eq_add] at h
  rw [edgeNear_symmetric, h]

end LGT.SU3Vertex.LoopChart

end
