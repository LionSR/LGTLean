/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingGrid
import LGTLean.Net.Krylov.RatioSolution
import LGTLean.Models.SU3Vertex.ZeroRows

/-!
# Polynomial bounds for the equations of the zero eigenvector

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The absolute values `z_i` of the coordinates of the zero eigenvector of the seventh Casimir operator
satisfy one linear equation for each `i`, with `(X, Y) = (x + i, y + n - i)`, `V(X) = X₀ X₁ X₂` and
`q(X, Y) = edgeNear X Y t`,

    V(Y+1) V(Y+2) z_{i-1} + V(Y+1) q(Y, X) z_i = V(X+1) q(X, Y) z_{i+1} + V(X+1) V(X+2) z_{i+2},

where `z_{-1} = z_{n+2} = 0`. With the triples `(X, Y)` of row `i`, put `p_i = q(Y, X)` and
`q_i = q(X, Y)`. This file compares two consecutive rows, with the triples `(x, y + 1)` and
`(x + 1, y)`, so that

    p_i = start x y t,       p_{i+1} = finish x y t,
    q_{i+1} = start y x t,   q_i = finish y x t.

## Main results

Let `x, y, t ≥ 0` be real.

* `LGT.SU3Vertex.LoopChart.Ratios.data`: `p_i < p_{i+1}`, `V(x) p_{i+1} ≤ V(x + 1) p_i` and
  `16 V(x + 1) q_i ≤ p_i p_{i+1}`.
* `LGT.SU3Vertex.LoopChart.Ratios.slopes`: with `L = V(x + 1)`, `M = V(x + 2)`, `u = V(x)`,
  `U = V(x + 1)`, `p = p_i`, `P = p_{i+1}`, `q = q_i`,
  `4 (M + L) ((P - p) p + 2 (U - u) q) ≤ 3 (M - L) (p² + 2 u q)`. The same holds with the constant
  `5` instead of `3`, the same `L` and `M`, and `u = V(y)`, `U = V(y + 1)`, `p = q_{i+1}`,
  `P = q_i`, `q = p_{i+1}`.

These are the hypotheses under which the ratios `z_{i+1} / z_i` are controlled by an iteration
(`ManyBody.FourTerm.RatioData.Regular`).

The inequalities are certified by coefficients. An `Expr k` is a polynomial expression with integer
coefficients in `k` variables. The Boolean tests `Expr.check` and `Grid.input` evaluate its positive
and its negative part at one large integer point, so that all coefficients can be read off as
digits, and return `true` only if every coefficient is nonnegative (for `Grid.input`, if the weights
of the grid separate the monomials, which `Grid.good` tests). The kernel evaluates them through
`decide +kernel`. Applied to `f - 1` such a test gives `f > 0` at all nonnegative arguments. In the
last two inequalities the squares `spread` are subtracted first, because of monomials of degree
eight with negative coefficients.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Ratios

open ManyBody.PolynomialCertificate ManyBody.FourTerm

section Tests

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (x y : Fin 3 → R) (t : R)

/-- `q(y + 1, x)`, the coefficient `p_i` of the row with triples `(x, y + 1)`. -/
def start := near (factors (y + 1) x (t + 2)) (y + 1 + 1) x

/-- `q(y, x + 1)`, the coefficient `p_{i+1}` of the row with triples `(x + 1, y)`. -/
def finish := near (factors y (x + 1) (t + 2)) (y + 1) (x + 1)

/-- The difference `p_{i+1} - p_i`. -/
def gain := finish x y t - start x y t

/-- `V(x + 1) p_i - V(x) p_{i+1}`. -/
def compare :=
  volume (x + 1) * start x y t - volume x * finish x y t

/-- `p_i p_{i+1} - 16 V(x + 1) q_i`. -/
def margin :=
  let four := (2 + 2 : R)
  finish x y t * start x y t - (four * four) * (volume (x + 1) * finish y x t)

/-- `k (M - L) (p² + 2 u q) - 4 (M + L) ((P - p) p + 2 (U - u) q)`, where `L` and `M` are the
arguments `L` and `H`. It is nonnegative if and only if `ManyBody.FourTerm.Slope u U p P q L H k`
holds. -/
def change (u U p P q L H k : R) :=
  k * (H - L) * (p * p + 2 * u * q) -
    (2 + 2 : R) * (H + L) * ((P - p) * p + 2 * (U - u) * q)

/-- `V(x)² ((x₀ - x₁)² + (x₁ - x₂)² + (x₀ - x₂)²)`. -/
def spread :=
  let sq := fun a : R ↦ a * a
  sq (volume x) * (sq (x 0 - x 1) + sq (x 1 - x 2) + sq (x 0 - x 2))

/-- The difference of the two sides of the first slope inequality, with the constant `3`, minus
`12 · spread x`. -/
def increase :=
  change (volume x) (volume (x + 1)) (start x y t) (finish x y t) (finish y x t)
    (volume (x + 1)) (volume (x + 1 + 1)) (2 + 1 : R) -
      ((2 + 1) * (2 + 2) : R) * spread x

/-- The difference of the two sides of the second slope inequality, with the constant `5` and the
roles of `x` and `y` exchanged in the rates, minus `spread x`. -/
def decrease :=
  change (volume y) (volume (y + 1)) (start y x t) (finish y x t) (finish x y t)
    (volume (x + 1)) (volume (x + 1 + 1)) (2 + 2 + 1 : R) - spread x

end Tests

/-- Weights that separate the monomials of degree at most nine in seven variables. -/
private def grid : Grid 7 where
  w := ![9786, 33167, 3795, 38121, 2699, 34696, 39216]
  top := 39216
  degree := 9
  height := 39

private theorem grid_good : grid.good = true := by decide +kernel

open Shooting

private theorem gain_ok : short.input (gain inputX inputY inputT - 1) = true := by
  decide +kernel

private theorem compare_ok : short.input (compare inputX inputY inputT) = true := by
  decide +kernel

private theorem margin_ok : short.input (margin inputX inputY inputT) = true := by
  decide +kernel

set_option Elab.async false

private theorem increase_ok : grid.input (increase inputX inputY inputT) = true := by
  decide +kernel

private theorem decrease_ok : grid.input (decrease inputX inputY inputT) = true := by
  decide +kernel

variable {x y : Fin 3 → ℝ} {t : ℝ}

/-- **Consecutive rows.** For real `x, y, t ≥ 0`: `p_i < p_{i+1}`, `V(x) p_{i+1} ≤ V(x + 1) p_i`,
and `16 V(x + 1) q_i ≤ p_i p_{i+1}`, with `p_i = start x y t`, `p_{i+1} = finish x y t` and
`q_i = finish y x t`. -/
theorem data (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    start x y t < finish x y t ∧
    volume x * finish x y t ≤ volume (x + 1) * start x y t ∧
    16 * (volume (x + 1) * finish y x t) ≤ finish x y t * start x y t := by
  have hz := inputs_nonneg hx hy ht
  have eh₁ : (gain inputX inputY inputT).value (inputs x y t) = gain x y t := by rfl
  have h₁ := Grid.pos short_good gain_ok _ hz
  rw [eh₁] at h₁
  have eh₂ : (compare inputX inputY inputT).value (inputs x y t) = compare x y t := by rfl
  have h₂ := Grid.nonneg short_good compare_ok _ hz
  rw [eh₂] at h₂
  have eh₃ : (margin inputX inputY inputT).value (inputs x y t) = margin x y t := by rfl
  have h₃ := Grid.nonneg short_good margin_ok _ hz
  rw [eh₃] at h₃
  unfold margin at h₃
  norm_num only [sub_nonneg] at h₃
  exact ⟨sub_pos.mp h₁, sub_nonneg.mp h₂, h₃⟩

/-- `spread x` is a product of squares and sums of squares, hence nonnegative. -/
theorem spread_nonneg (x : Fin 3 → ℝ) : 0 ≤ spread x := by
  simp only [spread, ← sq]
  positivity

/-- **Slope inequalities.** For real `x, y, t ≥ 0` the inequality `ManyBody.FourTerm.Slope` holds
for `V(x), V(x + 1), p_i, p_{i+1}, q_i` with the constant `3`, and for
`V(y), V(y + 1), q_{i+1}, q_i, p_{i+1}` with the constant `5`, both with the reference values
`V(x + 1)` and `V(x + 2)`. -/
theorem slopes (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    Slope (volume x) (volume (x + 1)) (start x y t) (finish x y t) (finish y x t)
      (volume (x + 1)) (volume (x + 1 + 1)) 3 ∧
    Slope (volume y) (volume (y + 1)) (start y x t) (finish y x t) (finish x y t)
      (volume (x + 1)) (volume (x + 1 + 1)) 5 := by
  have hz := inputs_nonneg hx hy ht
  have eh₁ : (increase inputX inputY inputT).value (inputs x y t) = increase x y t := by rfl
  have h₁ := Grid.nonneg grid_good increase_ok _ hz
  rw [eh₁] at h₁
  have eh₂ : (decrease inputX inputY inputT).value (inputs x y t) = decrease x y t := by rfl
  have h₂ := Grid.nonneg grid_good decrease_ok _ hz
  rw [eh₂] at h₂
  have hp := spread_nonneg x
  unfold increase change at h₁
  unfold decrease change at h₂
  unfold Slope
  exact ⟨by linarith only [h₁, hp], by linarith only [h₂, hp]⟩

end LGT.SU3Vertex.LoopChart.Ratios

end
