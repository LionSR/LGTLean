/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingChambers
import LGTLean.Net.InversePositive.FirstZero

/-!
# Bounds for the coupling at a first zero, in terms of the matrix entries

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of
a trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive
kets, taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators
cleared. The chain has triples `X, Y` of link quanta for the two orientations of a closed circuit,
and the determinant creator of `A` occurs `t` times.

The entries of `M_s` are `d_s(X, Y)` on the diagonal and, in the two rows before, `-V(X) p_s(X, Y)`
and `-V(X) V(X - 1)`, with `V(X) = X₀ X₁ X₂`. The eigenvalue equation `M_A M_B v = σ² v` is
equivalent to a pair of equations for two sequences, `M_A u + σ v = 0` and `M_B v + σ u = 0`. In
the proof that one coordinate determines `v`, the coupling is increased from zero to `σ`, and one
asks at which site `i + 1` a component can vanish first. If this happens in the component for
`M_s`, the entries near column `i`, with the triples `x, y`, satisfy the inequalities
`ManyBody.InversePositive.Contact`, which give lower bounds for the square `r` of the coupling.

## Main definitions

Let `s'` be the species other than `s`, and

    P = p_s(x + 2, y - 2),  Q = p_{s'}(x + 1, y - 1),  K = p_s(x, y),  R = p_{s'}(x, y) + V(x - 1),
    d = d_s(x, y),  D = d_{s'}(x, y),  E = d_s(x - 1, y + 1),
    β = d_{s'}(x - 1, y + 1) - V(x - 1) (p_{s'}(x - 1, y + 1) + V(x - 2)).

* `firstBound`: `16 (P Q - Q V(x - 1) - E) d`.
* `secondBound`: `6 K P β + (8 D + 3 P R)(2 d - V(x)(2 V(x - 1) + K))`, for `s = B`.

## Main results

The coefficients are assumed to satisfy the sign conditions and inequalities `localWindow`.

* `LGT.SU3Vertex.LoopChart.Shooting.local_first`: `firstBound < 16 r` at a first zero.
* `LGT.SU3Vertex.LoopChart.Shooting.local_second`: for `s = B`, `secondBound ≤ 16 r` under the
  conditions `(3P/8)(P + R) < P Q - D` and `6 E < K P`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

open ManyBody.InversePositive

section Coefficients

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

/-- `P = p_s(x + 2, y - 2)`, the off-diagonal coefficient two columns after the given one. -/
def front := edgeValue s (x + 1 + 1) (y - 1 - 1) t

/-- `Q = p_{s'}(x + 1, y - 1)`, the off-diagonal coefficient of the other matrix in the next
column. -/
def opposite := edgeValue (!s) (x + 1) (y - 1) t

/-- `E = d_s(x - 1, y + 1)`, the diagonal entry in the previous column. -/
def prior := siteValue s (x - 1) (y + 1) t

/-- `β = d_{s'}(x - 1, y + 1) - V(x - 1) (p_{s'}(x - 1, y + 1) + V(x - 2))`: the diagonal entry of
the other matrix in the previous column minus the magnitudes above it. -/
def remainder :=
  prior (!s) x y t - volume (x - 1) * (edgeValue (!s) (x - 1) (y + 1) t + volume (x - 1 - 1))

/-- `P Q - Q V(x - 1) - E`. -/
def diagonalTest :=
  front s x y t * opposite s x y t - opposite s x y t * volume (x - 1) - prior s x y t

/-- `K P = p_s(x, y) p_s(x + 2, y - 2)`. -/
def edgePair := edgeValue s x y t * front s x y t

/-- `8 D + 3 P R`, with `R = p_{s'}(x, y) + V(x - 1)`. -/
def sumTest :=
  let a : R := 2 + 2
  2 * a * siteValue (!s) x y t +
    (2 + 1 : R) * front s x y t * (edgeValue (!s) x y t + volume (x - 1))

/-- `2 d - V(x) (2 V(x - 1) + K)`. -/
def reserve :=
  2 * siteValue s x y t - volume x * (2 * volume (x - 1) + edgeValue s x y t)

end Coefficients

variable (s : Bool) (x y : Fin 3 → ℝ) (t : ℝ)

/-- The sign conditions and inequalities `ManyBody.InversePositive.Window` for the coefficients
`P, Q, K, R, d, D, E, V(x), V(x - 1), β`. -/
def localWindow :=
  Window (front s x y t) (opposite s x y t) (edgeValue s x y t)
    (edgeValue (!s) x y t + volume (x - 1)) (siteValue s x y t) (siteValue (!s) x y t)
    (prior s x y t) (volume x) (volume (x - 1)) (remainder s x y t)

/-- The inequalities `ManyBody.InversePositive.Contact` that hold at a first zero, for the
coefficients `P, Q, K, R, d, D, E, V(x), V(x - 1), β`, the square `r` of the coupling, and five
values of the two sequences near this site. These are the arguments `a b c d e`; the argument `d` is
not the diagonal entry. -/
def localContact (r a b c d e : ℝ) :=
  Contact (front s x y t) (opposite s x y t) (edgeValue s x y t)
    (edgeValue (!s) x y t + volume (x - 1)) (siteValue s x y t) (siteValue (!s) x y t)
    (prior s x y t) (volume x) (volume (x - 1)) (remainder s x y t) r a b c d e

/-- `16 (P Q - Q V(x - 1) - E) d`, sixteen times the first lower bound for the square of the
coupling. -/
def firstBound := 16 * (diagonalTest s x y t * siteValue s x y t)

/-- `6 K P β + (8 D + 3 P R)(2 d - V(x)(2 V(x - 1) + K))` for `s = B`, sixteen times the second
lower bound. -/
def secondBound :=
  6 * (edgePair true x y t * remainder true x y t) +
    sumTest true x y t * reserve true x y t

/-- `α (P + R) < P Q - D`, with `α = 3P/8` for `s = B` and `α = P/6` for `s = A`. -/
def separation :=
  let p := front s x y t
  let q := opposite s x y t
  let r := edgeValue (!s) x y t + volume (x - 1)
  (if s then 3 * p / 8 else p / 6) * (p + r) < p * q - siteValue (!s) x y t

/-- `6 E < K P`. -/
def strength := 6 * prior s x y t < edgePair s x y t

variable {s x y t} {r a b c d e : ℝ}

/-- **First bound.** If the coefficients satisfy `localWindow`, then at a first zero
`16 (P Q - Q V(x - 1) - E) d < 16 r`, where `r` is the square of the coupling. -/
theorem local_first (hw : localWindow s x y t) (hc : localContact s x y t r a b c d e) :
    firstBound s x y t < 16 * r :=
  mul_lt_mul_of_pos_left (Window.first hw hc) (by norm_num)

/-- **Second bound.** At a first zero in the component for `M_B`, if the coefficients satisfy
`localWindow`, `(3P/8)(P + R) < P Q - D` and `6 E < K P`, then `secondBound x y t ≤ 16 r`, where
`r` is the square of the coupling. -/
theorem local_second (hw : localWindow true x y t)
    (hc : localContact true x y t r a b c d e) (hs : separation true x y t)
    (hk : strength true x y t) : secondBound x y t ≤ 16 * r := by
  have hp : 0 < front true x y t := Window.p hw
  have he : 0 ≤ prior true x y t := Window.hE hw
  have hf := Window.second hw hc (a := 3 * front true x y t / 8)
    (by positivity) (le_of_lt hs) (by
      unfold strength edgePair at hk
      linarith only [hk, he])
  unfold secondBound sumTest reserve edgePair
  dsimp only
  linarith only [hf]

end LGT.SU3Vertex.LoopChart.Shooting

end
