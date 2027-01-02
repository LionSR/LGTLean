/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.CircuitTest
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# Integer weights for testing polynomial coefficients

To show that a polynomial `f = Σ_e f_e z^e` in `k` variables with integer coefficients has only
nonnegative coefficients, one substitutes `z_i = 2^{(h + 1) w_i}` for natural numbers `w_i`. If
`Σ_i w_i e_i` takes different values on all exponents `e` with `|e| ≤ d = deg f`, and if the
coefficients have at most `h` bits, then the coefficients can be read off as digits of two
integers, the values of the positive and of the negative part of `f`. A
`ManyBody.PolynomialCertificate.Grid k` consists of the weights `w_i`, their maximum `top`, the
degree `d` and the bound `height` on the number of bits. `Grid.good` checks the separation of the
exponents, and `Grid.input` tests a polynomial. A `Plan` has a grid for the factors and a larger
grid for products of factors. The weights of the latter are reduced modulo a period, so that the
factors are expanded once over a period and then copied.

## Main definitions

The variables are six link quanta and the excess `t`, which is the number of determinant creators.

* `LGT.SU3Vertex.LoopChart.Shooting.short`: a grid for seven variables and degree six.
* `LGT.SU3Vertex.LoopChart.Shooting.tail`: a grid for eight variables and degree six.
* `LGT.SU3Vertex.LoopChart.Shooting.plan`: a plan for products of degree at most thirteen in seven
  variables.

The theorems `plan_good`, `short_good` and `tail_good` verify the separation in the kernel. The
weights come from a numerical search, on which nothing depends.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

/-- Weights for polynomials of degree at most six in seven variables: six link quanta or parameters
for them, and the excess. -/
def short : Grid 7 where
  w := ![843, 3513, 128, 4098, 601, 4159, 4389]
  top := 4389
  degree := 6
  height := 37

/-- Weights for polynomials of degree at most six in eight variables. The eighth variable is the
distance between two columns of a chain. -/
def tail : Grid 8 where
  w := ![2648, 12175, 1000, 11427, 1936, 10522, 2531, 13348]
  top := 13348
  degree := 6
  height := 37

/-- Weights for products of degree at most thirteen in seven variables, whose factors are tested
with `short`. The output uses 3,803,775 digits in place of `14^7 = 105,413,504`. Modulo the period
31,961 the weights have residues of at most 4,959, and a factor of degree six is expanded modulo
this period. -/
def plan : Plan 7 where
  small := short
  large := ⟨![292598, 291656, 260172, 256417, 206, 512, 4959], 292598, 13, 63⟩
  period := 31961
  levels := 6

/-- The plan is admissible: different exponents have different weights in both grids, and the
period is compatible with the copies. -/
theorem plan_good : plan.good = true := by decide +kernel

/-- The grid `short` separates the exponents of total degree at most six. -/
theorem short_good : short.good = true := (Plan.grids plan_good).1

/-- The grid `tail` separates the exponents of total degree at most six. -/
theorem tail_good : tail.good = true := by decide +kernel

end LGT.SU3Vertex.LoopChart.Shooting

end
