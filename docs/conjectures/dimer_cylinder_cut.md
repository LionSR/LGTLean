# The most probable boundary configuration of dimers on a cylinder

Sources: arXiv:1108.1699v2, lines 616–629; arXiv:2601.15377v4, `supplement.tex`, lines 753–757, with the footnote
"Formally, we do not prove the second equality, though it holds intuitively and numerically".

## Statement

Cut a cylinder into two equal halves. Let `Z(S)` be the dimer partition function of a half without the vertices `S` of
the row at the cut. The sources use that the configuration without dimers across the cut is the most probable one,
`p_max = Z(∅)² / Z_cyl`. For this it is necessary that `Z(S) ≤ Z(∅)` for all `S`.

## Status

| Lattice and weights | Status |
|---|---|
| Square, even circumference `2ℓ`, weight `a` along the rows and `1` across: equal weights, or `2a^ℓ ≥ 1`, or an even number of rows in each half | proved in Lean, as a statement on the probabilities: `isGreatest_boundaryProbability` |
| Square, one row in each half, `2a^ℓ < 1` | false, proved in Lean: `cutPartition_one_empty_lt_univ` |
| Triangular, every number of rows, weight `a ≥ 1` along the row at the cut, equal weights between this row and the next one, arbitrary weights elsewhere | `Z(S) ≤ Z(∅)` proved in Lean: `Triangular.cutPartition_le` |
| Triangular with the weights of the sources (`t ≠ 0, 1`; `α ≠ 1`) | open; true in computations, except for a cut through the bonds of weight `α` |
| Triangular, largest eigenvalue of the reduced density matrix when the crossing bonds belong to one subsystem, row weight `a ≥ 2` at the cut | proved in Lean: `Triangular.densityEigenvalue_le` |
| The same for `a < 2`, in particular for equal weights | open; true in computations |

So the result is **partial** for the second source, whose lattice is triangular with a weight `α` near 3, and it covers
the square lattice and `t = 1` of the first source up to the last two lines of the table. The remaining scope is in
`docs/paper-gaps/smp12_ssla26_dimer_cut_weights.tex`. A short search found no earlier proof.

## Proofs

**Square lattice.** A reflection of the columns through the centres of two opposite bonds splits the partition function as
`Σ_U w(U) f(U) f(θU)`, so by Cauchy–Schwarz `Z(S)² ≤ Z(S') Z(S'')` for the two symmetric sets that agree with `S` on one
half. Among the maximizers of `Z` take one with the least number of domain walls. A reflection through a wall gives two
maximizers whose average number of walls is smaller. So a maximizer without walls exists, that is `∅` or the whole row `R`.

* If `2a^ℓ ≥ 1`, then `Z(R) ≤ Z(∅)`, because the row has two coverings of weight `a^ℓ`.
* If the number of rows is even, a reflection of the rows gives `Z(R)² ≤ Z(∅) Z'`, where in `Z'` the first and the last row
  are missing. `Z' ≤ Z(∅)`: move the rows by one and cover the last two rows by vertical dimers.

**Triangular lattice.** Let `x₀` and `x₀ + k` be neighbouring elements of `S`. Then `a Z(S) ≤ Z(S ∖ {x₀, x₀ + k})`; repeat this
until `S` is empty. The proof moves the missing vertex along the row: with `t_i` the vertices of the row, `u_i, u_{i+1}`
the neighbours of `t_i` in the next row, and `X` the other vertices, one shows by induction on `k - m`

    b Z(X ∖ u_m ∪ {t_m, …, t_{k-1}}) + a Z(X ∪ {t_{m+1}, …, t_{k-1}}) ≤ Z(X ∪ {t_m, …, t_k}).

Both sides are expanded at their first vertex, and the terms on the left are found among those on the right. Only the
expansion of the partition function at a vertex is used, no planarity and no Kasteleyn matrix. For different weights
of the two edges from `t_i` each step loses a factor.

## Computations

`numerics/cylinder_cut.py` (square and simple triangular weights, `L ≤ 7`), `numerics/triangular_cylinder_cut.py` (weights of the
second source). For the second source, with the cut between two fundamental domains, `L = 4, 6, 8`, up to six
columns and `1/4 ≤ α ≤ 5`: `Z(S)/Z(∅) ≤ 0.376` for nonempty `S`, and the eigenvalue of the reduced density matrix at `S` is at most
`0.32` times the one at `∅`. With the cut through the bonds of weight `α` the ratio of the eigenvalues exceeds one for `α ≥ 2` and three columns, for
example `9.2` for `L = 4`, `α = 3`. So the formula of the source needs the cut between two fundamental domains, which
is where the source has it.

## A second, short item: frozen fragments in arXiv:2505.18143

The source (line 735) reads off a plot that the fraction of completely frozen fragments "appears to rapidly approach `1/3`", and
says in a caption that it is "close to `1/3`". The precise value follows from its own counting formula. This is on
paper, not in Lean.

Let `W(n) = Σ_{3q+4z=n} C(q+z, q)` be the number of words in blocks of lengths 3 and 4. The number of fragments of a chain of
`N` atoms is `Σ_{k≥0} W(N+5-2k)`, up to the empty word, and a fragment with `k` pairs has dimension one for `k = 0` and, apart
from at most two words of one letter, only then. Let `ρ > 0` be the root of `ρ⁴ = ρ + 1`, so `ρ⁻³ + ρ⁻⁴ = 1`. By the renewal theorem
for steps 3 and 4, which have no common divisor, `W(n) ρ⁻ⁿ → 1 / (3ρ⁻³ + 4ρ⁻⁴)`. By dominated convergence the fraction of frozen
fragments converges to

    1 / Σ_{k≥0} ρ^{-2k} = 1 - ρ⁻² = 0.328956…,

and the growth rate `1.22` of the number of fragments, also read off a plot, is `ρ = 1.220744…`. The formula agrees with the
exact numbers to eight digits at `N = 200`.
