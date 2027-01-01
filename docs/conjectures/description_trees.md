# The planar one-link integral counts description trees

Source: S. Voloshyn, arXiv:2611.11670, "A conjectural description-tree refinement", equation
`eq:gww-tree-refinement`; also arXiv:2609.31189 and the comments of OEIS A336110.

**Status.** Proved in Lean for every `s`. The source compares the two sides for `s ≤ 9`.

## The claim

The coefficients of the planar `SU(N)` one-link integral are `R_0 = u/(1+u)`,
`R_n = u R_{n−1}''' / (n(n+1)(2n+1))` (`gRec`). With the description trees `T_s` of type `(2,2)` with
`s ≥ 1` edges,

> each leaf has label `2`, each nonroot internal vertex `v` has an integer label
> `2 ≤ ℓ(v) ≤ 2 + Σ_{w child of v} ℓ(w)`, and the root attains the upper bound. Call an internal
> vertex maximal when this upper bound is attained, and put
> `ν(τ) = #{leaves} + #{maximal internal vertices}`; the root therefore always contributes.

the conjecture is `R_s(u) = u B_s(−u)/(1+u)^{3s+1}`, `B_s(z) = Σ_{τ ∈ T_s} z^{ν(τ)−2}`.

## What is proved in Lean

In `LGTLean/Examples/OneLink/`, namespace `LGT.OneLink`.

| Statement | Declaration |
|---|---|
| The trees, `ν`, and the finite set of trees with `s` edges | `PlaneForest`, `PlaneForest.stat`, `descriptionTrees`, `mem_descriptionTrees` |
| `(y−1) F_{n+1}(y) = y² Σ_{i+j=n} ((1+z(y−1)) F_i(y) − F_i(1)) F_j(y)`, `F_n(y) = Σ_f z^{ν} y^{sum of root labels}` over the forests with `n` vertices | `forestSum_succ` |
| `Σ_n F_n(1) (T/(1+x)³)ⁿ = (1+x)(1−K)((1−K)+x(1+K)²)/((1−K)+x(1+K))²` at `z = −x`, `T = K(1/(1+K)+x/(1−K))²` | `Param.mk_forestSum_eq` |
| **`(1+u)^{3s+1} R_s(u) = u Σ_τ (−u)^{ν(τ)−2}`, `s ≥ 1`** | `planarCoeff_eq_sum_descriptionTrees` |
| The coefficient of `z^n` in the numerator is the number of trees with `ν = n+2` | `coeff_numerator_eq_card` |
| `R_s = −(s+1)` times the coefficient of `(h/2)^{2s+2}` in `h²/4 − P(x)`, `s ≥ 1`, the limit proved in `sun_one_link_large_n.md` | `planarCoeff_eq_limitSeries` |

A tree is encoded by the label of its root and the plane forest of its children. A leaf has no
children, so the condition `2 ≤ ℓ ≤ 2 + 0` on its label says `ℓ = 2`.

## The proof

1. Removing the root of the first tree of a forest gives the recursion of the table. With
   `y = 1 + v`, `q` for the vertices and `c = F(0)` it reads
   `v F = v + q(1+v)² ((1+zv)F − c) F`: one catalytic variable `v`, quadratic in `F`.
2. The equation determines `F` (a contraction in `q`). For the `c` of the table its discriminant has
   the double root `v = K/(1+x+xK)`, and the other factor has constant term one. So the discriminant is
   the square of a power series, the quadratic formula gives a solution, and its value at `v = 0`
   is `c`.
3. With `γ = c/(1+x)` one has `−T(2T∂_T + x∂_x)γ = xK/(1−K)`. The coefficients of `K/(1−K)` are known
   products, so those of `γ` are too, and they satisfy the recursion for `−R_s`.

The parameter `K` is the one of the large-`N` limit of the integral. The proof is not a bijection: the
source also asks for a correspondence between trees and the expansion of the integral that preserves
the statistic, which is open.

## Numerical check

`scripts/numerics/check_description_trees.py`: both sides in exact arithmetic for `s ≤ 18`.

## Relation to the literature

A web search and the list of the author's later papers on arXiv on 2026-12-25 showed no proof. The
search was not exhaustive. The unrefined count, at `z = 1`, is classical (Cori, Schaeffer).
