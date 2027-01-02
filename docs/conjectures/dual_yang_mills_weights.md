# Signs of the dual weights of pure Yang–Mills theory

**Status.** For `N ≥ 2` and `L ≥ 3`, the average sign is exponentially small in
volume at every fixed positive coupling for both `SU(N)` and `U(N)` after contraction in `d ≥ 4`
and with representation labels in `d ≥ 3`.
In three dimensions every outward boundary of a set of cubes has a strictly positive
contracted `SU(N)` weight. See [the bounds and proofs](../new-results/dual_weight_bounds.md).

| Statement | Declaration in `LGTLean/Models/DualWeights/` |
|---|---|
| `∫ tr(UA) tr(U⁻¹B) dU = tr(AB)/N` | `integral_trace_mul_trace_inv` |
| `∫ tr(U²) (tr U)^{N-2} dU = -1` | `integral_trace_sq` |
| Gluing of words along a link | `integral_merge`, `integral_glue` |
| `W(n, n̄)` of equation `Yang_exp` | `weight` |
| The surface, and that it is glued to the word `c c` | `surface`, `glues_surface` |
| `W(n, n̄) = -N^{-33}` for all `N ≥ 2` | `weight_occupation` |
| `SU(2)`, `SU(3)`, with occupation numbers `0` and `1` | `exists_weight_two`, `exists_weight_three` |
| Not all `W(n, n̄)` are nonnegative | `not_weight_nonneg` |
| The irreducible representations as blocks of the group algebra; they sum to `1` | `Block`, `sum_block` |
| `W(n, n̄, λ)` of equation `final_form`, for `SU(N)` and `U(N)` | `resolvedWeight`, `unitaryResolvedWeight` |
| `∑_λ W(n, n̄, λ) = W(n, n̄)` for `SU(N)` | `sum_resolvedWeight` |
| Some `W(n, n̄, λ)` is negative, `SU(N)`, `N ≥ 2`, `d ≥ 4` | `exists_resolvedWeight_neg` |
| `W(n, n̄, λ) = -2^{-17}`, `SU(2)`, `d ≥ 3`, occupation numbers `0` and `1` | `resolvedWeight_cubes` |
| The same for `U(2)` | `unitaryResolvedWeight_cubes` |
| After contraction, `-4/(N^{26}(N²-1))` for both groups in `d ≥ 4` | `DoubleDisc.weight_faces`, `DoubleDisc.balanced`, `unitaryWeight_eq` |
| After contraction, `-4/(N^{34}(N²-1))` with 38 distinct plaquettes | `DoubleDisc.exists_negative` |
| One contact, `-binom(N,2) N^{-21}` for both groups, `d ≥ 3` | `Pinch.exists_negative`, `Pinch.resolved_occupation`, `Pinch.unitary_eq` |
| Exponential decay with volume at fixed `β > 0` | `exists_averageSign_rate`, `exists_resolvedAverageSign_rate` |
| Positive two-state contraction of outward cubical boundaries | `Cubical.boundary_formula`, `Cubical.weight_boundary_pos` |

No declaration uses an axiom besides `propext`, `Classical.choice` and `Quot.sound`. The definition of
`W(n, n̄, λ)` inserts the central projector of `λ_ℓ` at every link. That this is the sum over `a_ℓ, b_ℓ` printed in
the source is shown on paper in `docs/paper-gaps/dual_weights_resolved_terms.tex`.

## The claim

Sources: G. Gagliardi and W. Unger, *Towards a Dual Representation of Lattice QCD*,
arXiv:1811.02817, and, by the same authors, *A new dual representation for staggered lattice QCD*,
arXiv:1911.08389. Line numbers refer to the TeX sources on arXiv.

The strong coupling expansion of the Wilson action (equation `Yang_exp` of the first paper) is

`Z = ∑_{n, n̄} ∏_p (β/2N)^{n_p + n̄_p} / (n_p! n̄_p!) · W(n, n̄)`,
`W(n, n̄) = ∫ ∏_ℓ dU_ℓ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p}`.

The integral over a link is decomposed into irreducible representations `λ_ℓ`, `W(n, n̄) = ∑_λ W(n, n̄, λ)`.

- 1811.02817, line 189, equation `final_form`: `W({n_p, n̄_p}, {λ_ℓ}) ≥ 0`, written over the brace.
- 1811.02817, line 197: "Therefore, by adding partitions λ_ℓ as an auxiliary degree of freedom, we end up
  with a partition function that contains only positive terms."
- 1911.08389, line 647: "Our representation is also valid for pure Yang Mills theory, which is sign problem
  free after contracting the tensor network."

No proof is given in either text. The dimension of the lattice and the group (`U(N)`, `SU(N)`) are general;
the second abstract says that the method is not limited to any dimension or gauge group. In two dimensions
the weights are nonnegative, because every link is in at most two plaquettes.

## The counterexample

In four dimensions `W(n, n̄)` is negative for some occupation numbers, for every `SU(N)`, `N ≥ 2`. Then
`W(n, n̄, λ)` is negative for some `λ`.

Let `c` be the boundary of a plaquette `D` of `ℤ⁴`, and let `S` be a surface of plaquettes such that every link
outside `c` is in no or two plaquettes of `S`, every link of `c` is in two, `D` is not in `S`, and `S` cut
along `c` is a disc whose boundary runs twice around `c` in the same direction. Uncut, `S` is a projective plane
and `c` a one-sided curve in it. Take `n = 1` on `S`, with the orientation of the cut disc, and `n = N - 2` on `D`.
Integrate the links outside `c` with `∫ dU tr(AU) tr(BU†) = tr(AB)/N`. This glues the plaquettes of `S` to the disc,
and with the holonomy `C` of `c`

`W = N^{1 - |S|} ∫ dC tr(C²) (tr C)^{N-2} = - N^{1 - |S|}`.

The last integral is the multiplicity of the determinant in `p_2 p_1^{N-2}`, the character of the sign
representation at a transposition.

Such a surface exists in `ℤ⁴` with `|S| = 34`, found by integer programming; it lies in a box of
`2 × 3 × 3 × 3` sites, has 68 links, and touches itself at no site. For `SU(3)` the
configuration has 35 plaquettes with occupation number one.

For `U(N)`, `N ≥ 2`, take instead `n̄ = 2` on a disc `D` of `F ≥ 2` plaquettes with boundary `c`. Then

`W = N^{1 - |S|} (d_2^{1-F} - d_{11}^{1-F}) < 0`, `d_2 = N(N+1)/2`, `d_{11} = N(N-1)/2`,

since `tr(C²) = s_2 - s_{11}` and `d_2 > d_{11}`. The [two-plaquette construction](../new-results/dual_weight_bounds.md)
realizes this proposal for `F = 2` in Lean. It uses a new sheet with 26 faces in place of
the 34-face one. Both the charge cancellation and the full weight are verified, and
the result holds for `SU(N)` too. Replacing one layer of the filling by two caps gives
the binary example at every rank.

## Exact evaluation

The contraction of the link integrals `∫ U U† = δδ/N` and `∫ U^{⊗N} = εε/N!` over the color indices of the 34
or 35 plaquettes, in floating point with exact integer contractions, gives

| Group | Plaquettes | `W` | `-N^{-33}` |
|---|---|---|---|
| `SU(2)` | 34 | `-1.1641532182693481e-10` | `-1.1641532182693481e-10` |
| `SU(3)` | 35 | `-1.7988650924514e-16` | `-1.7988650924514e-16` |
| `SU(4)` | 34, and one with `n = 2` | `-1.3552527156069e-20` | `-1.3552527156069e-20` |

The surface, as (base site; directions of the plaquette), directions `1, …, 4`, with `D = (0,0,0,0; 1,2)`:

(0,-1,-1,-1; 2,3), (0,-1,-1,-1; 2,4), (0,-1,-1,-1; 3,4), (0,-1,-1,0; 1,2), (0,-1,-1,0; 1,3), (0,-1,0,-1;
2,3), (0,-1,0,-1; 3,4), (0,-1,0,0; 1,3), (0,-1,1,-1; 2,4), (0,-1,1,0; 1,2), (0,0,-1,-1; 2,3), (0,0,-1,-1;
2,4), (0,0,-1,0; 1,2), (0,0,0,-1; 2,4), (0,0,0,-1; 3,4), (0,0,0,0; 1,3), (0,0,0,0; 1,4), (0,0,0,0; 2,4),
(0,0,0,1; 1,2), (0,1,-1,-1; 3,4), (0,1,-1,0; 1,3), (0,1,0,0; 1,4), (1,-1,-1,0; 2,4), (1,-1,-1,0; 3,4),
(1,-1,-1,1; 2,3), (1,-1,0,0; 3,4), (1,-1,0,1; 2,3), (1,-1,1,0; 2,4), (1,0,-1,0; 2,3), (1,0,-1,0; 3,4),
(1,0,0,0; 2,3), (1,0,0,1; 2,3), (1,0,1,0; 2,4), (1,1,0,0; 3,4).

## Three dimensions

**The terms with fixed `λ`.** Take three elementary cubes that meet at a site `x` and pairwise share a link at
`x`, for example those with corners `(0,0,0)`, `(1,1,0)`, `(1,0,1)`, with `x = (1,1,1)`. Let `n` and `n̄` be `1` on
the 18 plaquettes of their boundaries, oriented outwards. The three shared links have `d_ℓ = 2`, the other links
`d_ℓ = 1`. For `d_ℓ = 2` the irreducible representations of `S_2` are one-dimensional, and the link integral is
`∑_λ P_λ ⊗ P_λ / D_λ` with the projector `P_λ` on symmetric or antisymmetric tensors. At `x` the color lines of
the three cubes give the trace of `P_λ P_λ' P_λ''` on `(ℂ^N)^{⊗3}`, each factor on two of the tensor factors; at the
far end of a shared link they give `tr P_λ = D_λ`. For `N = 2` and three antisymmetric projectors

`tr(P_12 P_13 P_23) = (8 - 3·4 + 3·2 - 4)/8 = -1/4`,

and the 30 other links and 15 other corners give `2^{15 - 30}`. Hence `W(n, n̄, λ) = -2^{-17}`, at order `β^{18}`.
With four cubes, every two of which share a link at `x` (24 plaquettes, six shared links, all antisymmetric), the
trace is negative for `N = 2, 3, 4, 5` and positive for `N = 6`. So the printed inequality `final_form` fails for
`d = 3`. The full contraction over color indices, in floating point and without gauge fixing, gives

| `N` | Cubes | `W(n, n̄, λ)`, all `λ_ℓ` antisymmetric | `W(n, n̄)` |
|---|---|---|---|
| 2 | 3 | `-7.62939453125e-06 = -2^{-17}` | `2^{-12}` |
| 2 | 4 | `-1.19209e-07` | `2^{-16}` |
| 3 | 3 | `0` | `3^{-12}` |
| 3 | 4 | `-2.15098e-10` | `3^{-16}` |
| 4 | 4 | `-1.36424e-12` | `4^{-16}` |
| 5 | 4 | `-1.31072e-14` | `5^{-16}` |

**The sum over `λ`.** In these examples `W(n, n̄)` is positive, and no negative `W(n, n̄)` is known for `d = 3`.
For `SU(2)` on `3 × 3 × 3` sites a random search that minimizes `W / ∑ |terms|` found only `W > 0`, with
the smallest ratio `0.998`: about 600 000 steps with occupation numbers up to 2 and 13 000 with numbers up to 3,
repeated visits and steps skipped for their size included. The terms are those of the expansion of the
plaquette traces in characters, and some of them are negative. 

A second search used `SU(2)` with occupation numbers `0` and `1` on larger boxes. The occupied plaquettes were
taken to be the boundary of a set of cubes, so every occupied link has two or four of them. The integral over a link with four is a
combination of two pairings, so `W` is a contraction of tensors with bonds of dimension two; it was evaluated in
floating point, without sampling error. An annealing search that lowers `W` relative to the contraction with
absolute values met only `W > 0`: 54 000 steps on `2³` cubes, 15 000 on `3³` and 13 000 on `4³`, repeated visits
included. In 20 random sets of cubes in the `4³` box `W` was a power of two within rounding. This is not general:
for the checkerboard of 32 cubes `W ≈ 2^{-127.927}`. The [positive two-state contraction](../new-results/dual_weight_bounds.md)
now proves strict positivity for that entire class of cubical boundaries, at every rank for
outward orientations, and at rank two for arbitrary orientations.

Whether `W(n, n̄) ≥ 0` holds for `d = 3` is open,
and with it the claim "after contracting the tensor network" in three dimensions.

## Consequences and limits

- The 34-face projective plane with its disc has total order `N + 32` for `SU(N)`.
  The balanced sheet has order 30 for both groups or 38 with binary occupation.
  The five-cube example has order 22 at every rank with the labels retained.
  None of these orders is asserted to be minimal. The volume bounds hold at every fixed
  `β > 0` and concern these choices of variables.
- The argument for `W(n, n̄)` needs a one-sided curve on a surface that is embedded up to touching at sites. In three
  dimensions a projective plane does not embed.

## What was known

- Nonorientable surfaces in the strong coupling expansion for `SU(2)` are well known.
- Negative terms are known in other dual forms of `SU(2)` gauge theory. C. Gattringer and C. Marchis,
  arXiv:1609.00124, give a term of order `β⁴` with a negative sign in the expansion in abelian color cycles. In the
  spin foam form in three dimensions the `18j` symbol takes negative values; see J. W. Cherrington,
  J. D. Christensen and I. Khavkine, arXiv:0705.2629, and N. D. Hari Dass and D.-S. Shin, hep-lat/0011038, and for
  four dimensions J. W. Cherrington, arXiv:0910.1890.
- These are terms of finer or different expansions and do not contradict the claim discussed here. Searches in
  December 2026 found no published statement that `W(n, n̄)` or `W(n, n̄, λ)` can be negative; they were not
  exhaustive.
