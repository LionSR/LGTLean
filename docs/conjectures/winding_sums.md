# The quark number density as a finite sum over windings

Source: J. Bloch, F. Bruckmann and T. Wettig, *Subset method for one-dimensional QCD*,
arXiv:1307.1416, Appendix `app:nP`. The labels below are those of its TeX source.

## The claim

For `SU(3)` lattice QCD in `0 + 1` dimensions with `N_f` flavors let `P` be the Polyakov loop,
`det D = ∏_j (2 cosh μ_c + p_j + 1/p_j)` with the eigenvalues `p_j` of `e^μ P`, and
`⟨O⟩ = ∫ dP det D^{N_f} O / ∫ dP det D^{N_f}`. The source expands the density
`n = (1/N_f) ∂_μ log Z` in geometric series and obtains (equation `finsums`), with `ω = 1, …, 2 N_f + 3`,

- `n = -3 - 2 ∑_ω (-1)^ω cosh(ω μ_c) e^{ω μ} ⟨tr P^ω⟩` for `μ < -μ_c`,
- `n = ∑_ω (-1)^ω e^{-ω μ_c} (e^{-ω μ} ⟨tr P^{†ω}⟩ - e^{ω μ} ⟨tr P^ω⟩)` for `-μ_c < μ < μ_c`,
- `n = 3 + 2 ∑_ω (-1)^ω cosh(ω μ_c) e^{-ω μ} ⟨tr P^{†ω}⟩` for `μ > μ_c`.

> We conjecture that all three finite sums are identical over the complete μ-range, which we explicitly
> verified for N_f = 1 and N_f = 2.

## Result

True, and more generally for `SU(N_c)`: with `3` replaced by `N_c ≥ 2` in the constant and in the last
winding number `2 N_f + N_c`, each of the three sums equals the density `n`, for every `N_f ≥ 1`, all real
`μ` (also `μ = ±μ_c`, which the case distinction leaves out) and all real `μ_c`:
`quarkDensity_eq_sumLow`, `quarkDensity_eq_sumMiddle`, `quarkDensity_eq_sumHigh`. The conjecture of the
source is the case `N_c = 3` of `sums_identical`. The symmetric form that the source derives from the
conjecture is `quarkDensity_eq_symmetric`.

In Lean `N_c = l + 1`. `eig_two` and `jacobian_two` show that for `l = 2` the eigenvalues and the Jacobian
are those of the source (equations `eq:eigrep`, `eq:J`).

## Proof

1. With `a = e^{μ_c}` and a sum over `ω ≤ K`, the product of the third sum with one factor telescopes:

   `(a + 1/a + p + 1/p) (1 + ∑_{ω ≤ K} (-1)^ω (a^ω + a^{-ω}) p^{-ω})`
   `= p - 1/p + (-1)^K [(a^{K+1} + a^{-K-1}) p^{-K} + (a^K + a^{-K}) p^{-K-1}]`,

   and the same with `p ↦ 1/p` for the first sum and with a similar remainder for the second.
2. The term `p - 1/p` gives `∂_μ Z`. The remainder contributes integrals of `p_j^{±K}` or `p_j^{±(K+1)}`
   times `N_f - 1` factors for the eigenvalue `j`, `N_f` factors for each of the others, and the Jacobian.
3. Give the eigenvalue `j` the weight `N_c - 1` and the others the weight `-1`. The product of all
   eigenvalues has weight 0, so the weight is well defined on `SU(N_c)`. In absolute value the factors have
   weights at most `(N_c - 1)(N_f - 1) + (N_c - 1) N_f` and the Jacobian at most `N_c (N_c - 1)`, since the
   eigenvalue `j` is in `N_c - 1` pairs, each of weight `N_c`. The power of `p_j` has weight at least
   `(N_c - 1) K`. For `K ≥ 2 N_f + N_c` this exceeds the sum `(N_c - 1)(2 N_f + N_c - 1)`, so every monomial
   has a nonzero weight and its integral vanishes. The argument needs `N_c ≥ 2`.
4. `Z > 0` (`partitionFunction_pos`): `det D^{N_f}` times the Vandermonde determinant is a combination with
   nonnegative coefficients of alternating sums `det (e_j^{x_i})` with monotone exponents, and contains
   the Vandermonde determinant itself with a positive coefficient.

No series is summed and no continuation in `μ` is used. The identity also follows by analytic
continuation from the derivation in the source.

## Declarations

All in `LGTLean/Models/SubsetMethod/WindingSums.lean`, namespace `LGT.Euclidean.WindingSums`. The theorems depend
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What is not formalized

The average over `SU(N_c)` is defined by the integral over the eigenvalues with the Vandermonde Jacobian,
as in Appendix `app:eigrep` of the source for `SU(3)`. That this is the Haar average of a class function
(the Weyl integration formula) is not proved here (`docs/paper-gaps/winding_sums_eigenvalues.tex`).

## Status in the literature

One web search in December 2026 found no published proof. The later paper arXiv:2410.02328 on
one-dimensional QCD cites the source; a text search of it found no mention of the conjecture.

Numerically (floating point), for `SU(3)`, the three sums and the density agree for `N_f = 1, 2, 3, 4` at four pairs
`(μ_c, μ)` each.
