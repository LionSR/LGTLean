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

True for every `N_f ≥ 1`, all real `μ` and all real `μ_c`: each sum equals `n`
(`LGT.Euclidean.WindingSums.sums_identical`, `quarkDensity_eq_sumLow`, `quarkDensity_eq_sumMiddle`,
`quarkDensity_eq_sumHigh`). The symmetric form that the source derives from the conjecture follows
(`quarkDensity_eq_symmetric`).

## Proof

1. With `a = e^{μ_c}` and a sum over `ω ≤ K`, the product of the third sum with one factor telescopes:

   `(a + 1/a + p + 1/p) (1 + ∑_{ω ≤ K} (-1)^ω (a^ω + a^{-ω}) p^{-ω})`
   `= p - 1/p + (-1)^K [(a^{K+1} + a^{-K-1}) p^{-K} + (a^K + a^{-K}) p^{-K-1}]`,

   and the same with `p ↦ 1/p` for the first sum and with a similar remainder for the second.
2. The term `p - 1/p` gives `∂_μ Z`. The remainder contributes integrals of `p_j^{±K}` or `p_j^{±(K+1)}`
   times `N_f - 1` factors for the eigenvalue `j`, `N_f` factors for each of the others, and the Jacobian.
3. Give the eigenvalue `j` the weight 2 and the others the weight -1. The product of the three
   eigenvalues has weight 0, so the weight is well defined on `SU(3)`. The factors have weights at most
   `2 (N_f - 1) + 2 N_f` in absolute value and the Jacobian at most 6. For `K ≥ 2 N_f + 3` the power of
   `p_j` has a weight of absolute value at least `4 N_f + 6 > 4 N_f + 4`. So every monomial has a nonzero
   weight and its integral vanishes.
4. `Z > 0` (`partitionFunction_pos`): `det D^{N_f}` times the Vandermonde determinant is a combination with
   nonnegative coefficients of alternating sums `det (e_j^{x_i})` with decreasing exponents, and
   contains the Vandermonde determinant itself with a positive coefficient.

No series is summed and no continuation in `μ` is used. The identity also follows by analytic
continuation from the derivation in the source.

## Declarations

All in `LGTLean/Euclidean/WindingSums.lean`, namespace `LGT.Euclidean.WindingSums`. The theorems depend
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What is not formalized

The average over `SU(3)` is defined by the integral over the eigenvalues with the Jacobian of equation
`eq:J`, as in Appendix `app:eigrep` of the source. That this is the Haar average of a class function (the
Weyl integration formula) is not proved here (`docs/paper-gaps/winding_sums_eigenvalues.tex`).

## Status in the literature

One web search in December 2026 found no published proof. The later paper arXiv:2410.02328 on
one-dimensional QCD cites the source; a text search of it found no mention of the conjecture.

Numerically (floating point) the three sums and the density agree for `N_f = 1, 2, 3, 4` at four pairs
`(μ_c, μ)` each.
