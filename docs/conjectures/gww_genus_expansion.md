# The form of the genus expansions in the gapped phase of the Gross–Witten–Wadia model

Source: arXiv:1707.09625 (E. Alfinito, M. Beccaria), Eqs. (3.43), (3.47), (3.57) and TeX lines 1189–1193: "the starting
point is an educated guess for the `g` dependence of the coefficients […] Such expressions should be proved rigorously".

**Status.** All three equations are proved in Lean for the averages over `U(N)`, as asymptotic expansions at fixed `g > 1`
to every order.

**Notation.** `x = N g`, `h = 1/x`, `ξ = N/x = 1/g`, `s = √(1−ξ)`, `D_N = det I_{i−j}(x)`, `E_N = det I_{i−j+1}(x)`,
`α_N = E_N/D_N`, `g > 1`.

## Proved in Lean: the formal series

The source obtains the expansion from the recursion of Periwal and Shevitz as a formal series in `1/N`. In that sense, with
`α_N = α(ξ, h)`, `α_{N±1} = α(ξ ± h, h)`:

| Statement | Declaration |
|---|---|
| `(1−α²)(α(ξ+h) + α(ξ−h)) = 2ξα`, `α(ξ, 0) = s`, has exactly one formal solution | `Genus.isGenusSolution_genusSol`, `Genus.IsGenusSolution.unique` |
| Eq. (3.43), `W_1 = ⟨Tr U⟩/N`: the coefficient of `N^{−2p}`, `p ≥ 2`, is `P(g)/(g−1)^{3p−2}`, `deg P ≤ p−2` | `Genus.genus_form` |
| its terms `1 − 1/(2g)` and `−1/(8g(g−1))`; the odd orders vanish | `Genus.genus_zero`, `genus_one`, `genus_odd` |
| Eq. (3.47), `W_3 = ⟨Tr U³⟩/N`: for `p ≥ 1`, `P(g)/((g−1)^{3p−2} g³)`, `deg P ≤ p+1`; the planar term | `Genus.cubic_form`, `cubic_zero` |
| Eq. (3.57), `⟨Tr U Tr U²⟩_c`: for `p ≥ 1`, `P(g)/((g−1)^{3p−1} g³)`, `deg P ≤ p`; the planar term | `Genus.pair_form`, `pair_zero` |

**Argument.** The coefficient of `h^m` in `α` is a combination of `s^k`, `k` odd, `1−3m ≤ k ≤ 1−2m`. Put
`⟨Tr U⟩ = Y/(2h)`, `Y = (1−α²)(1 + α(ξ+h)α(ξ−h))`. Lower weights: second differences gain two units. Upper weights: with
`u = α(ξ)α(ξ+h)` the equation gives `u(ξ) + u(ξ−h) = 2(1−ξ)` at top weight, so `u = 1−ξ−h/2` there and
`α²α(ξ+h)α(ξ−h) = (1−ξ)² − h²/4` has no top term of order larger than two. At `ξ = 0` the equation forces `α² = 1`, so `Y` is
divisible by `ξ`. These three facts bound the numerator. For `W_3` and the pair the last cancellation is not needed.

`W_3` and the pair are expressed by `Y` and `α²` through the loop equations, which are proved for the integral below.

## Proved in Lean: exact identities at finite `N`

For `x > 0`, file `Examples/OneLink/PlaquettePainleve.lean`:

* `D_{N+2} D_N = D_{N+1}²(1 − α_{N+1}²)` (`plaqD_mul`);
* discrete Painlevé II, `(1−α_N²)(α_{N+1}+α_{N−1}) = (2N/x) α_N` (`plaqAlpha_painleve`), from the orthogonal polynomials of
  the weight (`reflCoeff_painleve`, `toepAlpha_painleve`, for any symmetric sequence with the Bessel recursion);
* the Schur flow `α_N' = (1−α_N²)(α_{N−1}−α_{N+1})/2` (`hasDerivAt_plaqAlpha`);
* `⟨Re Tr U⟩ = (x/2)(1−α_N²)(1+α_{N+1}α_{N−1})` for the Haar integral over `U(N)` (`integral_re_trace`);
* the Toda equation `(x⟨Tr U⟩)' = x(1−α_N²)` (`hasDerivAt_mul_plaqW`).

Loop equations, `N` the size, `⟨·⟩` the average with weight `exp(x Re Tr U)`: the Schwinger–Dyson equation for left
translations by `exp(tX)` (`schwinger_dyson`), and from it

* `⟨Tr U²⟩ = N − (2N/x)⟨Tr U⟩`, Eq. (2.7) of the source (`plaqAvg_sq`);
* `⟨(Tr U)²⟩ = ⟨Tr U⟩² + 1 − α_N² − 2⟨Tr U⟩/x` (`plaqAvg_trace_sq`);
* `⟨Tr U³⟩ = ⟨Tr U⟩ − (2/x)(N⟨Tr U²⟩ + ⟨(Tr U)²⟩)` (`plaqAvg_cube`);
* `⟨Tr U Tr U²⟩ = N⟨Tr U⟩ − (2/x)(N⟨(Tr U)²⟩ + ⟨Tr U²⟩)` (`plaqAvg_pair`).

The first three identities of the first list and the loop equations are classical. No source was found for the fourth identity in this form; no search was made that would exclude one.

## Proved in Lean: the expansion is asymptotic

File `Examples/OneLink/GenusAsymptotics.lean`. For fixed `g > 1` and every `P`, as `N → ∞`,
`W_1 = Σ_{p<P} w_p(g) N^{−2p} + O(N^{−2P})`, with `w_p` the coefficients of the formal series
(`Genus.integral_re_trace_asymptotic`). With `genus_form` this is Eq. (3.43) for the Haar integral over `U(N)`
(`Genus.exists_wilson_expansion`). The constants are not explicit and the bound is not uniform as `g → 1`.

1. `0 < α_n ≤ 1` and `1 − n/x ≤ α_n` (`plaqAlpha_pos`, `plaqAlpha_le_one`, `le_plaqAlpha`): `ψ_n = 1 − n/x` is affine with
   `ψ_n² ≤ 1 − n/x`, so `α_n/ψ_n` has no minimum below one.
2. The formal series cut at order `L`, `φ_n`, solves the recursion up to `O(h^L)`, uniformly for `n/x ≤ 1−δ`
   (`Genus.IsGenusSolution.residual`), and `φ_0 = 1`.
3. `e_n = α_n − φ_n` satisfies `2λ|e_n| ≤ |e_{n+1}| + |e_{n−1}| + O(h^{L−1})`, `λ > 1`. By a discrete maximum principle
   (`le_of_two_mul_le`) `|e_n| ≤ C h^{L−1} + C λ^{n−M}`, `M ≈ (1−δ)x` (`Genus.IsGenusSolution.exists_error_bound`). At
   `n = N` the second term is exponentially small.
4. The exact formula for `⟨Re Tr U⟩` transfers the expansion.

The expansions of `α_N`, `α_{N±1}` and the exact formulas give Eqs. (3.47) and (3.57) in the same way, file
`Examples/OneLink/LoopAsymptotics.lean` (`Genus.exists_cubic_expansion`, `Genus.exists_pair_expansion`).

## Numerical only

`scripts/numerics/check_gww_genus_expansion.py`: the identities at two points; the coefficients of `W_1` for `p = 2, …, 5` and those of
`W_3` and the pair for `p = 0, …, 3` equal the ones printed in the source.

## Open

* Uniformity as `g → 1`, explicit constants, the expansion of `log D_N`, and the exponentially small corrections.
* The corresponding forms for `W_k`, `k ≥ 4`, which the source mentions without writing them.
