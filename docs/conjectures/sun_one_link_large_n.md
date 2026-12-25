# The `SU(N)` one-link integral at large `N`

Source: O. Borisenko, V. Chelnokov, S. Voloshyn, *The large N limit of SU(N) integrals in lattice
models*, arXiv:2008.00773, Section 3, Appendix and Summary.

**Status.** The conjecture is proved in Lean, in the reading "every coefficient of the expansion in
`h` converges". The convergence of the function at a fixed real `h` is open here.

## The claim

With `Q_N(r,q) = Σ_{λ ⊢ r} d(λ) d(λ + q^N)` (`QSUN`), `Q_N(r,q) = (r+qN)! A_N(q) B_N(r,q)`
(`QSUN_small`) and `H_N(h,q) = Σ_r (Nh/2)^{2r} B_N(r,q) / r!` (`Hfunct1`), the source writes:

> In reality, we *conjecture* that the following expression
> `H_N(h,|q|) = exp[N² (h²/4 − P(x))]` (`Hfunct_res`), where `x = q/N` and
> `P(x) = Σ_{m≥1} x^m (−1)^{m+1} Σ_{k≥0} (h/2)^{2k+2} Ω(k,m)/(k+1)` (`Px_def`),
> `Ω(k,m) = 4^k Γ(m/2+k+1) Γ(m+2k) / (Γ(m/2+1) Γ(m) Γ(k+2) Γ(2k+2))`,
> gives an exact representation for the function `H_N(h,|q|)` to all orders in `h` in the large `N`
> limit.

It was checked there through `h^24`. The Summary, on the resulting form of `Q_N`
(`QN_exact_largeN`): "It remains a challenge to prove this form rigorously."

## What is proved in Lean

All in `LGTLean/Examples/OneLink/`, namespace `LGT.OneLink`, without `sorry` and with the three
standard axioms only.

| Statement | Declaration |
|---|---|
| `A_N(κ)` (`ANqdet`), `B_N(r,q)` (`BNrs`), `H_N` (`Hfunct1`), `d(λ)` (`dim_l`), `Q_N` (`QSUN`), `Ω`, `P` (`Px_def`) | `detA`, `coeffB`, `seriesH`, `dimSym`, `coeffQ`, `omega`, `seriesP` |
| `A_N(q) = ∏_{i<N} i!/(i+q)!` (`ANq`) | `coeffA_eq` |
| `Q_N(r,q) = (r+qN)! A_N(q) B_N(r,q)` (`QSUN_small`), for every `r` | `coeffQ_eq` |
| Desnanot–Jacobi identity over a commutative ring; Toda equation for Hankel determinants of a derivation | `Matrix.det_mul_det_toBlocks₁₁`, `Matrix.hankelDet_toda` |
| `A_N(q) H_N = det[I_{q+i−j}]` | `toeplitz_eq` |
| Toda equation in `N`: `H_N θ²H_N − (θH_N)² = N/(N+q) · t · H_{N+1} H_{N−1}`, `t = (Nh/2)²`, `θ = t d/dt` | `seriesHt_toda` |
| The coefficients of `h²/4 − P(x)` solve the limiting recursion, second difference replaced by `∂²/∂N²` | `exists_limitSeries_rec` |
| Each coefficient of `log H_N` is, for large `N`, a rational function of `(N,q)` with leading part the coefficient of `h²/4 − P(x)` | `scales_logCoeff` |
| **For every `j`: `[h^j] N⁻² log H_N(h,q) → [h^j] (h²/4 − P(x))` when `N → ∞`, `q/N → x`, `0 ≤ x < 1`** | `tendsto_coeff_log_seriesH` |
| For every `x ≥ 0` the limit exists and is a rational function of `x`, equal to the coefficient of `h²/4 − P(x)` for `\|x\| < 1` | `exists_tendsto_coeff_log_seriesH` |
| The series in `x` defining `P` converges at each order in `h` for `\|x\| < 1` | `summable_seriesP` |

### The reading

* `log H_N` is the formal logarithm of a power series in `h`
  (`exp_logOf_seriesH`: its exponential is `H_N`).
* `Px_def` is a power series in `x`. At each order in `h` it converges for `|x| < 1`; its sum is
  `(polynomial)/(1+x)^r`, so it cannot be used as written for `x > 1`. There the statement proved
  has the rational function, its analytic continuation, in place of the series.
* `Hfunct_res` is not an identity at finite `N`. For instance the coefficient of `t²` in `log H_N`,
  `N ≥ 2`, is `−qN / (2 (N+q)² ((N+q)² − 1))`, against `−qN / (2 (N+q)⁴)` from the formula.
* `QN_exact_largeN` replaces `A_N(q)` by `N^{−qN} e^{N² f(x)}`, which by the source's own `ANq_as`
  holds up to `e^{O(N)}`. It is therefore a statement about `N⁻² log`, and is not formalized
  separately.

## The proof

1. By multilinearity in the rows, `A_N(q) H_N = det[I_{q+i−j}(t)]_{i,j<N}` with
   `I_ν = Σ_k t^k/(k!(k+ν)!)`. From `I_{ν+1} = I_ν'` and `I_{ν−1} = (ν+θ) I_ν`, row and column
   operations give `t^{N(N−1)/2} det[I_{q+i−j}] = det[θ^{i+j} I_q]`. The Desnanot–Jacobi identity for
   this Hankel determinant is the Toda equation.
2. Let `F_N = log H_N = Σ f_n(N,q) t^n` and `Δ²` the second difference in `N`. Then
   `(n+1)² f_{n+1} = N/(N+q) · [t^n] exp(Σ_j t^j Δ² f_j)`. By induction `f_n` is, for large `N`, a
   polynomial in `N` and the `1/(N+q+j)`, of degree `2−2n`. A difference lowers the degree by one and
   acts on the leading part as `∂_N`, by the Leibniz rule. So the leading parts `g_n` solve
   `(t∂_t)² G = N/(N+q) · t · exp(∂_N² G)`, and `N^{2n−2} f_n(N,q) → g_n(1,x)`.
3. Solution. With `T = t/N²`, let `K = O(T)` solve `T = K (1/(1+K) + x/(1−K))²`. Then
   `t∂_t ∂_N G = N x K/(1−K)` and `(t∂_t)² G = t (1−K)/((1−K)+x(1+K))` satisfy the equation (a
   rational identity in `K` and `x`).
4. Coefficients. `W = K/(1−K)` satisfies `∂_x W = −2wθW`, `∂_x w = −w(w+2θw)` with
   `w = (1+K)/((1−K)+x(1+K))`, hence
   `∂_x^m W = (−1)^m 2 ∏_{i=1}^{m−1}(2θ+i) [w^m θW]`. At `x = 0`, `w = (1−4T)^{−1/2}` and
   `W = (w−1)/2`, so all coefficients are products, and they are those of `Px_def`:
   `[T^{k+1} x^j] W = (−1)^j (2k+j+1) Ω(k,j+1)`.

## Numerical checks

`scripts/check_sun_one_link.py`, exact rational arithmetic, under a second:

* the partition sum, `BNrs` and `Σ_λ (d(λ)²/r!) ∏_□ (N+c)/(N+q+c)` agree for `N ≤ 3`, `q ≤ 2`,
  `r ≤ 4`, also for `r > N`. The third form is used only by the script and is not proved in Lean;
* the Toda recursion for `N ≤ 6`, `q ≤ 3`, through `t^7`;
* `Px_def` against the limiting recursion through `(h/2)^20`, modulo `x^40`;
* `N⁻² log H_N` against the limit for `x = 1/2, 1, 2`, `N = 20, 200, 2000`, through `(h/2)^16`: the
  difference decreases as `N⁻²`.

## Relation to the literature

A search in December 2026 did not find a proof of the convergence as `N → ∞`. The planar function
itself has been studied since by one of the authors: S. Voloshyn, arXiv:2609.31189 and
arXiv:2611.11670. The latter obtains it from the one-cut saddle point (a quartic for its
`h`-derivative) and gives the raising relation `R_n = x ∂_x³ R_{n−1} / (n(n+1)(2n+1))` for its
coefficients; it says that a comparison with all other complex-contour saddles "would be needed to
establish a global dominance statement". The closed form of the planar function is thus not new. The
proof that it is the limit of the finite-`N` coefficients appears to be. The search was not
exhaustive; results on monotone Hurwitz numbers (Goulden, Guay-Paquet, Novak) and on the dispersionless
Toda equation are the most likely places for an equivalent statement.

## Open

* A limit of the function `N⁻² log H_N(h, xN)` at fixed real `h`. It needs bounds on the
  coefficients uniform in `N`.
* The higher orders in `N⁻²`. The recursion of step 2 determines them.
* The large-`N` partition function of `SU(N)`, that is the sum over `q`, and its third-order
  transition (Section 3 of the source).
