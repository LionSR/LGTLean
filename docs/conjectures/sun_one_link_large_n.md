# The `SU(N)` one-link integral at large `N`

Source: O. Borisenko, V. Chelnokov, S. Voloshyn, *The large N limit of SU(N) integrals in lattice
models*, arXiv:2008.00773, Section 3, Appendix and Summary.

**Status.** The conjecture `Hfunct_res` is proved in Lean in two readings: every coefficient of the
expansion in `h` converges, and the function converges at fixed real `h` with
`h² < (1 − x^{1/3})³`. For every real `h` and `x > 0` the limit exists and is explicit. The large-`N`
free energy of the `SU(N)` integral, defined with the Haar measure, is the supremum over the charge;
its critical line is the source's, and the transition is of third order. The statement that
`Re A = Re B` is the only case of equal limits for `SU(N)` and `U(N)` is false.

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

### At a fixed real coupling

| Statement | Declaration |
|---|---|
| `v_n (n+q+β_n+β_{n−1}) = n` and `t(1−v_n)(1−v_{n+1}) = β_n(β_n+q)`, where `v_n = n/(n+q)·H_{n+1}H_{n−1}/H_n²`, `β_n = θ log(H_{n+1}/H_n)`, `q ≥ 1` | `vSeries_mul`, `one_sub_vSeries_mul` |
| The series converge for all real `h`; `β_n ≥ 0`, `0 ≤ v_n < 1` | `evalR_seriesH`, `realBeta_nonneg`, `realV_lt_one` |
| **Every real `h`, `q/N → x > 0`: `N⁻² log H_N → Φ(h,x)`**, `h²/4 = K(1/(1+K) + x/(1−K))²`, `0 ≤ K < 1`, `Φ = ½[(1+2x)log(1−K) + (x²+2x)log(1+K) − (1+x)² log(((1−K)+x(1+K))/(1+x))] + K/(1+K)² + 2xK/(1−K) − xK/(1+K)` | `exists_tendsto_log_seriesH`, `tendsto_log_realH`, `limitF` |
| **`N⁻² log H_N → h²/4 − P(x)` if `0 < x < 1`, `h² < (1 − x^{1/3})³`** | `tendsto_log_seriesH_rpow` |
| `N^{−2} log(N^{qN} A_N(q)) → f(x)` (`ANq_as`, with error `o(N²)` in the exponent) | `tendsto_log_coeffA` |

### The `SU(N)` integral

`Z_{SU(N)}` and `Z_{U(N)}` are the integrals over the Haar measure; the first table identifies them
with the source's series `SUN_integral_1` (`sunSeries`) and its term of charge zero (`unValue`), for
which the second table is stated.

| Statement | Declaration |
|---|---|
| `∫_{SU(N)} (Tr U)^{r+qN} conj(Tr U)^r dU = Q_N(r,q)` (`Q_def_app`), and zero for exponents that differ modulo `N` | `integral_trace_pow`, `integral_trace_pow_eq_zero` |
| **`∫_{SU(N)} exp[(Nh/2)(e^μ Tr U + e^{−μ} Tr U†)] dU` is the series `SUN_integral_1`**, `N ≥ 1`, all real `h`, `μ` | `integral_exp_eq_sunSeries` |
| The same integral over `U(N)` is the term of charge zero | `integral_exp_eq_unValue` |
| With sources `A = e^μ C`, `B = e^{−μ} C^{−1}`, `det C > 0`, any complex matrix `C`: over `SU(N)` the series at `μ + N^{−1} log det C`, over `U(N)` independent of `C` and `μ` | `integral_exp_source_eq_sunSeries`, `integral_exp_source_eq_unValue` |
| Limits of `N⁻² log` of the Haar integrals | `tendsto_log_integral_SU`, `tendsto_log_integral_U` |
| Gross–Witten–Wadia: over `U(N)` the limit is `h²/4` for `0 < h < 1` and `h − ½ log h − ¾` for `h ≥ 1` | `tendsto_log_integral_U_of_lt`, `tendsto_log_integral_U_of_ge` |

| Statement | Declaration |
|---|---|
| `T_N(q) T_N(q+2) ≤ T_N(q+1)²` for `T_N(q) = (Nh/2)^{qN} A_N(q) H_N(h,q)` | `chargeTerm_logConcave` |
| **`h > 0`, any real `μ`: `N⁻² log Z_{SU(N)} → sup_{x>0} (\|μ\|x + x log(h/2) + f(x) + Φ(h,x))`** (`Fren_sun2`) | `tendsto_log_sunSeries` |
| `N⁻² log Z_{U(N)}` converges to the same supremum at `μ = 0` | `tendsto_log_unValue` |
| `Z_{SU(N)}/Z_{U(N)} → 1` if `h e^{1+\|μ\|} < 2` | `tendsto_sunSeries_div` |
| At `μ = 0` the limits for `SU(N)` and `U(N)` agree for every `h ≥ 0` | `tendsto_log_sunSeries_sub_of_zero` |
| The same for `A = diag(2, ½, 2, ½, …)`, `B = A⁻¹` | `tendsto_log_sunSeriesDiag_alt` |

### The critical line and the order of the transition

`F(h,μ)` is the supremum above, `ψ(x) = x log(h/2) + f(x) + Φ(h,x)`, and
`μ_c(h) = log((1+√(1−h²))/h) − √(1−h²)` for `0 < h < 1`, `μ_c = 0` for `h ≥ 1`.

| Statement | Declaration |
|---|---|
| `ψ'' = log(x(1+K)/((1−K)+x(1+K))) < 0`, `ψ'(x) → −μ_c(h)` as `x → 0` | `hasDerivAt_slopeF`, `curvF_neg`, `tendsto_slopeF` |
| **`F(h,μ) = F(h,0)` if and only if `\|μ\| ≤ μ_c(h)`** (`critical_line`) | `freeEnergy_eq_iff` |
| For `\|μ\| > μ_c` the supremum is attained, at the one `x₀ > 0` with `ψ'(x₀) = −\|μ\|` | `exists_slopeF_eq`, `freeEnergy_eq_of_slope` |
| For `0 < h < 1`, `μ > 0`: `∂_μ F` is the charge density `x₀` (zero up to `μ_c`), `∂_μ² F` exists and is continuous, also at `μ_c` | `hasDerivAt_freeEnergy`, `hasDerivAt_chargeDensity`, `continuousAt_susceptibility` |
| **The difference quotient of `∂_μ² F` at `μ_c` is zero on the left and tends to `+∞` on the right**: the transition is of third order | `third_left`, `tendsto_third_right` |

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

### The proof at a fixed real coupling

1. The Toda equation says `θβ_n = t(v_{n+1} − v_n)` and `θv_n = v_n(β_n − β_{n−1})`. Differentiating
   the second recurrence of the table at `n` gives `t[(1−v_{n+1})X_n − (1−v_n)X_{n+1}] = 0`,
   `X_n = v_n(n+q+β_n+β_{n−1}) − n`, so both recurrences follow by induction on `n` from the Bessel
   equation at `n = 0`.
2. `β_n` vanishes at `t = 0` and has a positive derivative at each of its zeros. Hence `β_n ≥ 0`,
   and then `v_n < 1`.
3. The recurrences are monotone. The largest limit point `c` of `β_n/n` satisfies
   `c(c+x) ≤ (h²/4) g(x+2c)²`, `g(σ) = σ/(1+σ)`, the smallest one the reverse inequality, and
   `c(c+x)/g(x+2c)²` is strictly increasing. So `β_n/n` and `v_n` converge.
4. `(θ log H_n)' = v_n ∈ [0,1)` and `(log H_n)' = t⁻¹ θ log H_n ∈ [0,1]` are integrated in `K` by
   dominated convergence.
5. The double series of `h²/4 − P(x)` converges absolutely if `h² < (1−x^{1/3})³`; the polynomial
   relations of its generating functions identify its sum with `Φ`.
6. For the free energy, charges `q ≥ e^{1+|μ|}hN` are negligible, charges of order `N` are covered by
   4, and charges `o(N)` by `log T_N(0) ≤ 2 log T_N(p) − log T_N(2p)`.

### The proof for the Haar measure and the transition

1. `(Tr U)^k = Σ_λ d_λ χ_λ(U)`, by the decomposition of `(ℂ^N)^{⊗k}` under `S_k`. The average
   `∫ U^{⊗k} X U^{⊗k†} dU` commutes with the commutant of `S_k`, which acts irreducibly on the
   multiplicity space of `λ`; Schur's lemma gives the orthogonality of the `χ_λ`, `λ ⊢ k`. Degrees `r`
   and `r + qN` are compared by `χ_{λ+q^N}(M) = (det M)^q χ_λ(M)`, from the Weyl character formula.
2. `C^{⊗k}` commutes with that average and with the projections, so `C` and `C^{−1}` cancel for
   characters of equal degree. For non-unitary `C` the determinant rule follows from the diagonal case
   by Schur's triangular form and continuity.
3. The exponential series are integrated term by term, and the center removes exponents that differ
   modulo `N`.
4. `ψ` is strictly concave, so the maximizer leaves `x = 0` when `|μ|` exceeds `−ψ'(0+)`. By the
   inverse function theorem `x₀' = −1/ψ''(x₀)`, which tends to zero as `x₀ → 0` like
   `1/|log x₀|`, slower than `μ − μ_c`.

## The conjecture on `Re A = Re B`

The source: "Probably, there is only one such case when integrals are equal for all values of `h`,
namely `Re A = Re B`" (Introduction); "we *conjecture* that this limit differs for two groups unless
`Re A = Re B`" (Summary).

All of the following is proved in Lean for the Haar integrals.

* **`Re A = Re B` is not necessary.** For `A = diag(2, ½, 2, ½, …)`, `B = A^{−1}` and even `N` the two
  limits agree for every `h > 0` (`tendsto_log_integral_alt_SU`, `tendsto_log_integral_alt_U`), while
  every diagonal entry of `Re A` differs from that of `Re B` (`re_altMatrix_ne`). Already at finite `N`
  sources `C`, `C^{−1}` with `det C = 1` drop out of the `SU(N)` integral
  (`integral_exp_source_eq_sunSeries_of_det`).
* **`Re A = Re B` is not sufficient if complex sources are allowed.** For `A = i e^μ`, `B = −i e^{−μ}`
  both real parts vanish. Along `N ≡ 0 mod 4` the limits are `F(h,μ)` and `F(h,0)`
  (`tendsto_log_integral_I_SU`, `tendsto_log_integral_I_U`), which differ for `h ≥ 1`, `μ ≠ 0`
  (`freeEnergy_lt_of_one_le`).
* **The condition for these sources is `det A = det B`.** For `A = e^μ C`, `B = e^{−μ} C^{−1}`,
  `det C > 0` and `ν = μ + N^{−1} log det C` independent of `N`, the limits are `F(h,ν)` and `F(h,0)`
  (`tendsto_log_integral_source_SU`, `tendsto_log_integral_source_U`). They agree for all `h > 0` if
  and only if `ν = 0`, and for `ν ≠ 0` they differ at every `h ≥ 1` (`forall_freeEnergy_eq_iff`,
  `freeEnergy_lt_of_one_le`). Sources with `AB` not a multiple of the identity are not treated.

## Numerical checks

`scripts/numerics/check_sun_one_link.py`, exact rational arithmetic, under a second:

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

* `P(x)` at fixed `h` beyond `h² < (1 − x^{1/3})³`; the limit there is `Φ`, but the domain of convergence
  of the series was not determined.
* The higher orders in `N⁻²`, and the error `e^{O(N)}` in `ANq_as`.
