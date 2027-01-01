# The leading term of the `SU(N)` Weingarten function

Source: O. Borisenko, S. Voloshyn, V. Chelnokov, *SU(N) polynomial integrals and some applications*,
arXiv:1812.06069, Rep. Math. Phys. 85 (2020) 129, end of Section 2.

**Status.** The printed formula is refuted in Lean for every `q ≥ 2`, proved for `q ≤ 1`, and the
correct leading term is proved for all fixed `r` and `q`.

## The claim

For `s − r = Nq` the integrals over `SU(N)` of `r` matrix elements of `U` and `s` of its conjugate are
expressed there by (`Wgn_SUN`)

`Wg^{N,q}(σ) = 1/(r!(r+Nq)!) Σ_{λ ⊢ r} d(λ) d(λ+q^N)/s_λ(1^N) χ_λ(σ)`, `σ ∈ S_r`.

> We finish this section with a conjecture about large-`N` asymptotic behaviour of the `SU(N)`
> Weingarten function. […] If we suppose that, similar to `U(N)` group, the leading contribution to
> the large-`N` expansion comes from the identity permutation `σ(k)=k` we obtain
> `Wg^{N,q}(σ) = 1/(N^r (N!)^q) (∏_k δ_{σ(k),k} + O(N^{−1}))` (`WgSUN_asymp`).

* It is stated as a conjecture, for `r` and `q` fixed, without a restriction on `q ≥ 0`; `N → ∞`.
* It rests on `Q_N(r, r+Nq) = (r+Nq)!/(N!)^q · (1 + O(N^{−1}))` (`Wgn_sum_asymp`), which has the same
  error: at `r = 0` the left side is `d(q^N) = (Nq)! ∏_{j<q} j!/(N+j)!`. So it is not a misprint in one
  formula.
* The relation `Wgn_relation` of the same section already contains the correct prefactor
  `∏_{k<N} k!/(k+q)!`; only its asymptotics are wrong.

**Corrections.** Checked on 2026-12-25: arXiv has one version, and a web search showed no erratum.
arXiv:2008.00773, by the same authors, uses the correct `A_N(q)` for the integrals of traces but
does not return to this formula. Among the citing papers found, the TeX sources of
arXiv:2005.11073, 2410.02328, 2508.09891 and 2509.20213 were searched, and none corrects it. The text
of the journal version was not available and was not compared.

## What is proved in Lean

`LGTLean/Examples/OneLink/Weingarten.lean`, namespace `LGT.OneLink`.

| Statement | Declaration |
|---|---|
| `Wg^{N,q}(σ)` (`Wgn_SUN`) | `weingartenSU` |
| `A_N(q) = ∏_{k<N} k!/(k+q)! = ∏_{j<q} j!/(N+j)!` | `coeffA_eq`, `coeffA_eq_prod` |
| **`Wg^{N,q}(σ) = N^{−r} ∏_{j<q} (j!/(N+j)!) (δ_{σ,1} + O(1/N))`**, all fixed `r`, `q`, `σ` | `weingartenSU_asymptotics` |
| **For `q ≥ 2` and every `r`: `N^r (N!)^q Wg^{N,q}(1) → 0`**; the printed formula gives `1` | `tendsto_weingartenSU_one` |
| The printed formula holds for all `σ ∈ S_r` if and only if `q ≤ 1` | `weingartenSU_printed_iff` |

For `q = 2` the prefactor is `1/(N!(N+1)!)`, smaller than the printed one by the factor `1/(N+1)`.

The function is defined by the source's formula. That it gives the integrals of matrix elements is
the source's result and is not formalized; the integrals of traces are, in `integral_trace_pow`.

## The proof

For `N ≥ r` the dimension formulas give
`N^r Wg^{N,q}(σ) = A_N(q) Σ_λ (d(λ)/r!) χ_λ(σ) ∏_{i≤r} N^{λ_i} (q+N−i)!/(λ_i+q+N−i)!`. Each factor of
the product is `1 + O(1/N)`, and `Σ_λ d(λ) χ_λ(σ) = r! δ_{σ,1}`.

## Numerical check

`scripts/numerics/check_weingarten_su.py`, exact arithmetic from the definition for `r ≤ 2`, `q ≤ 3`, `N ≤ 16`.
