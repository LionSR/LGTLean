# The `1/d` coefficients of the simplicial chiral models at criticality are integers

Source: P. Rossi, M. Campostrini, E. Vicari, hep-lat/9609003, Section "The large-`N` criticality of
simplicial models", after `β_c d = 1`; first in R. C. Brower et al., hep-th/9508015, Section "Simplicial
models at criticality".

**Status.** Proved in Lean to all orders, for the solutions of the source's critical integral equation
whose support shrinks as `d → ∞`. Such solutions are proved to exist for `d ≥ 400000²`.

## The claim

> The combinations `(a_c+b_c)/2` and `a_cb_c` admit a `1/d` expansion, and the coefficients of the
> expansion are found numerically to be integer numbers up to order `d^{-8}`.

Here `[a_c, b_c]` is the support of the large-`N` eigenvalue density at `β = 1/d`. Two web searches on
2026-12-25 found no proof; they were not exhaustive.

## What is proved in Lean

`LGT.OneLink.IsCriticalDensity d a b ρ` is the source's equation (`s4e12a`) at `β = 1/d`, with the
normalization (`s4e4`) and the constraint `∫ ρ(z)/z = 1` (`s4e5`), for `0 < a < b` and `ρ ≥ 0` continuous.

| Statement | Declaration | File in `Examples/OneLink/` |
|---|---|---|
| **There are integer sequences `C`, `D` with `(a+b)/2 = Σ C_n d^{-n}` and `ab = Σ D_n d^{-n}` as asymptotic expansions to every order**, for `d → ∞`, `b − a → 0`, uniformly in the solution | `exists_integer_expansion` | `SimplicialExpansion.lean` |
| **Any real coefficients of such expansions are integers** | `integer_of_expansion` | `SimplicialExpansion.lean` |
| `D_n` is congruent modulo 16 to the coefficient of `((a+b)/2)²` | `exists_integer_expansion` | `SimplicialExpansion.lean` |
| **A critical density exists for every `d ≥ 400000²`**, with `b − a ≤ 32/√d` | `exists_isCriticalDensity_of_le` | `SimplicialExistence.lean` |

**Not proved.** Existence for `4 < d < 400000²`; uniqueness of the critical density; convergence of the
series; that the density is the limit of the finite-`N` minimizers of `simplicial_chiral_critical.md`; the
derivation of (`s4e12a`) from the principal-value equation (`s4e3`), which is the source's.

## An error in the printed coefficients

hep-th/9508015 prints, from fits, `1, 2, 2, 0, −6, −20, −48, −92, −118, −42` for `(a+b)/2` and
`1, −12, 40, −8, −40, −128, −328, −694, −1112` for `ab`, and calls only the last one of each uncertain. The
exact recursion gives

* `(a+b)/2`: `1, 2, 2, 0, −6, −20, −48, −92, −118, 72, 1292, 6452, 25136, 87048, …`
* `ab`: `1, −12, 40, −8, −40, −128, −328, −696, −1112, −504, 6032, 36984, …`

So `−694` should be `−696`, and the uncertain `−42` is `72`. That `−694` is incompatible with the source's
own coefficients of `(a+b)/2` follows from the congruence modulo 16 (`coeff_seven_ne`, in Lean). The values
themselves are computed in exact arithmetic by the script, not in Lean.

## The proof

Let `g = 1/d`, `c = (a+b)/2`, `(b−a)²/64 = q = g p`, `u = (z−c)/2`, and `ν_n` the moments of `u`.

1. The equation says that `ρ` is the semicircle law of `[a,b]` times
   `p [2 − (1−2g) ∫ρ(u') K(u,u')]`, `K = ((c+u+u') √((c+u')² − 4q))⁻¹`.
2. The moments of the semicircle law in `u` are the Catalan numbers times `q^k`. `K` has integer
   coefficients in `u, u', q, c⁻¹`: with `y = q/(c+u')²`, `√(1−4y) = 1 − 2T` and `T = y + T²`.
3. So `ν_n` for `n ≥ 1`, `c⁻¹ − 1` (from `∫ρ/z = 1`) and `p` (from `ν_0 = 1`) are integer expressions
   which gain one order in `g`, and one divides only by functions tending to 1. Induction on the order.

Existence: a contraction for the density relative to the semicircle law and the width.

## Check

`scripts/numerics/check_simplicial_expansion.py`: the recursion over the integers, and the integral equation solved
at `d = 200` by quadrature, where the two agree to `10⁻⁸`.
