# The master field of the Gross–Witten–Wadia model

Source: K. Okuyama, *Wilson loops in unitary matrix models at finite N*, arXiv:1705.06542, Section "Master field of
GWW model" (TeX lines 687–711).

**Status.** The relation is proved in Lean with an error bound, for every unitary one-matrix model with a positive
weight and every `N`, for the average over the eigenvalues. It holds at order `N`; numerically it fails for
exponentially small quantities.

## The claim

> it is natural to conjecture that the `N×N` matrix `M_0^{-1}M_1` can be thought of as a "master field" of GWW model
> […] we have checked numerically that the expectation values of winding Wilson loops are also reproduced from the
> trace of master field in the large `N` limit `⟨Tr U^k⟩ = Tr (M_0^{-1}M_1)^k`, `(N ≫ 1)`.

## What is proved in Lean

`LGTLean/Examples/OneLink/MasterField.lean`. `μ` is a finite measure on the circle, positive on open sets;
no symmetry of the weight is assumed;
`(M_f)_{ij} = ∫ conj(z^i) f z^j dμ`; `X = M_1^{-1} M_z`, and its adjoint for the inner product of `L²(μ)` is `M_1^{-1} M_{z^{-1}}`.

| Statement | Declaration |
|---|---|
| `⟨Tr f(U)⟩ = Tr M_1^{-1} M_f` (`eq:exact-tr` of the source for `f = z^k`), from Andréief's identity | `traceAverage_eq`, `integral_det_mul_det` |
| **`\|⟨Tr U^k⟩ − Tr X^k\| ≤ k − 1`**, for every `N` and `μ` | `norm_traceAverage_pow_sub_le` |
| **For every word in `U`, `U†` and the same word in `X`, `X†` the traces differ by at most the length minus one** | `norm_traceAverage_sub_le` |
| `M_1^{-1} M_{z^{-e}}` is the adjoint of `M_1^{-1} M_{z^e}` for the inner product of `L²(μ)` | `compress_adjoint` |
| The planar limit for the weight `exp(x Re z)`, any sequence of couplings `x = x_N` | `tendsto_gww_master_field` |
| For the constant weight `X` is singular for every `N ≥ 1`, so inverse powers of `X` are not covered in general | `det_compress_haar` |

**Not formalized.** Weyl's integration formula, which identifies the average over the eigenvalues with the Haar
integral over `U(N)`; that the entries of `M_{z^k}` for the weight `exp(x Re z)` are Bessel functions.

The argument is of a standard kind for orthogonal polynomials on the circle; no search for the statement in that
literature was made.

## Numerical

`scripts/numerics/check_gww_master_field.py`.

* The bound cannot be improved much: for words of length at most 4 at `g = 3`, `N = 8`, the difference divided by the length
  minus one reaches 1.0000.
* In the ungapped phase `⟨Tr U^k⟩` and `Tr X^k`, `k ≥ 2`, are exponentially small with a ratio near `k`. So the relation is
  not one between leading terms there. Not proved.
* `Tr X^{-1}/N` does approach `⟨Tr U^{-1}⟩/N` for the Gross–Witten–Wadia weight in a separate computation (`N ≤ 32`, four
  couplings), with a difference that halves when `N` doubles. So inverse powers seem to work for this weight, although `det X`
  is exponentially small in the ungapped phase. Not proved.
