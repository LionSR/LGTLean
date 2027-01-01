# The critical coupling of the simplicial chiral models is `1/d`

Source: R. C. Brower, M. Campostrini, K. Orginos, P. Rossi, C.-I Tan, E. Vicari, *Critical behavior of
simplicial chiral models*, hep-th/9508015, Phys. Rev. D 53 (1996) 3230; also hep-th/9412182, and the review
P. Rossi, M. Campostrini, E. Vicari, hep-lat/9609003, Section "Simplicial chiral models".

**Status.** Proved in Lean for the source's effective action, for every number `N ≥ 1` of eigenvalues and
all real `β, d > 0`: its minimizers change from the strong- to the weak-coupling phase exactly at
`β d = 1`, whatever the order of the transition.

## The claim

The principal chiral model on a simplex with `d` vertices, at large `N`. hep-th/9508015, Introduction:

> we set up a systematic numerical approach to the solutions which led us to a conjecture about the
> location of the critical surface as a function of `d`. […] we are confident that the critical surface is
> defined by `β_c = 1/d` for all `d`.

It is solved exactly for `0 ≤ d ≤ 4` and `d → ∞`. For `d > 4`, where the source finds a transition of
first order, the evidence is numerical: "within 1% accuracy" for all integer `d` in hep-th/9412182, "very
high accuracy" in the review. Web searches on 2026-12-25 found no proof; they were not exhaustive.

## What is proved in Lean

`LGTLean/Examples/OneLink/SimplicialAction.lean`, namespace `LGT.OneLink`. The action is (`seff`, `fxi`)

`S_d(x) = (N/4β) Σ x_i − N² d F(x) − Σ_{i≠j} log|x_i − x_j| + N² β d`, `x_i ≥ 0` distinct,

`F(x) = N⁻¹ Σ √(r+x_i) − (1/2N²) Σ_{i,j} log((√(r+x_i)+√(r+x_j))/2) − r/4 − 3/4`,

the double sum with `i = j`, as in the source. `J = N⁻¹ Σ 1/√x_i`. In the weak phase `J ≤ 1` and
`r = 0`; in the strong phase `r > 0` solves `N⁻¹ Σ 1/√(r+x_i) = 1`.

| Statement | Declaration |
|---|---|
| Every `x` is in exactly one phase, and `r` is unique | `isWeak_or_isStrong`, `IsWeak.not_isStrong`, `scR_eq` |
| `S_d` has a minimizer | `exists_isMinimizer` |
| **`βd > 1`: every minimizer is in the weak phase, with `J = 1 − √(1 − 1/(βd))`** | `IsMinimizer.isWeak` |
| **`βd < 1`: every minimizer is in the strong phase** | `IsMinimizer.isStrong` |
| `βd = 1`: the constraint is saturated at every minimizer | `IsMinimizer.saturated` |
| A minimizer is in the weak phase with `J < 1` if and only if `βd > 1` | `IsMinimizer.weak_iff` |

These statements compare the two phases at the global minimum, so they contain the crossing of the free
energies at a transition of first order.

**Assumed.** What the source assumes to obtain `S_d`: the large-`N` form `F` of the one-link integral, and
the evaluation of the integral over the eigenvalues by the minimum of `S_d`. Neither is proved here.

## The order of the transition

The source finds a transition of third order for `0 < d < 4` and of first order for `d > 4`, there with
`r_c = a_c² ≠ 0` approached from strong coupling and the discontinuity `d a_c²/(4(d−1))` of the internal
energy (hep-lat/9609003; for `d > 4` numerically).

In Lean, `LGTLean/Examples/OneLink/SimplicialOrder.lean`, for every `N ≥ 1` and `d > 0`:

| Statement | Declaration |
|---|---|
| **At `βd = 1` the phases coexist**: a strong-coupling minimizer `x` with an eigenvalue zero and `r > 0`, all `x + t`, `0 ≤ t ≤ r`, minimizers, `x + r` in the weak phase | `exists_coexistence` |
| The minimum of `S_d` is not differentiable in `β` at `1/d` | `not_differentiableAt_scMin` |
| Its left derivative exceeds the right one by at least `N² r d²/4`; for the internal energy this is `d r/(4(d−1))`, the source's value | `jump_ge` |
| **For `0 < d ≤ 4` every minimizer at `βd = 1` has `min x_i + r ≤ 1/N`** | `IsMinimizer.critical_le` |

So with `S_d` at finite `N` the transition is always of first order, and the order at `N → ∞` is decided by
the limit of `r`. For `d ≤ 4` it is zero, at the rate `1/N` at least.

**For every `d > 4` it is not zero**: `LGTLean/Examples/OneLink/SimplicialGap.lean`.

| Statement | Declaration |
|---|---|
| **For `d > 4` there is `c > 0` with `min x_i + r ≥ c` at every minimizer at `βd = 1`, for every `N`** | `exists_critical_ge` |
| **For `d > 4` no limit of `min S_d / N²` as `N → ∞`, along any subsequence, is differentiable in `β` at `1/d`** | `not_differentiableAt_limit_of_four_lt` |

**The limit exists**, `LGTLean/Examples/OneLink/SimplicialLimit.lean`:

| Statement | Declaration |
|---|---|
| `min S_d / N²` converges as `N → ∞`, for all `β, d > 0` | `exists_tendsto_scMin`, `scFree` |
| **For every `d > 4` the limit is not differentiable in `β` at `1/d`** | `simplicial_first_order` |

With explicit constants for large `d`, `SimplicialFirstOrder.lean`:

| Statement | Declaration |
|---|---|
| For `N ≥ 1`, `0 < s < 1`: `min x_i + r ≥ s² − 320(1+s)/(d(1−s))` | `IsMinimizer.critical_ge` |
| For `d ≥ 4000`: `min x_i + r ≥ 1/100`, for every `N` | `IsMinimizer.critical_ge_of_le` |

So for the source's effective action the transition is of first order at `N = ∞` for all `d > 4`, and
`r → 0` for `d ≤ 4`: the critical value `d = 4` of the source is proved in this sense.

**Not proved.** (a) A formula for the limit. (b) That the minimizers at `βd = 1` are unique up to
translation, which would turn the bound of `jump_ge` into an equality. (c) That the transition for `d < 4`
is of third order. (d) A useful value of `c` near `d = 4`: the constant of the proof is far too small.

**Proof of the bound.** At `βd = 1` the minimizer `w = x + r` has `J = 1`. For `z_i = √w_i` and the smallest
`z_k`, with `τ_j = z_k/z_j`, moving all eigenvalues but `w_k` gives
`d/2 ≤ N⁻¹ Σ_{j≠k} z_j⁻² [(d−4) − dτ_j]/(1−τ_j²) + d/(2N w_k)`. For `d ≤ 4` the sum is not positive.

**Proof for all `d > 4`.** Let `z_k² = w_k = x_k + r`. The equation of the critical point, tested with `ψ(w)/w`, becomes
a sum over pairs with weights `1/(w_k w_j)`. The terms with `ψ` itself cancel, by the same equation with `ψ = 1`,
and for decreasing `ψ`

`((d−4)/4) Σ |ψ_k − ψ_j| ≤ Σ |ψ_k − ψ_j| [ (d/2) z_</(z_k+z_j) + 2 w_</|w_k−w_j| ]`,

`z_<`, `w_<` the smaller ones; the self-interaction has the right sign by Chebyshev's inequality. Also
`N⁻¹ Σ 1/w_k ≤ d/(d−4)`. With `ψ = −log w` the weight `N⁻¹ Σ_{w_k<s} 1/w_k` is at most `C/log(1/s)`. With cut-off
functions the weight below `s(1+2^{−m})/2` is at most `4^{−m}` times a constant, for `s` small, so that no eigenvalue
lies below `s/2`. The constants depend on `d` only.

**Proof of the convergence.** Remove one of the `N+1` eigenvalues of a minimizer and average over the choice. At fixed
`x` the derivative of `W(x+ρ) − ρ/4` in `ρ` is `−(1−J)²/4`, and `J ≤ 1 + 1/N` after the removal, so the change of `r` costs `O(1)`.
Hence `(N+1) min S_N ≤ (N−1) min S_{N+1} + C(N+1)`, and `min S_N/(N(N−1)) − C/(N−1)` is monotone and bounded.

**Proof of the explicit bound.** At the same minimizer the condition on each eigenvalue is an equality, since the
conditions are inequalities whose sum vanishes. By convexity it gives
`(4/N) Σ_{j≠k} 1/(w_j − w_k) ≥ d (1−z_k)/(2(1+z_k))`. Summed over a cluster of small eigenvalues with a cut-off
function, the repulsion inside the cluster cancels. For the fraction `n_m` of eigenvalues below
`L + a 2^{−m}`, with `d a` large, this gives `n_{m+1} ≤ n_m/4`. So `n_m ≤ 4^{−m}`, and there is no
eigenvalue below `L`.

## The proof

Translate all `x_i` by the same `t`. The differences do not change, and `F(x+t, r) = F(x, r+t) + t/4`.

1. In the strong phase `r(x+t) = r(x) − t` for `0 ≤ t ≤ r(x)`. So `F(x+t) = F(x) + t/4` and
   `S_d(x+t) − S_d(x) = (N² t/4)(1/β − d)`. For `βd > 1` this is negative.
2. In the weak phase `d/dt S_d(x+t) = (N²/4)(1/β − d(1 − (1−J)²))` at `t = 0`. All `x_i > 0`, so `t` can have
   both signs, and at a minimizer with `J < 1` the derivative vanishes. That excludes `βd ≤ 1`.
3. In the weak phase with `J = 1`, a translation by `t > 0` excludes `βd > 1`. A translation by
   `−min x_i < 0` leads to the strong phase and excludes `βd < 1` as in 1.
4. Existence: `F(x) ≤ N⁻¹ Σ √x_i + 1/4` and `log|x_i − x_j| ≤ 2(√x_i + √x_j)`. So a sublevel set of `S_d` is
   bounded and its points have a minimal distance between eigenvalues, and `S_d` is continuous on it.

## Numerical check

`scripts/numerics/check_simplicial_chiral.py`: direct minimization for `N = 5`, `d = 1.5, 3, 5, 8` and
`βd = 0.7, 0.9, 0.97, 1.03, 1.1, 1.5`. The phase is as stated in all 24 cases, and `J` agrees with the
formula within `10⁻⁵`.
`scripts/numerics/check_simplicial_order.py`: the critical solutions by Newton's method for `N ≤ 160`.
