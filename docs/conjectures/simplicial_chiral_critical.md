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
the evaluation of the integral over the eigenvalues by the minimum of `S_d`. Neither is proved here. The
order of the transition is not treated.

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

`scripts/check_simplicial_chiral.py`: direct minimization for `N = 5`, `d = 1.5, 3, 5, 8` and
`βd = 0.7, 0.9, 0.97, 1.03, 1.1, 1.5`. The phase is as stated in all 24 cases, and `J` agrees with the
formula within `10⁻⁵`.
