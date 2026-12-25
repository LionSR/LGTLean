# The critical coupling of the simplicial chiral models is `1/d`

Source: R. C. Brower, M. Campostrini, K. Orginos, P. Rossi, C.-I Tan, E. Vicari, *Critical behavior of
simplicial chiral models*, hep-th/9508015, Phys. Rev. D 53 (1996) 3230; also hep-th/9412182, and the review
P. Rossi, M. Campostrini, E. Vicari, hep-lat/9609003, Section "Simplicial chiral models".

**Status.** Proved in Lean at the level of the source's saddle-point equation: the weak-coupling phase
ends at `β d = 1` for every real `d > 0`.

## The claim

The principal chiral model on a simplex with `d` vertices, at large `N`. hep-th/9508015, Introduction:

> we set up a systematic numerical approach to the solutions which led us to a conjecture about the
> location of the critical surface as a function of `d`. […] we are confident that the critical surface is
> defined by `β_c = 1/d` for all `d`.

It is solved exactly for `0 ≤ d ≤ 4` and `d → ∞`. For `d > 4` the evidence is numerical: "within 1%
accuracy" in hep-th/9412182, "very high accuracy" in the review. A web search on 2026-12-25 found no
proof; it was not exhaustive.

## What is proved in Lean

`LGTLean/Examples/OneLink/SimplicialChiral.lean`, namespace `LGT.OneLink`. The equation is `simpl-SP` of
the review in the weak-coupling phase, `r = 0`, for `z_i = √x_i`, and `J = N⁻¹ Σ 1/z_i`.

| Statement | Declaration |
|---|---|
| **Every solution at finite `N` satisfies `1/(βd) = 2J − J² + N⁻² Σ 1/z_i²`** | `simplicial_identity` |
| In the limit, `1/(βd) = 1 − (1−J)²`, if `N⁻² Σ 1/z_i² → 0` | `simplicial_limit` |
| Hence `βd ≥ 1` in the weak-coupling phase, and `βd = 1` exactly where the constraint `J ≤ 1` is saturated | `simplicial_critical_iff` |

The source determines `β_c` in this way: "approaching from the weak coupling regime by enforcing the
equality". **Not proved:** the reduction of the matrix model to this equation, the existence of the
solutions, the condition `N⁻² Σ 1/z_i² → 0` (it holds if the `z_i` stay away from zero), and, where the
transition is of first order (`d > 4`), that the free energies of the two phases cross at this coupling
and not before.

**Proof.** Divide the equation by `z_i` and sum over `i`. Exchanging `i` and `j` turns the double sum into
`−(d/2) Σ_{i≠j} 1/(z_i z_j)`; the dependence of the kernel on `d` drops out. For `d = 2` the identity
gives `J = 1 − √(1 − 1/(2β))`, as does the known solution.

## Numerical check

`scripts/check_simplicial_chiral.py`: saddle points by Newton's method for `d = 2, …, 6, 10`, `N ≤ 20`.
