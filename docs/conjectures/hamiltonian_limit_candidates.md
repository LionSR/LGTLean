# Candidates: limits and levels of lattice Hamiltonians

Written 2026-12-25. Claims from the literature on Hamiltonian formulations and their digitization
that are stated without a proof, or with an incomplete one. The quotations were read in the TeX
sources. The search covered three web queries and the sources of about a dozen papers; it is
not exhaustive.

| Claim | Source | Status |
|---|---|---|
| The spectrum of the vertex discretization of the `SU(2)` Laplacian converges, by an operator `Δ_P` on `L²(SU(2))` that is "a well-defined map" | Jakobs et al., arXiv:2304.02322v2, App. `app:gapconvergence` | **The argument has a gap**: no such operator exists, `LGT.Digitization.stiffness_eq_zero`. Whether the eigenvalues of the finite matrix converge is a separate question, open here |
| "with sufficiently uniform partitionings the low lying eigenvalues of the discretised Laplace-Beltrami operator converge towards their continuum counterparts" | same, Conclusion; numerical | Open in Lean. Finite elements with a lumped mass matrix; to be compared with the literature on surface finite elements before any claim of novelty |
| The same for the interacting Hamiltonian ("In the future we will investigate the SU(2) discretisation proposed in this paper beyond the free theory") | same; numerical study in arXiv:2503.03397 | Open. The natural statement is the convergence of the min-max values for a product of meshes with a continuous potential |
| `ℤ_N` Hamiltonians converge to the `U(1)` Kogut–Susskind Hamiltonian as `N → ∞` | Folklore; no source with a precise statement was read | No proof was found by one web search. Simpler than the `SU(2)` mesh, and a test case for it |

Not taken: the convergence of electric cutoffs, which this library already has
(`Models/YangMills/CutoffSpectrum.lean`), and `SU(2)_k → SU(2)`, which is in the register on another
branch. No conjecture on monotonicity of the gap in the coupling was found.

## The gap in the argument

The source defines `∇_P f` from the values of `f` at the vertices of a triangulation and says:

> Finally, this implies that the discretised Laplace `Δ_P` defined as the operator associated with the
> symmetric form `τ(x,y) = ⟨∇_P x, ∇_P y⟩` is a well-defined map `Δ_P : W²₂(SU(2)) → L₂(SU(2))`.

The form is `τ(f, g) = ∑ S_pq f(p) g(q)`. If `⟨Δ_P f, g⟩ = τ(f, g)` for smooth `g`, take bump functions
`g` that shrink to a vertex `q`: the left side tends to zero since `Δ_P f` is integrable, and the
right side is `∑_p S_pq f(p)`. So `S = 0`. For a triangulation `S_pp ≠ 0`, since the hat function of `p`
is not constant. The step that fails before it is the extension of `∇_P` to `W¹₂`: point values are
not controlled by that norm in three dimensions.

The subsequent sections of the Appendix (pointwise convergence, finite order, `L₂` with decay) use
`Δ_P`, so they do not prove the convergence of the spectrum. The source also says there that
convergence in norm resolvent sense on all of `L₂` is "highly improbable"; without the operator the
question has no meaning as stated. Version 2 is the latest on arXiv, and no correction was found.

**What this leaves open.** The finite matrix `-v_p⁻¹ S_pq` and its eigenvalues are well defined, and the
numerical evidence of the source is untouched.

## Numerical test

Finite elements on the convex hull of the points, barycentric masses, `H = -Δ + λ (2 - 2 x₀)`, the
lowest eight eigenvalues against the exact ones (Gegenbauer basis). Largest error:

| Points | `N` | `λ = 0` | `λ = 2` |
|---|---|---|---|
| Linear, `m = 4, 6, 8, 10` | 192, 608, 1408, 2720 | 0.710, 0.418, 0.227, 0.147 | 0.858, 0.483, 0.269, 0.173 |
| Genz, `m = 4, 6, 8, 10` | 192, 608, 1408, 2720 | 0.944, 0.575, 0.372, 0.291 | 1.106, 0.586, 0.406, 0.286 |

For the Linear points this is consistent with `N^(-2/3)`, also with the potential; for the Genz points
it is slower. This supports the claim of convergence and proves nothing.
