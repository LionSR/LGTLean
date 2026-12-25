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
| `ℤ_N` Hamiltonians converge to the `U(1)` Kogut–Susskind Hamiltonian as `N → ∞` | Folklore; no source with a precise statement was read | **Proved in Lean** on a fixed finite lattice for every min-max level, with plaquette terms and Gauss's law, without a rate: `LGT.Digitization.tendsto_gridLevel_plaquette`. No earlier proof was found by one web search |

Not taken: the convergence of electric cutoffs, which this library already has
(`Models/YangMills/CutoffSpectrum.lean`), and `SU(2)_k → SU(2)`, which is in the register on another
branch. No conjecture on monotonicity of the gap in the coupling was found.

## `ℤ_N → U(1)`

`H_N = (a N² / 2) ∑_l (2 - P_l - P_lᴴ) + S` on `(ℤ_N)^L` and `H = -(a / 2) ∑_l ∂_l² + S` on the torus, with
angles in units of `2 π`, the same continuous gauge-invariant potential `S ≥ 0`, `a > 0`, and Gauss's
law at the vertices of any set `W`. Every min-max level of `H_N` converges to that of `H`
(`LGT.Digitization.tendsto_gridLevel`, `Models/Digitization/TorusLevels.lean`); with plaquette terms
this is `tendsto_gridLevel_plaquette`, and without Gauss's law `tendsto_gridLevel_empty`. The lattice
is fixed and there is no rate. The one hypothesis on the lattice is a nonzero integer combination of
links without boundary in `W`; a plaquette is one.

* Upper bound: `C¹` functions are sampled at the grid points, and the forms converge.
* Lower bound: a function on the grid is replaced by the average of its step function over small
  random shifts and over the gauge group. The derivatives of the average are averages of the
  difference quotients, so by Jensen's inequality the electric energy does not grow; the error in
  norm is `O(1 / N)` times the square root of the electric energy.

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

## What `SU(2)` would need

Not done in Lean. The abstract part is available: `LGT.Digitization.tendsto_minMax` reduces the
convergence of every level to sampling and interpolation maps with stated estimates. The proof for
`ℤ_N` does not carry over, since it uses that the grid is a subgroup of the torus with spacing `1 / N`,
and `SU(2)` has no such finite subgroups: the cyclic and binary dihedral ones lie in the normalizer
of a maximal torus, and the others are three up to conjugation, so none is `ε`-dense for small `ε`.

For a mesh with piecewise linear functions `h_p` (nonnegative, of sum one, `h_p(q) = δ_pq`) and masses
`v_p = ∫ h_p`, the interpolation `∑ u_p h_p` has norm at most the lumped norm, by convexity. Two
estimates remain, both consequences of shape regularity:

1. the lumped norm exceeds the norm of the interpolation by at most `C h²` times its Dirichlet form;
2. for smooth functions the gradient of the interpolation converges in `L²`.

They have not been formalized for any family of meshes of `SU(2)`. An explicit candidate is the grid on
the boundary of the cube `[-1,1]⁴`, projected to the sphere; its verification needs charts, the Haar
measure in them, and the passage from Lipschitz to `C¹` functions. A theorem with 1 and 2 as
hypotheses and no example would not settle the claim and is not stated in the library.

## The limit of continuous time of the transfer matrix

Checked 2026-12-25 with three web queries and the TeX sources of the papers below. On a fixed finite
spatial lattice let `F_τ = e^{-τV/2} C_{c/τ} e^{-τV/2}`, with `C_β` the convolution on every link by the
normalized temporal Wilson weight `exp(β Re tr U / N)`. The claim is that `-(1/τ) log λ_k(F_τ)` tends
to the `k`-th level of the Kogut–Susskind Hamiltonian as `τ → 0`.

* **`SU(2)`: a proof is available in a preprint.** A. Mihajlovic, arXiv:2611.11534v1, Theorem
  `ham:time_continuum`, equation `ham:energies`: every fixed level, with Gauss's law, on periodic cubic
  lattices, from convergence of the resolvents in norm. The proof was read and no error was seen; it was
  not checked line by line. It bounds the multipliers `I_n(β)/I_1(β)`, so it is written for `SU(2)`.
* **Other groups.** No proof for `U(1)` or `SU(N)`, `N ≥ 3`, was found. The limit is quoted from Creutz's
  derivation: arXiv:2506.16559, "one can obtain the Kogut-Susskind Hamiltonian from the Wilson action by
  taking the limit of vanishing Euclidean time-like lattice spacing"; also arXiv:2503.11480 and
  arXiv:2107.01166. For finite groups the kinetic part degenerates unless the couplings are scaled
  differently, as arXiv:2107.01166 notes in an appendix.

**Proved in Lean for `SU(N)`** (`LGT.TransferMatrix.tendsto_transferEigenvalue`,
`Models/TransferMatrix/TransferLevels.lean`): any finite graph, Gauss's law at every vertex, any continuous
gauge-invariant potential `S ≥ 0`, every level that has a trial space. This extends the energies of the
preprint to other groups and graphs and formalizes them; it does not settle an open question.

* Couplings (`tendsto_transferEigenvalue_wilson`): the temporal factor `exp ((β_t / N) Re Tr U)`,
  normalized, with `β_t = N / (κ τ)`, gives `κ (-½ Δ) + S`. For `(g² / 2a) ∑ E² + S` this is `κ = g² / 2a`
  and `β_t = 2 N a / (g² τ)`.
* The right side is the level `gaugeKsLevel` that is also the limit of infinite mass of the orbifold
  Hamiltonian; `tendsto_transferEigenvalue_magnetic` has the same potential.
* The temporal weight is any family with the properties `IsTemporalWeight`: a class function, symmetric,
  bounded below on the ball of radius `2 √τ`, with the second moments of the heat kernel and fourth
  moments `O(τ²)`. Only the Wilson weight has been verified. Heat-kernel and Manton weights should
  satisfy them, which is not checked in Lean.
* The proof does not use characters. The mean of `‖f(V·) - f‖²` over the weight bounds it on a ball of
  radius `√τ`, and roots near the identity extend the bound to a fixed ball. This replaces the
  bounds on Bessel functions. Second moments come from an integration by parts on the group.

Not proved: a rate, convergence of the resolvents, matter fields, and `U(1)`, for which the modules on
the group would have to be repeated on the torus.
