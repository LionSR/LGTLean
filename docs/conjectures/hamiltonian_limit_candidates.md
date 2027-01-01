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
| `ℤ_N` Hamiltonians converge to the `U(1)` Kogut–Susskind Hamiltonian as `N → ∞` | arXiv:1503.02312v2, `progrep.tex`, lines 856–866 ("tends to") | **Was already proved in this library** for plaquette terms, every level and every static charge: `LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_gauss` (`Examples/ZNLimitGauss.lean`, 2026-12-16), now with the rate `O(1/N²)` (`Examples/ZNLimitRate.lean`). `LGT.Digitization.tendsto_gridLevel` is a second proof, for any continuous potential |

Not taken: the convergence of electric cutoffs, which this library already has
(`Models/YangMills/CutoffSpectrum.lean`), and `SU(2)_k → SU(2)`, which is in the register on another
branch. No conjecture on monotonicity of the gap in the coupling was found.

## `ℤ_N → U(1)`

**Correction, 2026-12-26.** This section was written without knowing that the library already had the limit in
the flux basis (`Models/PureFlux/ZNLimit*.lean`). For plaquette terms `tendsto_gridLevel_plaquette` is not a new
result. What it adds is any continuous gauge-invariant potential and Gauss's law at a chosen set of
vertices; it has no static charges, which the earlier theorem has.

**Rate, 2026-12-25.** For plaquette terms every level of the untruncated `ℤ_N` theory with Gauss's law and static
charges differs from that of `U(1)` by `O(1/N²)`
(`LGT.ZNLimit.isBigO_minMaxValue_hamiltonianZN_gauss_sub`, `Examples/ZNLimitRate.lean`), and so does the gap. From
above: `1 - cos x ≤ x²/2` on a window of fluxes that grows like `N`, and the error of the cutoff. From below: on
the span of the first eigenvectors the electric term is bounded in norm, uniformly in `N`, which bounds the
fourth moments of the fluxes. The constant grows with the lattice. The source states no rate. Before, the
library had this rate for a fixed flux window only. For a general continuous potential there is no rate.

`H_N = (a N² / 2) ∑_l (2 - P_l - P_lᴴ) + S` on `(ℤ_N)^L` and `H = -(a / 2) ∑_l ∂_l² + S` on the torus, with
angles in units of `2 π`, the same continuous gauge-invariant potential `S ≥ 0`, `a > 0`, and Gauss's
law at the vertices of any set `W`. Every min-max level of `H_N` converges to that of `H`
(`LGT.Digitization.tendsto_gridLevel`, `Models/Digitization/TorusLevels.lean`); with plaquette terms
this is `tendsto_gridLevel_plaquette`, and without Gauss's law `tendsto_gridLevel_empty`. The lattice
is fixed and there is no rate for a general potential. The one hypothesis on the lattice is a nonzero integer combination of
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

## The partitionings of `SU(2)`: wording and the statement to prove

Read 2026-12-25 in the TeX sources. Nothing in this section is proved in Lean.

**Wording.**

* arXiv:2304.02322v2, `main.tex`, lines 1114-1115, on the operator `-v⁻¹ S` (`eq:Lsq`): "We observe
  convergence towards the expected continuum value for all the eigenvalues we investigated and all the
  partitionings." Lines 1234-1237: this holds "with sufficiently uniform partitionings". No condition is
  given.
* arXiv:2311.15926v1, `results_schwinger.tex`, line 58, two sites with fermions: "We observe convergence
  in `1/N` for both, linear and RFCC partitionings".
* arXiv:2503.03397v1, `partitionings.tex`, lines 119-121: the "low-lying spectrum" is "only exactly
  recovered in the limit of infinitely fine meshes". `discussion.tex`, lines 34-43: the convergence rate is
  "another open question", with the fits `N^(-2/3)` for the free spectrum and `N^(-0.88(6))`,
  `N^(-1.00(11))` for the mass gap of one plaquette; "we do not have an analytic prediction of these rates".

**The operator** is the piecewise linear finite element on the Delaunay tetrahedra with a lumped mass
matrix. It is not a graph Laplacian with weights that depend on the distance, so theorems on those do not
apply to it.

**The shape condition.** Let `h` be the diameter and `a` the smallest altitude of a cell. The cells were
computed numerically as facets of the convex hull:

| Points | `N` | smallest `a/h` | largest `h²/a` | mean of `(h²/a)²` by volume |
|---|---|---|---|---|
| Volleyball | 544, 4160, 22064 | 0.40, 0.39, 0.38 | 1.7, 1.0, 0.6 | 1.68, 0.43, 0.14 |
| Genz | 192, 1408, 11008 | 0.34, 0.24, 0.17 | 2.4, 2.1, 2.0 | 4.15, 2.64, 1.64 |
| RSC | 201, 2000, 20010 | 0.017, 0.012, 0.0014 | 44, 27, 106 | 3.04, 0.55, 0.12 |
| RFCC | 198, 2003, 19999 | 0.006, 0.009, 0.0009 | 122, 38, 186 | 3.33, 0.63, 0.14 |

So the shape is not bounded for Genz, nor for RSC and RFCC, which have nearly flat cells; RSC are the
points of the interacting study. For the Linear points four or more vertices of a facet lie on one sphere,
the Delaunay triangulation is not unique, and some choices contain flat cells, where the gradient of the
source is not defined. A theorem for bounded shape would cover Volleyball only.

**Statement proposed** (one link, `H = -Δ + V`, `V ≥ 0` continuous). Let the points become dense in `S³`, let
the facets of their convex hull be triangulated without flat cells, and let the mean of `(h²/a)²` by volume
tend to zero. Then every min-max level of `v⁻¹ S + V` converges to that of `-Δ + V`.

* Lower bound, on paper: no condition on the shape. `S` is the Dirichlet form of the interpolation on the
  hull; the radial projection to the sphere distorts lengths by `1 + O(h²)`, since the facets are Delaunay;
  and the lumped norm exceeds the norm by at most `h²` times the form.
* Upper bound, on paper: the gradient of the interpolation of a `C²` function has an error `O(h²/a)` in a
  cell, so the mean condition suffices.
* Difference from the source: it uses exponential coordinates at one vertex of each cell, not chords. The
  Gram matrices differ by `O(h⁴)`, which is small compared with `a²` only if `h²/a` is small in every
  cell. In the nearly flat cells of Genz, RSC and RFCC it is not, and the matrix then depends on the choice
  of the vertex; numerically the effect on the levels tends to zero.

**A limit that is not the full theory.** The interacting study restricts the points to a cap,
`Tr D_i ≥ 2 cos(π ε)`, with `ε` proportional to `g` (`partitionings.tex`, lines 197-209; `results.tex`,
lines 282-284). At fixed `g` and `N → ∞` such points do not fill the group, so by the same argument the
limit is the Hamiltonian on the cap with Neumann conditions, not the full one. The wave function is about
`exp(-ρ²/g²)` at the angle `ρ`, so the difference should be far below the errors of the fits; it was
estimated and not computed.

## Quantum link models in large representations

Checked 2026-12-25 in the TeX sources; the numbers are from exact diagonalization, not from Lean.

**Wording.**

* `U(1)`, spin `S`: arXiv:2104.00025v2, `main.tex`, line 78: "It was analytically shown that large
  representations for the gauge links in QLMs recover the standard Wilson lattice gauge theory", with
  reference to Schlittgen and Wiese; line 316 fits with `1/S`, "the simplest polynomial dependence".
* `SU(N)`: Schlittgen and Wiese, hep-lat/0012014, `principal.tex`, lines 225-228: "for a sufficiently large
  representation of `SU(2N)` the low-energy behavior of a (4+1)-d quantum link model is that of a Wilson-type
  lattice gauge theory in 5 dimensions". The representations have rectangular Young tableaux with `N` rows
  (lines 694-699), and the argument is a coherent-state path integral.
* `SU(2)`: arXiv:2602.23213v3, `main.tex`, lines 146-151: after an embedding in "for instance SO(5), for which a
  finite-dimensional representation `N_r` needs then to be chosen", the target theory "is recovered either by
  dimensional reduction or by taking the limit `N_r → ∞`". No family is named. Lines 268-277: "the `{4}`
  representation has many interesting properties", but "its link states possess different `SU(2)` representations
  on each of their ends marking the representation as decidedly non-Wilson-like"; the `{5}` is used since "it
  offers the advantage of containing only states that have the same `SU(2)` representation on either end of a
  link, a universal feature of Wilson theories". So `L² = R²` is a remark on the choice of the `{5}` and not a
  condition for `N_r → ∞`. Line 1154: "it appears promising and interesting to also investigate larger
  representations of SO(5)".
* hep-lat/0012014 has no such condition for `SU(2)` from `SO(5)`: its representations are those of `SU(2N)`.

**`U(1)` is done.** `LGT.SpinGauge.isBigO_eigenvalue_sub` (`Examples/SpinGaugeLimit.lean`) proves for integer
spin `ℓ`, on every finite lattice and with Gauss's law, that every level converges with an error `O(1/ℓ²)`, with
explicit constants. So the rate is `1/S²` for fixed coupling and not `1/S`. Fermions are not included.

**`SU(2)` from `SO(5)`: it depends on the family.**

* Symmetric traceless tensors of rank `n` (dimensions 5, 14, 30, ...). A link has the states
  `(j, j)` with `j = 0, 1/2, ..., n/2`, once each, as in the Kogut–Susskind theory with a cutoff, and
  `∑ U_ρ² = n(n+3) - l(l+2)` on `l = 2j`. The matrix element between `l` and `l+1` is that of the
  Kogut–Susskind link times `√((n-l)(n+l+3))`. After division by `√(n(n+3))` the factor is
  `√(1 - l(l+3)/(n(n+3)))`, so an error `O(1/n²)` is expected.
* Every other family with highest weight `(n+k, k)`, `k > 0` fixed, among them the spinor 4 and the
  adjoint 10: the states have `j_L + j_R ≥ k`, so every link has a positive electric energy. For large `n`
  the link is the Kogut–Susskind link with a static charge of spin `k`. Since the vacuum of the
  Kogut–Susskind theory without fluxes has energy zero, the levels cannot agree at every coupling, for any
  normalization of `U` that does not depend on `g`. So "`N_r → ∞`" is false without a condition on the family.

One plaquette with four links and Gauss's law, `H = (g²/2) ∑ (L² + R²) - (1/g²) Re Tr U_P`, `g² = 1`:

| Links | Lowest levels |
|---|---|
| Kogut–Susskind | -0.31328, 3.11301, 8.05735 |
| symmetric, `n = 1` (dimension `5⁴`) | -0.30278, 3.30278 |
| symmetric, `n = 2` (dimension `14⁴`) | -0.30409, 3.27765, 8.02644 |
| spinor 4 | 0.86, 2.14 |
| adjoint 10 | 2.81, 4.00, 4.19 |

For `n = 1, 2` the full diagonalization agrees with the tridiagonal matrix from the factors above to all digits
shown. With that matrix the error times `n(n+3)` tends to 0.18, 3.03 and 2.5 for the first three levels, up to
`n = 64`.

**In Lean** (`Models/QuantumLinkSU2/`, 2026-12-25).

* *No limit without a condition* (`NoLimit.lean`). In an irreducible representation of the link algebra in which
  `L² ≠ R²`, no state is without flux, so `L² + R² ≥ 3/4` (`IsLinkAlgebra.le_inner_electric_of_ne`; the proof
  uses the relations only, no branching rules). On a finite lattice with at least one link, for every sequence of
  such representations and all subspaces `K_n ≠ 0`, for example the gauge-invariant states, the lowest energies
  do not converge at every coupling to that of the Kogut–Susskind Hamiltonian
  (`not_forall_tendsto_groundEnergy_of_isAsymmetric`). This holds for **any** magnetic term, so for any
  normalization of `U` that depends on the representation and not on `g`. Two couplings are enough
  (`defect_le`): `(3/4)|E|(g⁴ - g'⁴) - 8|P| ≤ g² |error(g)| + g'² |error(g')|`.
  Not covered: a normalization that depends on `g`, and an additive constant proportional to `g²`.
* *An explicit family* (`SymmetricPower.lean`): the symmetric powers of the spinor representation, with the 4 for
  `N = 1` and the 10 for `N = 2` and dimensions that grow without bound
  (`not_forall_tendsto_groundEnergy_rishonRep`). On one plaquette the gauge-invariant states are not zero for
  every `N`, so there the statement has no further hypothesis (`RishonPlaquette.lean`,
  `not_forall_tendsto_groundEnergy_rishonRep_plaquette`).
* *The symmetric family has the limit* (`SymmetricLimit.lean`): on a finite lattice, for closed paths that use no
  link twice, every level with Gauss's law and any static charges converges with an error `O(1/n²)`, with an
  explicit constant (`abs_symmetricLevel_sub_le`, `isBigO_symmetricLevel_sub`).
* *The matrix elements are those of a representation* (`SymmetricRepresentation.lean`): with the factor above and
  `√(n(n+3))`, all relations of the link algebra hold and the operators are symmetric
  (`hasLinkRelations_symmetric`, `isAdjoint_symmetricU`, `isAdjoint_electric_symmetric`). That this is the
  representation with highest weight `(n, 0)` follows from its dimension and the classification, which is not in
  Lean.

**After subtraction of the lowest electric energy** (numerical, not in Lean). A constant proportional to `g²`
does not repair the limit for the 4 and the 10. One plaquette with Gauss's law, first gap divided by `g²`, `H` as in
the table above; the Kogut–Susskind value tends to 3:

| `g²` | Kogut–Susskind | spinor 4 | adjoint 10 |
|---|---|---|---|
| 1 | 3.4263 | 1.2800 | 1.1872 |
| 2 | 3.0290 | 0.3200 | 1.0137 |
| 4 | 3.0018 | 0.0800 | 1.0009 |
| 8 | 3.0001 | 0.0200 | 1.0001 |

The 4 has two gauge-invariant states, with the same electric energy, so its gap is purely magnetic (`1.28 / g²`).
The 10 has three, and the lowest, with spin 1/2 at both ends of every link, is not degenerate: Gauss's law removes
the degeneracy of the single link, so counting the states of lowest electric energy does not distinguish the 10
from Kogut–Susskind, but its gap does. The two are single representations. For the families `(n+k, k)` the same is
expected from the spins `j_L + j_R ≥ k`, `|j_L - j_R| ≤ k`: at strong coupling the gap over `g²` tends to 0 for
half-integer `k` and to 1 for integer `k ≥ 1`. This was not computed for `n > 0`.

**Which `n` is needed.** First gap of one plaquette at `g² = 1`, exact value 3.42629, with Gauss's law. The
dimension of a link is `N_r = (n+1)(n+2)(2n+3)/6`. The second and third columns are from diagonalization of the
tridiagonal matrix above, the last two from `abs_symmetricLevel_sub_le` for both levels, which gives an error of the
gap of at most `1837 / n²` for `n ≥ 23`.

| relative error of the gap | `n` needed | `N_r` | `n` from the theorem | `N_r` |
|---|---|---|---|---|
| 10 % | 1 | 5 | 74 | 143450 |
| 3 % | 4 | 55 | 134 | 829260 |
| 1 % | 8 | 285 | 232 | 4.2 · 10⁶ |
| 0.3 % | 16 | 1785 | 423 | 2.5 · 10⁷ |
| 0.1 % | 28 | 8555 | 733 | 1.3 · 10⁸ |

The bound of the theorem has the right power of `n` and a constant that is too large by a factor of several hundred.
The Kogut–Susskind link with the cutoff `2j ≤ n` has the same dimension and no factor in the matrix elements; its
relative error is 5 % for `n = 1`, `9 · 10⁻⁴` for `n = 2` (`N_r = 14`) and `4 · 10⁻⁶` for `n = 3` (`N_r = 30`). So at this
coupling the quantum link needs a much larger link space than the cutoff for the same accuracy. The numbers are for
one plaquette and one coupling.

For `SU(N)` with rectangular tableaux of `n` columns the restriction to `U(N) × U(N)` is again a cutoff of
`L²(U(N))` with multiplicity one. The matrix elements were not computed, except for `N = 1`, which is the spin
`S = n/2`. The determinant has to be fixed by a separate term.

## Second search: algebras and counts of truncated Hamiltonians

2026-12-26. The TeX sources of 458 arXiv papers on Hamiltonian lattice gauge theory, found by keyword, were searched
for conjectures and statements without proof. The search is not complete. The best two follow. Statements proved in
Lean are named; everything else is a paper argument or a computation.

**1. The qubit embedding algebra of `SU(N)`: the first conjecture holds for odd `N` and is false for even `N`, the
second is true (Lean).** Liu and
Chandrasekharan, arXiv:2112.02090v1, `body.tex`, line 621: "Based on these numerical results using GAP, we conjecture
that for `Q = {1, N, ⋀²N, ⋯, ⋀^{N-1}N}` the QEA is `SU(binom(2N, N) - 1)`, while for `Q = {N, N̄, 1}` and `N ≥ 4`, the QEA is
`SO(2N²+1)`." The QEA is the Lie algebra generated by the projections of `L^a`, `R^a`, `U_ij`, `U_ij†` to the irreps in
`Q`. The source computed `N = 3`.

In Lean (`LGTLean/Models/QubitEmbedding/`) the operators are those of the source: `H_Q` is a space of functions on
`SU(N)`, `P_Q` the orthogonal projection of `L²(SU(N))`, and the algebra is the complex Lie algebra generated by
`P_Q A P_Q` for `A = L, R, U_ij, U_ij†`. No matrix elements are computed by hand. The axioms are the standard three.

* *First half, false for every even `N`* (`LGT.QubitEmbedding.isEmpty_embeddingAlgebra_equiv_sl`). For even `N` the
  matrix `-1` belongs to `SU(N)`. Let `J(f, h) = ∫ f(g) h(-g) dg`. An entry of `U` changes sign under `g ↦ -g`, so
  multiplication by it is skew for `J`; `L` and `R` are skew by invariance of the measure; the projection is symmetric,
  since `H_Q` is closed under conjugation (Jacobi's theorem on complementary minors). `J` is symmetric and
  nondegenerate, so with `D = binom(2N, N) - 1` the algebra lies in `so(J)` and has dimension at most `D(D-1)/2`,
  against `D² - 1` for `sl(D)`. At `N = 2` this is the `SO(5)` of the source. The argument holds for every set `Q` of
  irreps closed under conjugation, for every group that contains `-1`
  (`LGT.QubitEmbedding.embeddingAlgebra_le_skewAdjoint`).
* *Second half, true for every `N ≥ 4`* (`LGT.QubitEmbedding.nonempty_embeddingAlgebra_equiv_so`). With `⟨f⟩` the mean
  value, let `J(f, h) = 2⟨f⟩⟨h⟩ - ⟨f h⟩`. The centre of `SU(N)` makes the integrals of one and of three entries of `U`
  or `U†` vanish, so `P_Q w P_Q = w ∧ 1` for each entry `w`, an element of `so(J)` of rank two. The commutators
  `[x ∧ 1, y ∧ 1] = -x ∧ y` give all of `so(J)`, and `dim H_Q = 2N² + 1`.
* *Paper step.* The Lean statements are about complex Lie algebras. The anti-Hermitian elements form a real algebra
  whose complexification is the complex one; it is a Lie algebra of a compact group, so that the statements for
  `SU(D)` and `SO(2N²+1)` follow.
* *Numerical.* Dimension of the generated algebra for the antisymmetric irreps: `N = 3`: 360 = dim `su(19)`; `N = 4`:
  2346 = dim `so(69)`, as in the theorem; `Q = {1, 4, 4̄}`: 528 = dim `so(33)`.
* *First half, all `N`* (`LGTLean/Models/QubitEmbedding/Antisymmetric.lean`). The algebra is `so(D)` for even `N`
  (`LGT.QubitEmbedding.nonempty_embeddingAlgebra_equiv_so_minorSpace`) and `sl(D)` for odd `N ≥ 3`
  (`LGT.QubitEmbedding.nonempty_embeddingAlgebra_equiv_sl`), with `dim H_Q = D`
  (`LGT.QubitEmbedding.finrank_minorSpace`). So the conjecture is right exactly for odd `N`. Steps:
  1. For the minor `M(I; J)` of size `k`, `P_Q (U_ij M(I; J)) = M(i,I; j,J) / (k+1)`. This follows from the electric
     Casimir operator (`LGT.QubitEmbedding.compress_linkU_tupleMinor`).
  2. Hence `[U_ij, U_i'j']` vanishes on `H_Q` except through the constants; it is `w⟨w' ·⟩ - w'⟨w ·⟩` with
     `w = U_ij`, `w' = U_i'j'`. A commutator with `U_ij†` gives `f ↦ ⟨f⟩ w' + ⟨w' f⟩ 1`.
  3. Commutators with the `U_ij` carry `w'` to every minor `u` of size `k`, with
     `f ↦ ⟨f⟩ u + (-1)^{k+1} ⟨u f⟩ 1`. For even `N` these generate `so(J)`.
  4. For odd `N` the minors of size `N-1`, the conjugates of the entries, have the sign `-1`. One more double
     commutator gives the entries with this sign, then every minor with both signs, and so all traceless operators.
* No later paper that settles either half was found (one web search and the authors' proceedings arXiv:2602.22515v1).

**2. Pauli strings of the truncated position operator: true (Lean).** Hanada, Matsuura, Mendicelli, Rinaldi,
arXiv:2505.02553v3, `arxiv_v3.tex`, line 811, on the number of Pauli strings of `x̂` or `p̂` in the Fock basis with
`2^Q` levels: "observed that the number is `Q · 2^{Q-1}` for all the cases we studied; ... Therefore, we conjecture that
this is the analytic expression valid for any `Q`" (table for `Q ≤ 14`).

* In Lean, for every `Q`: `LGT.BosonPauli.card_pauli_position` and `LGT.BosonPauli.card_pauli_momentum`
  (`LGTLean/Models/BosonPauli/`), for the matrices of the source and the coefficients `2^{-Q} tr(P x̂)`. The proof is
  by recursion in the lowest digit and the following two points.
* Raising the level by one flips the lowest `r` bits, `r = 1, …, Q`. For each `r` the symmetry of the matrix leaves
  `2^{r-1}` strings on these bits and `2^{Q-r}` on the others, so the count is at most `Q 2^{Q-1}`. Equality means that
  `∑_u χ(u) √(2u+1) ≠ 0` for every character `χ` of `(ℤ/2)^m`, `u < 2^m`.
* This holds because by Bertrand's postulate there is a prime `2^m < p < 2^{m+1}`; only one term contains `√p`, and
  `√p` is not in the field generated by the square roots of numbers prime to `p`
  (`LGT.BosonPauli.sum_sqrt_odd_ne_zero`).
* Earlier: Anderson, Kiffner, Barkoutsos, Tavernelli, Crain, Jaksch, arXiv:2110.00968v2, `main.tex`, line 554, states the
  count for `x ⊗ x` as a theorem. Its proof counts the strings of each `|n+1⟩⟨n| + h.c.` and does not consider that
  their coefficients could cancel in the sum over `n`; it gives the upper bound. The non-vanishing is the missing part.
* Checked: the full expansion for `Q ≤ 6`, and all sums for `m ≤ 14`; the least absolute value is 0.2626.

## Third search: statements found in simulations and left without proof

2026-12-26. The same sources and about 90 further ones were searched for claims that rest on numerical checks.

**3. No sign problem for the mirror fermions of a Yukawa–Higgs model at `h ≥ 1`: true (Lean).** Giedt and Poppitz,
arXiv:hep-lat/0701004v2, `chilatt3.tex`, line 797: "There is no sign problem for the fermion determinant at `h > 1`. We
have no analytic proof for arbitrary `φ_x` background ... based on our simulations of the determinant in many (tens of
millions) arbitrary `φ` backgrounds, not a single configuration has lead to a negative determinant for `h > 1`. The results
... suggest that it should be possible to find an analytic proof of positivity." The model is two-dimensional, with a
charged and a neutral Ginsparg–Wilson fermion, a unitary Higgs field `φ_x = e^{iη_x}`, zero gauge field and infinite
Yukawa coupling; `h` is the ratio of the Majorana to the Dirac coupling.

* In Lean (`LGTLean/Models/MirrorFermion/`): `LGT.MirrorFermion.exists_det_neuberger_eq_ofReal`. For every lattice size
  `N`, every configuration `η` and every `h ≥ 1`, the determinant of the matrix of the source, with the factor
  `∏ (1 - λ_k*)` of its measure, is `(-1)^{N²}` times a nonnegative real number. The matrix is transcribed from
  `diracmirror`; the sign `(-1)^{N²}` depends on the order of the Grassmann variables.
* Proof. With the symmetric unitary matrix `X_{kp} = Φ*_{k+p}`, a Schur complement and `|λ_k - 1| = 1`, the determinant
  becomes that of `[[U, V], [-V*, U*]]` with `U = √(h²-1) (1 - λ*/2)` and `V = -h (λ*/2) e^{-iφ} X`, where `*` is the
  complex conjugate of the entries. Such a matrix commutes with an antiunitary map of square `-1`, so its determinant is
  not negative. For `h < 1` the square root is imaginary and the argument fails, as the simulations show.
* "Positive" has to be read as "not negative": the determinant vanishes at `h = 1`, and by the formulas of the source for
  constant `φ` also at some `h > 1`.
* Checked numerically with the matrix of the source for `N = 2, 3, 4`: one sign for `h ≥ 1.05` in all random
  configurations, both signs for `h = 0.5, 0.9` and `N = 3, 4`.
* No earlier proof was found (two web searches and the later papers of the authors). Kikukawa, arXiv:1710.11101v4, argues
  for a semidefinite determinant in a different model, with an `SO(6)` spin field.

## Fourth search: positivity of fermion determinants without proof

2026-12-26. The TeX sources of 500 arXiv papers on mirror fermions, symmetric mass generation, staggered and overlap
Yukawa models, supersymmetric lattice models and sign problems, found by keyword, were searched for claims of positivity
that the authors state without proof. The search is not complete.

**4. A two-dimensional lattice fermion without doublers: true, and the phase is known for every gauge field (Lean).**
Takami, Hashimoto, Horibe and Hayashi, arXiv:hep-lat/0001011v5, end of Section III: "We conclude that our fermion
determinant `det Λ(x)` in (1+1)-dimensions is real and positive for U(1) gauge group under the T- or the GT-condition and
for SU(N) gauge group without any conditions, though we have only a plausible reason for the positivity." Here
`Λ = 1 - S₀† U_E` with the covariant shift `S₀` in time and a Euclidean time evolution operator `U_E` built from the
spatial shift; the conditions restrict the temporal links.

* In Lean (`LGTLean/Models/TimeEvolutionFermion/`):
  `LGT.TimeEvolutionFermion.exists_det_fermionMatrix_mul_eq_ofReal`. For every lattice size, every `r > 0` and every
  gauge field in `U(N)`, `det Λ · ∏_x det U₀(x) ≥ 0`. This is stronger than the claim: no condition is needed to know
  the phase. For `SU(N)`, and for `U(1)` if the product of the temporal links is `1`, it gives `det Λ ≥ 0`
  (`LGT.TimeEvolutionFermion.exists_det_fermionMatrix_eq_ofReal`).
* *Correction.* The GT-condition is that the total phase of `det S₀` is `2πn`. For odd `n` the product of the temporal
  links is `-1` and the determinant is not positive but `≤ 0`. The simulations of the source have `n = 0`.
* Proof. With `K = σ₂ ⊗ 1` one has `U_E K U_E = K - P` with an operator `P ≥ 0`, while the unitary `S₀` preserves `K`. An
  additional strict factor makes `S₀ψ = U_E ψ` impossible, so the determinant does not vanish along a path of
  unitary matrices from `S₀` to `-1`, where it is positive. Its phase follows from `Γ₃ U_E Γ₃ = U_E⁻¹`. The factor is then
  removed by continuity. The source gives an argument by eigenvalue pairs, which fails for eigenvalues on the unit circle.
* Checked numerically with the matrix of the source: 500 random `U(1)` fields on lattices up to `4 × 4`, and 500 with
  the product `-1`.
* No proof was found: the second paper of the authors, arXiv:hep-lat/0003006, quotes the result and proves the
  positivity for `SU(2)`. One web search.

**5. Supersymmetric Yang–Mills quantum mechanics, sector without fermions: true (Lean).** Steinhauer and Wenger,
arXiv:1410.0235v1, `lfoSYMQM.tex`, line 1026: "it seems that at least `det D_{n_f=0}[U, X_i]` is also positive, although we
do not have any proof."

* In Lean: `LGT.SYMQuantumMechanics.exists_prod_det_yukawa_eq_ofReal`
  (`LGTLean/Models/SYMQuantumMechanics/ZeroFermionSector.lean`). `∏_t det Φ(t) ≥ 0` for all Hermitian fields. The
  Yukawa matrix `Φ` commutes with `σ₂` followed by complex conjugation, of square `-1`, since `Tr(T^a [X, T^b])` is
  imaginary; so its determinant is not negative. The proof is short; the authors' remark on the other sectors, that they
  need not be positive, is not treated.
* No proof was found in one web search. "Positive" is again to be read as "not negative".

**6. Mirror Ginsparg–Wilson fermions in an `SO(6)` vector spin field: true (Lean).** Kikukawa, arXiv:1710.11101v4,
`mirrorGWF2-replace3.tex`, lines 3415–3520: "we can argue that the determinant" `det (u† i Γ⁶ Γ^a E^a u)` "is positive
semi-definite for any spin-field configuration `E^a(x)` in the weak gauge-coupling limit". The argument deforms the field
to a constant one and uses, for the zeros met on the way, "Then it seems reasonable to assume that" the set of zeros
consists only of certain known configurations. In the summary, lines 7064–7067, of this and another property: "It is
highly desirable to establish these properties rigorously, if possible."

* In Lean: `LGT.MirrorFermion.exists_det_overlapBasis_eq_ofReal` (`LGTLean/Models/MirrorFermion/OverlapBasis.lean`), for the
  basis `u` of the source, every lattice size, both boundary conditions and every field `E` with `|E(x)| = 1`. Nothing is
  assumed on the zeros. The general form, for any orthonormal `u` whose projection `P` has `σ₁ conj P σ₁ = 1 - P`, is
  `LGT.MirrorFermion.exists_det_vectorSpin_eq_ofReal` (`VectorSpin.lean`).
* The consequence of the source, that the partition function `∫ D[E] det (u† i Γ⁶ Γ^a E^a u)` of the mirror sector is positive,
  is `LGT.MirrorFermion.mirrorPartition_pos` (`MirrorPartition.lean`): the determinant is `1` at `E^a = δ^{a6}`. The other
  property of the summary, the locality of the induced measure term, is not treated.
* Proof. On the components with `Γ⁷ = 1` the matrix `i Γ⁶ Γ^a E^a` is `i w²` with `w = c - i ∑ t_j g_j`, where the `g_j` are five
  anticommuting Hermitian matrices of size four. So the determinant is that of `(1 - P) w† + P w`. This operator
  commutes with `σ₁ ⊗ σ₂ ⊗ σ₃` followed by complex conjugation, an antilinear map of square `-1`.
* "Positive" is "not negative", as in the source: the determinant has zeros. The statement is at zero gauge coupling,
  as in the source; a gauge field changes the charge conjugation of `P` and is not treated.
* Checked numerically before the proof, for `N = 2, 3, 4`, three values of `m₀` and both boundary conditions, with 150
  random fields each: the phase is `1` to rounding.
* No proof was found in one web search.

**7. The chiral Schwinger model with interpolated gauge fields: the kernel is invertible exactly for `a > 1` (Lean).**
Gattringer, arXiv:hep-lat/9604002v1, `9604002.tex`. The effective action of the lattice gauge field, with the continuum
determinant of the interpolated field, is quadratic with a complex kernel; `D(q)` is its determinant at the momentum `q`
and `a` the parameter of Jackiw and Rajaraman. Lemma 1 (lines 1228–1257): `Re D(q) > 0` for `a ≥ 2`. Lines 704–707: "for the
model in the continuum the determinant is real and positive for `a > 1`. We were not able to extend the proof given in the
Appendix to values `a > 1`."

* In Lean (`LGTLean/Models/ChiralSchwinger/`): `LGT.ChiralSchwinger.re_det_inversePropagator_pos`, `Re D(q) > 0` for every
  `a > 1`, `g ≠ 0` and `q₁, q₂ ∉ 2πℤ`, for the matrix (4.7) of the source. `LGT.ChiralSchwinger.re_det_kernel_pos` and
  `isUnit_kernel`: the same for the kernel of the gauge field itself, at every `q ∉ (2πℤ)²`, so its propagator exists.
* The range is sharp. `LGT.ChiralSchwinger.re_det_kernel_pos_iff`: the real part is positive for all `g > 0` and all `q` if and
  only if `a > 1`. At `a = 1` the kernel is singular on the line `q₁ = π` (`det_kernel_one_eq_zero`).
* Proof. With `b = a - 1` the real part is `g² b t (m₁² A + m₂² B) + g⁴ b² A B + g⁴ Z²`, with positive lattice sums `A`, `B`, `t` and a
  real one `Z`. The source has the terms already: in (A.7) the last one, `½ r² s² (r₁s₂ + r₂s₁)²`, is estimated by zero, but its
  sum over the Brillouin zones contains the missing `r² s² r₁² s₂²` and what is left of it is a square.
* Not in Lean: the continuum limit of the source, which it states for `a ≥ 2`. It excludes `a < 2` because of Lemma 1, so
  on paper the argument appears to extend to `a > 1`; this was not checked line by line.
* Checked numerically before the proof with (4.7) as printed: 60 random `q`, `g` and `a ∈ (1, 2.2)`; the formula agrees to `10⁻⁹`.
* No later proof was found in one web search. The step is elementary.

**8. The model of item 3 at finite Yukawa coupling: the sign property fails at small `y` (Lean).** Giedt and Poppitz,
arXiv:hep-lat/0701004v2, `chilatt3.tex`, lines 1636–1672. At finite `y` the weight is a Pfaffian. The source makes only an
empirical statement: at `y = 10` the complex phase fluctuates in the fourth digit, which is "hardly" a phase problem. It does
not claim positivity at finite `y`, so nothing in the source is refuted. The question is whether item 3 extends.

* In Lean (`LGTLean/Models/MirrorFermion/FiniteCoupling.lean`): it does not. For every `N ≥ 3` and every `h² ≠ 1`, with the
  Neuberger operator of the source, `Pf(wave) / (y² Pf(constant)) → -(h² + 1)/4 · cot²(π/N)` as `y → 0`, for the Higgs fields
  `φ_x = e^{2πi x₁/N}` and `φ = 1` (`LGT.MirrorFermion.tendsto_pfaffian_wave_div`). So for small `y` the real part of the
  quotient is negative (`LGT.MirrorFermion.eventually_re_pfaffian_wave_div_neg`). The factor of the fermion measure and the
  order of the variables cancel in the quotient. No explicit value of `y₀` is given.
* Proof. At small `y` only the four modes of momentum zero are light. The constant field couples them at first order and
  gives `y² (h² - 1)`; a wave couples them at second order. The Pfaffian is defined by expansion along the first row; its
  rules are proved in `Pfaffian.lean`, since Mathlib has no Pfaffian. To be moved to QICLean.
* Numerical, with the matrix of the source and random fields. `N = 3, 4, 5`: the phase is complex. The mean phase is about
  `0.04` at `y = 2`, `h = 1.05` (`N = 3`), about `0.07` at `y = 1`, `h = 1.5` (`N = 4`), and close to `1` for `y ≥ 10`. The
  region with cancellations is where `y h` is of order one.
* The lattice `N = 3` is the smallest with this property as far as was checked. For `N = 2` the Pfaffian had one sign for
  all fields at fixed `y`: in eight fields, by computer algebra, it is `(h² - 1)(4/y² - h²)³` times a nonnegative number, up
  to a factor `y⁸`. Not proved for all fields.
* Left: a bound on the phase for large `y`, which would make the empirical statement of the source precise. A later paper on
  a related model, arXiv:1211.6947v3, also reports a complex phase and tunes the couplings to reduce it.

**9. The model of item 6 in a nontrivial gauge field: positivity fails, the partition function stays real.** Kikukawa,
arXiv:1710.11101v4, `mirrorGWF2-replace3.tex`. The charges are `+1` for the four left-handed and `-1` for the four
right-handed fermions (lines 2600–2612); the spin field is neutral. The source claims positivity only for `g₀ = 0` (lines
3417–3427), so nothing in it is refuted. The basis `u` depends on the links `U` through the overlap operator.

* The symmetry of item 6 maps `U` to `U*`: `σ₁ conj P[U] σ₁ = 1 - P[U*]` (`LGT.MirrorFermion.chargeConj_overlapProjection`). At
  fixed `U` it gives positivity only for `U = U*`.
* In Lean (`LGTLean/Models/MirrorFermion/GaugedVectorSpin.lean`), for every matrix `u`, so for every gauge field and every
  topological sector: the partition function `∫ D[E] det (u† i Γ⁶ Γ^a E^a u)` is real
  (`exists_gaugedPartition_eq_ofReal`); the determinant is `≥ 0` if all `E(x)` lie in a subspace of dimension four
  (`exists_det_vectorSpin_eq_ofReal_of_orthogonal`), so always on a lattice with at most four sites
  (`exists_det_vectorSpin_eq_ofReal_of_card_le_four`), in particular `2 × 2` (`exists_det_vectorSpin_two_eq_ofReal`). For links
  `±1` it is `≥ 0` for every `N` and `E` (`exists_det_vectorSpin_eq_ofReal_of_real_links`), if `H_w` has no zero mode.
* **Counterexample on `3 × 3`, the smallest square lattice where one can exist** (numerical, 50 digits, not in Lean).
  `m₀ = 1`; constant links `U(x, 0) = e^{0.68 i/3}`, `U(x, 1) = e^{-1.04 i/3}`, so the field strength is zero and the field is
  admissible; the effect comes from the Wilson lines around the torus, not from a nonzero field strength; `E(x)` proportional to the integer vectors below, for `x = (0,0), (0,1), (0,2), (1,0), …`:
  `(-62,1,54,13,39,-40)`, `(-39,-3,-34,-12,-79,-31)`, `(24,-50,34,-71,-4,28)`, `(-47,22,-66,4,-6,54)`, `(25,-12,-25,43,-74,-37)`,
  `(29,10,-2,68,-2,-67)`, `(59,-1,-47,-45,42,21)`, `(41,84,-13,26,13,10)`, `(3,-58,63,15,-26,42)`. The determinant is
  `-1.548413064·10⁻¹⁰ - 1.171117662·10⁻¹⁰ i`. Its modulus is small, since the phase is large only near the zeros.
  The value does not depend on the orthonormal basis: `u ↦ u Q` multiplies the determinant by a power of `|det Q| = 1`. The
  quotient of the original weight of the source at `E` and at the constant field `E^a = δ^{a6}` is this determinant, so no
  phase convention independent of `E` makes the weight nonnegative. Another session of this project reproduced the value
  independently from the formulas of the source.
* Numerical: for random links and spin fields the phase is mild, with mean at least `0.999` on `3 × 3` and `0.99` on `4 × 4`,
  and the partition function was positive in the eight gauge fields tried. The determinant was real whenever the `E(x)`
  span at most five dimensions; a violation needs six independent directions.
* What it means for the source. The weight of `E` in a gauge field is complex, so its simulations at `g₀ = 0` do not extend
  as they are; reweighting is needed. The construction needs `⟨1⟩_M ≠ 0` for all admissible fields. It is real; whether it
  is always positive is open.
* Search for a zero of `⟨1⟩_M` (numerical, no proof). The quantity `R[U] = ∫ det / ∫ |det|` has the sign of `⟨1⟩_M`, and
  `∫ |det| > 0` since the determinant is `1` for a constant `E`. It was minimized over the links by random descent, from the
  counterexample above, flat fields, constant flux and random fields, for `m₀` between `0.5` and `1.8`, with `|F| < 0.4` and
  without a bound on `F`, down to gaps of `H_w` of about `0.02`. The final fields were checked with independent samples. The
  least value was `0.9998` on `3 × 3` (15 starts) and `0.9997` on `4 × 4` (12 starts, statistical error up to `0.0006`). On
  `5 × 5` and `6 × 6`, for eight fields without minimization, it was at least `0.999` (error up to `0.002`). So no sign change was
  found and the minimum is far from zero. This does not exclude one on much larger lattices.

## Fifth search: claims of a positive determinant or Pfaffian

2026-12-26. The TeX sources of 911 further arXiv papers on two-colour and adjoint QCD, Majorana and Kramers positivity,
Wilson, twisted-mass and domain-wall fermions, theta terms, quantum link models and fermion bags, found by keyword. The
search is not complete.

**10. Reduced staggered fermions with gauge group `SU(2) × SU(2)`: the Pfaffian changes sign (Lean).** Butt, Catterall and
Toga, arXiv:2111.01001v1, `su2.tex`, lines 262–272: the eigenvalues come in quartets, and "This ensures that the Pfaffian
that results after fermion integration is generically real positive definite. We have verified that this is indeed the case
by computing the latter for ensembles of small lattice size", with a footnote: a sign change is "logically possible", but
"we have not seen any sign of this in our simulations". Both groups are gauged with `β_H = β_G` (line 317).

* In Lean (`LGTLean/Models/ReducedStaggered/`): the claim fails when both groups are gauged. On the `2⁴` lattice, antiperiodic in
  one direction, with `φ = 0`, there are link fields in `SU(2) × SU(2)`, different from `1` on five links, whose Pfaffian is
  minus that of the trivial field, which is not zero (`LGT.ReducedStaggered.pfaffian_flipped_eq_neg`). On an explicit path
  between the two fields the Pfaffian vanishes (`LGT.ReducedStaggered.exists_pfaffian_eq_zero`). The operator
  `LGT.ReducedStaggered.fermionMatrix` is transcribed from `covdif`; the source does not state the boundary condition.
* Reason. In the real basis `ψ = ∑ σ_A χ_A` of the source the matrix is real and antisymmetric, so all its eigenvalues are
  imaginary, and quartets in the complex plane do not occur. The footnote names the right mechanism, imaginary pairs that
  cross the origin; what fails is that this is an exception. With links diagonal in this basis the matrix is a
  sum of four staggered matrices with `±1` links; their determinants are `256, 256, 256, -256`.
* The lattice of extent two is special, since the two neighbours of a site in one direction coincide. Numerically the sign
  changes in the same way on `2³ × 4` and `4⁴`.
* Numerical. For independent uniformly random links about half of the Pfaffians are negative on `2⁴` and `2³ × 4`. In a
  quenched ensemble on `4⁴` with `φ = 0` and `β_G = β_H = β` the mean sign was `-0.17, 0, 0, 0.67, 1` at `β = 1, 1.8, 2.2, 2.6, 3` (24
  configurations each, error about `0.2` where the sign fluctuates). With the weight `|Pf|` and the Yukawa field at
  `λ = 0.5` on `2⁴` it was `0.07, 1.0, 0.53` at `β = 1, 1.8, 2.5`, in short single runs that are not reliable individually.
* What it means. The algorithm of the source uses `|Pf|`, in a range of `β` where the sign is not constant in the tests
  above. This does not show that the condensate reported there is wrong; its simulations were not repeated.
* No mention of the sign was found in one web search and in the later papers at hand that cite the source.
* If only the first group is gauged, `V = 1`, the Pfaffian has one sign for every lattice, every link field and every field `φ`
  in the Lie algebra of this group (`LGT.ReducedStaggered.exists_pfaffian_oneGroup_eq`, `OneGroup.lean`): up to a constant
  it is `det D ≥ 0` for the operator `D` on doublets.
  The field has to belong to the gauged group: with only `V` gauged and `φ` in the adjoint representation of the first group
  both signs occur (numerically, 2 of 60 random fields here and 17 of 300 in the independent check).
* The theorems take `φ` antihermitian, which makes the matrix real. The source is not explicit: its pairing of eigenvalues
  needs this, but its weight `Tr φ²/(2λ²)` is Gaussian for a Hermitian `φ`. The counterexample has `φ = 0`.
* Another session of this project reproduced the sign change with its own code from the source. It found a field with four
  changed links on `2⁴` with block determinants `256, 256, -256, 256`, and both signs also with periodic boundary conditions.
  For independent Haar-distributed links and `φ = 0` it found 1469 of 3000 Pfaffians negative on `2⁴`, 185 of 400 on `4 × 2³`
  and 10 of 16 on `4⁴`; with `V = 1` none was negative.

**11. One reduced staggered doublet of `SU(2)`: the Pfaffian has one sign, without exception (Lean).** Two claims of the same
group of authors, known from simulations up to an exception or altogether:

* Catterall and Butt, arXiv:1810.00853v1, `SU2.tex`, lines 180–184: the structure of the spectrum "ensures that the Pfaffian
  is positive definite", with a footnote: "An exception to this can occur if the fermion operator develops a purely real
  eigenvalue which is then unpaired. We have seen no sign of such eigenvalues in our simulations."
* Catterall, Galvez, Hubisz, Mehta and Veernala, arXiv:1112.1855v2, `4fermiPRD.tex`, footnote in line 367: "In practice we
  observe that the Pfaffian is in fact not only real but also always positive definite so multiples of two flavors
  should be possible too." Its simulations have four flavours and the weight `Pf²`, so they do not depend on the sign.

In Lean: `LGT.ReducedStaggered.exists_pfaffian_doublet_eq` (`LGTLean/Models/ReducedStaggered/Doublet.lean`).

* Hypotheses: the lattice `(ℤ/L)^d` with `L` even and `d ≥ 1`, links in `SU(2)`, arbitrary real hopping coefficients `r_μ(x)`, and the
  site mass `m ε(x) ε_{ab}` with real `m`. The first paper has `r = ½ η_μ(x)`, with its one-link mass also a real addition to `r`.
  The second has `r = η_μ(x) + G φ_μ(x) ε(x) ξ_μ(x)` with a real scalar field and `m = 0`. The boundary condition is part of `r`.
* Statement: the Pfaffian is a constant, which depends only on the lattice and the order of the variables, times a
  nonnegative number. "Positive definite" has to be read as "not negative". So the exception of the first paper does not
  occur, and in the second paper the odd multiples of two flavours have no sign problem, as the authors expected.
* Proof. Between even and odd sites the matrix has quaternion entries, so its determinant is not negative. With the mass one
  eliminates the even sites; the Pfaffian is `det Q` for the quaternionic square root `Q` of `m² + B† B`.
* The arguments are short and use only the pseudoreality that the authors use. The point is that they need no numerical input.


## Sixth search: positivity claims in supersymmetric and real-representation models

2026-12-26. The sources collected in the earlier searches, read again for statements that a determinant or Pfaffian is real or
positive without a proof. Nothing in this section is in Lean yet.

**12. Twisted lattice super Yang–Mills theory with vanishing scalar fields: the Pfaffian is not real positive (exact example
for four supercharges, numerical for sixteen).** Catterall, Galvez, Joseph and Mehta, arXiv:1112.3588v1, `signv1.tex`, lines
503–504, about the lattice theory with 16 supercharges: "it is easy to see that the Pfaffian is real positive if the lattice scalar
fields are set to zero". In the source `𝒰_a = (1 + p_a) U_a` with `U_a` unitary, and `p_a` is identified with the scalar field,
so vanishing scalar fields means unitary links.

* 16 supercharges, five unitary links at each site, antiperiodic in one direction (numerical). For `U(3)` and `U(4)` the Pfaffian
  relative to that of the trivial field is complex. For `U(2)` it is real, positive in all samples on one site and on two sites,
  and it takes both signs on `2 × 2` and `2 × 3`. For links close to `1` the phase is small. The transcription
  was checked for gauge covariance and against the free operator.
* The reading matters. The unitary parts of the five links contain more than the gauge field: in the reduction to two
  dimensions they include further scalars. If those are also set to `1`, so that only the two gauge links remain and the fifth link is
  the product that closes the path, the Pfaffian was real positive for `U(3)` in all 50 samples, on one site and on `2 × 2`. In four
  dimensions, with four gauge links and the fifth closing the path, the phase is again not trivial for `U(3)`.
* 4 supercharges in two dimensions, the action `eq:2d-latt-action` of the same source. The two links `U_1`, `U_2` are all
  unitary parts, so there is no ambiguity. The source claims positivity here only in the continuum limit. With unitary links the
  determinant was real in all samples. For `N = 3` both signs occur. Exact example: on the `1 × 2` lattice, antiperiodic in the direction of extent
  two, let `U_1` and `U_2` at the origin be the shift and clock matrices of size three and all other links `1`; the determinant is
  `-800`, against `262144` for the trivial field. On `2 × 2` two changed links give `-58440925937664`, against
  `26623333280885243904`. These integers were computed modulo two primes of about 60 digits.
* For `N = 2` and 4 supercharges no negative determinant was found in 6600 random fields on `1 × 1`, `2 × 2`, `3 × 2` and
  `3 × 3`. A proof is open.
* The absence of a sign problem in the continuum limit, which is the conclusion of the source, is not affected: for links near `1`
  (`exp(i h H)` with Gaussian `H` and `h ≤ 0.15`) no sign change was seen on `3 × 3` and `4 × 4`. At `h = 0.3` signs change.

**13. One Dirac flavour in a real representation with a scalar diquark source: positive at every chemical potential (short proof,
checked numerically).** Wellegehausen and von Smekal, arXiv:1501.06706v1, `paper.tex`, on `G₂` QCD. Lines 448–449, with sources: the
Pfaffian "is not necessarily positive any longer. Nevertheless, we expect that for small values of the chemical potential the sign
problem is not present and this expectation is confirmed in our simulations". Line 628: "At finite density we have no argument that
the Pfaffian should remain positive if we add a diquark source".

* For the scalar source `J̃`, coupled to `γ₅` and used in the simulations of the source, the Pfaffian is positive for every `μ` and
  every `J̃ ≠ 0`. With `T = C γ₅`, a Wilson operator `D(μ)` with real orthogonal links has `D(μ)^T C = C D(-μ)` and
  `γ₅ D(-μ) γ₅ = D(μ)†`. Eliminating one of the two blocks leaves `Cγ₅ (|J̃|² + D(μ)† D(μ))`. The second factor is positive and
  commutes with the antiunitary map of square `-1` given by `T`, so its Pfaffian is a fixed constant times the square root of
  `det (|J̃|² + D† D) > 0`.
* Numerical: no negative Pfaffian in 1152 random fields with `SO(3)` and `SO(7)` links, `κ` up to `1.5` and `μ` up to `3`, and
  the modulus agrees with the formula to `10⁻¹³` in the 132 fields where it was compared.
* For the pseudoscalar source `J` the caution of the source is justified: negative values occur at `μ = 0` (3 of 300 for `SO(3)`,
  5 of 60 for `SO(7)`).
