# PEPS of `SU(N)` at strong coupling from the expansion, in any dimension

**Status, 2026-12-25: proved in Lean**, `LGTLean/Examples/CompactGroupExpansionPEPS.lean`, for any compact matrix group with a gap of the electric energy of a link, with `SU(N)` and the hypercubic lattices as corollaries, and for `SU(2)` in three dimensions with numbers: for `g⁴ ≥ 1.3·10⁶` the bond dimension is at most `1 + 2 (3 L³/ε)⁸`.
Lean has a factor 2 in front of `(K/ε)^w`, and `b = 64 e⁵ d (N² + 1)⁴`, slightly larger than the value on paper below. The mechanism is not new, see "Literature".

**Claim.** Let `N ≥ 2`, `H = (g²/2) ∑_e E_e² - (1/(2g²)) ∑_p (tr U_p + tr U_p†)` for `SU(N)` on a finite lattice with `K` links, whose plaquettes have four different links, with at most `d ≥ 2` plaquettes at a link. Put

`λ = g⁴ C_F / (400 e d (3d + 1) N)`, `b = 4 e⁵ d (2N² + 1)⁴`, `w = log b / log λ`, `e = exp 1`,

and suppose `λ > 1`. For every `0 < ε ≤ 1` there is a gauge-invariant vector within `ε` of a normalized ground vector `Ω` that is the state of a network with tensors on the vertices and the links (`LGT.PEPS.gpeps`) of bond dimension at
most `1 + (K/ε)^w`. There is no cutoff in `H`, and no assumption on the geometry. On the hypercubic lattice of dimension `D`, `d = 2(D - 1)` and `K ≤ D L^D`. The lattice spacing is fixed, and nothing is said about a continuum limit.

The exponent decreases with the coupling: `w ≤ w₀` if `λ ≥ b^{1/w₀}`. For `SU(2)`:

The table is for the constant `b = 64 e⁵ d (N² + 1)⁴` of the Lean theorem, with the numbers rounded up. The entry `D = 3`, `w = 8` is itself a theorem in Lean (`LGT.YangMills.exists_groundVector_network_su2`); the others are the evaluation of the formula.

| `D` | `log b` | `w = 16` | `w = 8` | `w = 4` |
|---|---|---|---|---|
| 2 | 16.3 | `g⁴ ≥ 1.2·10⁵` | `g⁴ ≥ 3.2·10⁵` | `g⁴ ≥ 2.4·10⁶` |
| 3 | 17.0 | `g⁴ ≥ 4.4·10⁵` | `g⁴ ≥ 1.3·10⁶` | `g⁴ ≥ 1.1·10⁷` |

The theorem from the gap (`peps_without_cutoff.md`) needs only `20 N ≤ g⁴ C_F`, but it is planar, has the error `3/(2L)`, and an exponent of the order of `10¹⁷`.

## 1. The orders of the dressing

Keep a finite set of states of a link, all those of height at most `h`; no constant depends on `h`. The *height* of a state is the degree of the polynomials in the matrix elements and their conjugates that are needed for it: the polynomials of degree at most `h` form a
finite-dimensional space, invariant under left and right translations and under `E²`, and the basis is adapted to these spaces. There are at most `C(2N² + h - 1, h)` states of height `h`. Multiplication by a matrix element raises the height by at most one, also after compression.

Let `ρ < 1` be such that the terms divided by `ρ` satisfy the condition for `p = 2`, `2 e v d (k + 1) ≤ Δ`, with `k = 4`, `v = 8 N/(2g²)`, `Δ = g² C_F/2`. This is `ρ = 80 e d N/(g⁴ C_F)`. The dressing `T(z)` at the couplings `z` times these terms is analytic in `|z| < 1`, with
`∑_{I ∋ e} |I| ‖P_I T(z)‖_2 ≤ 1/8` for every link `e`, and `Ω ∝ e^{a†(T(ρ))} |o⟩`. Write `T(z) = ∑_{n ≥ 1} z^n T^{(n)}`. By Cauchy's estimate for this norm,

(1) `∑_{I ∋ e} |I| ‖P_I T^{(n)}‖_2 ≤ 1/8`.

(2) *Support.* If `P_I T^{(n)} ≠ 0`, then `I` lies in the union of a connected set of at most `n` plaquettes (two are neighbours if they share a link), and the total height, summed over the links, of every configuration in the support is at most `4n`.

Proof of (2) by induction. The equation is `T = -ε^{-1} P e^{-a†(T)} V e^{a†(T)} |o⟩`. In the term of a plaquette `p` only the parts `T_j` of `T` that are excited on `p` occur, since the others commute with `V_p`. The result has its excited links in `p ∪ ⋃ I_j`, each `I_j` meets `p`, and the order is
`1 + ∑ n_j`. The plaquette changes four heights by at most one each. The denominators and `P` do not change the support. ∎

So the order controls the size and the total height at once. A separate weight for the height is not needed.

## 2. Polymers

A *polymer* is a pair `γ = (I, n)`, with `τ_γ = ρ^n a†(P_I T^{(n)})`, `n(γ) = n`, and `J(γ) ⊇ I` the set of links of a chosen connected set of at most `n` plaquettes that covers `I`, the choice depending on `I` only. So `|J(γ)| ≤ 3n + 1 ≤ 4n`. The `τ_γ` commute, `‖τ_γ‖ ≤ w_γ := ρ^n ‖P_I T^{(n)}‖_2`, and
`τ_γ τ_{γ'} = 0` if the excited sets meet, in particular `τ_γ² = 0`. Hence

`Φ := e^{a†(T)} |o⟩ = ∏_γ (1 + τ_γ) |o⟩ = ∑_F τ^F |o⟩`, `F` the finite sets of polymers, `τ^F = ∏_{γ ∈ F} τ_γ`.

Call `F` *connected* if the graph on `F` in which `γ, γ'` are joined when `J(γ) ∩ J(γ') ≠ ∅` is connected. Every `F` is the disjoint union of its connected components, and the sets `J(C) = ⋃_{γ ∈ C} J(γ)` of different components `C` are disjoint. Put `n(C) = ∑_{γ ∈ C} n(γ)`.

The family of polymers is infinite, since `n` is not bounded. Restrict it to `n ≤ n₀` with `n₀ ≥ M`. The truncation below does not depend on `n₀`, the bounds are uniform in `n₀`, and the restricted `Φ` converges to `Φ`. So the lemmas of section 3 are needed for finite families only.

**The truncation.** `Φ_M := ∑ τ^F |o⟩` over the `F` all of whose components have `n(C) ≤ M`.

## 3. The error

**Lemma 1.** `Φ_M = G Φ` with `‖G - 1‖ ≤ exp(∑_{C connected, n(C) > M} ∏_{γ ∈ C} 2 w_γ) - 1`.

*Proof.* Let `g(F) = 1` if all components of `F` have `n ≤ M`, and `0` otherwise, and let `ĝ(F) = ∑_{F' ⊆ F} (-1)^{|F \ F'|} g(F')`, so that `g(F) = ∑_{F' ⊆ F} ĝ(F')`. Put `G = ∑_F ĝ(F) τ^F`. As `τ_γ² = 0`, `G ∏_γ (1 + τ_γ) = ∑_F (∑_{F' ⊆ F} ĝ(F')) τ^F = ∑_F g(F) τ^F`.
A component of a subset `F'` lies in a component of `F`, so `g` and `ĝ` are products over the components of `F`. If a component `C` has `n(C) ≤ M`, then `g = 1` on all its subsets and `ĝ(C) = 0`. So `ĝ(F) = 0` unless all components of `F` have `n > M`, and always `|ĝ(C)| ≤ 2^{|C|}`. The sum over sets of
such components is at most the exponential of the sum over one. ∎

**Lemma 2.** Let `v_γ ≥ 0` and `β ≥ 0` with `∑_{γ : e ∈ J(γ)} v_γ e^{4 n(γ) β} ≤ β` for every link `e`. Then `∑_{C connected, e ∈ J(C)} ∏_{γ ∈ C} v_γ ≤ e^β - 1` for every `e`.

*Proof.* By induction on the largest number of polymers in `C`. Let `B ≠ ∅` be the set of the `γ ∈ C` with `e ∈ J(γ)`. Every component of `C \ B` meets a link of some `J(γ)`, `γ ∈ B`; choose one. Different components are at different links, since their `J` are disjoint. So the sum is at most
`∑_{B ≠ ∅} ∏_{γ ∈ B} v_γ ∏_{f ∈ J(γ)} (1 + (e^β - 1)) ≤ ∑_{B ≠ ∅} ∏_{γ ∈ B} v_γ e^{4 n(γ) β} ≤ e^β - 1`. ∎

*The numbers.* Let `e ∈ J(I)`, with `n` the order. Some `e' ∈ I` is at most `n` steps from `e`, a step going from a link to a link of a common plaquette. There are at most `(3d + 1)^n` such `e'`. By (1), `∑_{γ : e ∈ J(γ)} w_γ x^{n(γ)} ≤ (1/8) ∑_n (x ρ (3d + 1))^n`. Take `β = 1/8` and
`v_γ = 2 w_γ λ^{n(γ)}`. The hypothesis of Lemma 2 holds if `q = e^{1/2} λ ρ (3d + 1) ≤ 1/3`, and `λ = 1/(5 ρ (3d + 1))` is sufficient, since `3 e^{1/2} < 5`. This is the `λ` of the claim. Since `e^{1/8} - 1 < 1/7`, the sum in Lemma 1 is at most `K λ^{-(M+1)}/7`.

With `M + 1 = ⌈log(K/ε)/log λ⌉` (and `M = 0` if this is `0`) one gets `‖Φ_M - Φ‖ ≤ (e^{ε/7} - 1) ‖Φ‖ ≤ (ε/6) ‖Φ‖`. So `Ψ = Φ_M/‖Φ‖` is within `ε/6` of the normalized ground vector at the cutoff `h`. For large `h` that vector is within `ε/2` of `Ω` up to a phase, by the gap. The numbers of states in the
network below do not depend on `h`.

## 4. The network

Group the terms of `Φ_M` by the sets `J(C)`. For a set `J` of links let `K_J` be the function of the configurations, excited in `J` only, given by `∑ τ^C |o⟩` over the connected `C` with `J(C) = J` and `n(C) ≤ M`. Then

`Φ_M(x) = ∑ ∏_i K_{J_i}(x|_{J_i})`, the sum over the sets `{J_1, …, J_r}` of pairwise disjoint `J_i`, with `x` in the vacuum outside `⋃ J_i`.

A *label* is a pair `(J, y)` with `K_J(y) ≠ 0`. A link `e` carries either no label and is in the state `o`, or a label with `e ∈ J`, and is in the state `y_e`. The tensor of a vertex checks, for the links at the vertex: if one has the label `(J, y)`, then all of those that are in `J` have this label. Every `J` is connected through vertices, so the
assignments that pass are exactly the sets of labels with pairwise disjoint `J`. The factor `K_J(y)` is put at the first link of `J` in a fixed order. No tree is needed.

*The bond dimension.* `J` is the union of a connected set of at most `M` plaquettes, one of which contains `e`. A plaquette has at most `4(d - 1)` neighbours, so there are at most `d ∑_{m ≤ M} (4e(d - 1))^{m-1} ≤ (4ed)^M` sets `J` (the number of connected sets of `m` vertices that contain a given one, in a graph of degree at most `δ`, is
at most `(eδ)^{m-1}`). The configuration `y` lives on at most `4M` links and has total height at most `4M`. With `z = 1/(2N² + 1)` the number of these is at most `z^{-4M} (1 - z)^{-2N²·4M} ≤ (e (2N² + 1))^{4M}`. Together with "no label" the bond dimension is at most `1 + b^M ≤ 1 + (K/ε)^w`. ∎

*Gauge invariance.* A gauge transformation is a product of unitaries on the links that fix `o` and preserve the heights. It commutes with every step of the recursion for `T^{(n)}`, so every `P_I T^{(n)}` is invariant. `J(γ)` depends on `I` only. So all `K_J`, and `Φ_M`, are invariant, and no projection is needed. That the tensors can be chosen
symmetric is then `LGT.PEPS.exists_isSymmetric_of_gaugeOp_eq`, with a factor `|K|²` in the bond dimension, `K` the states of a link of height at most `4M`; this factor is a power of `log(K/ε)`.

## Literature

For Gibbs operators `e^{-βH}` of local spin Hamiltonians on graphs, arXiv:1406.2973, section "Poly(N) bond dimensional approximation" (`Intro_v4.tex`, lines 464–568), truncates a cluster expansion to clusters of size at most `L = O(log K)`, with the error `exp(K x^L/(1 - x)) - 1` (theorem `thm:kliesch`,
lines 488–493, which it quotes from other work), and codes the result as a tensor network by giving every edge the cluster to which it belongs, with the consistency checked at the vertices. Lemma 1, with its Möbius transform, and the network of section 4 are of the same kind. The bond dimension there is
`N^{O(β)}`; for ground states the paper obtains `N^{O(log N)}`, under a condition on the density of states (lines 461 and 130). What differs here: the expansion is that of the dressing of a ground vector, so that the bound is polynomial at zero temperature; the links have infinitely many states and the electric energy is
unbounded; and the order of the expansion controls the total height of a cluster. Two short searches of the web found no statement of this kind for a lattice gauge theory. Ground states of weakly perturbed product states of spins, for which the same argument works, were not searched for in detail.

## 5. What did not work

- *Truncating the load of each link separately.* The first plan was to drop the families in which the polymers through some link have total size more than `CR`, with a bound for each link by Cauchy's estimate. The bound for one link is right. But the parts of `Φ` for different links are not orthogonal, and are not a partition: to write "the load is at most `CR` at every
  link" as a sum of errors, one needs the norm of a vector with constraints at all previous links, and the products of the single projections lose a factor for each link. Lemma 1 avoids this: the constraint for all links together is multiplication by an operator `G` near one.
- *A bound by the sum over all families*, `∑_F ∏ w_γ`, instead of `G Φ`: it is exponential in the volume compared with `‖Φ‖`.
- *Labels for the single polymers*, with trees: possible, but a link carries several labels. With the components a link carries at most one.

The constants are not optimized. `(3d + 1)^n` for the number of links within `n` steps is exponential, while on a hypercubic lattice it is a polynomial in `n`; this would replace `3d + 1` in `λ` by a constant near one, at the cost of a prefactor.

*A check by computer.* For 300 random systems of 8 polymers on a ring of 7 links, with one excited state for each link, the bound of Lemma 1 holds (the left side is at most 0.25 of the right side), and so does that of Lemma 2 where its hypothesis holds.

## 6. Lean

| Step | Declaration |
|---|---|
| Lemma 2, for any finite family of finite sets | `ManyBody.sum_connected_prod_le` |
| Lemma 1, in a commutative ring with a seminorm | `ManyBody.exists_mul_eq_truncated_sum` |
| The coefficients `T^{(n)}` and (1) | `LGT.ProductVacuum.IsWeakPerturbationIn.hasSum_dressingCoeff`, `LGT.ProductVacuum.IsWeakPerturbationIn.excSiteNorm_dressingCoeff_le` |
| (2), the excited links and the total height | `LGT.ProductVacuum.IsWeakPerturbationIn.exists_cover_of_dressingCoeff_ne_zero`, `LGT.YangMills.IsLinkBasis.sum_height_le_of_dressingCoeff_ne_zero` |
| The error of the truncation | `LGT.ProductVacuum.norm_truncatedVacuum_sub_le` |
| The truncated vector as a sum over disjoint clusters | `LGT.ProductVacuum.truncatedVacuum_eq` |
| Its invariance | `LGT.ProductVacuum.IsWeakPerturbationIn.mulVec_truncatedVacuum` |
| The network, and the count of the labels | `LGT.PEPS.gpeps_eq_clusterSum`, `LGT.PEPS.exists_gpeps_eq_truncatedVacuum` |
| The theorem without a cutoff | `LGT.YangMills.IsLinkBasis.exists_groundVector_network` |
| A basis of eigenvectors of `E²` adapted to the degree, and the count | `ManyBody.exists_orthonormal_eigenbasis_filtered`, `ManyBody.finrank_pow_le`, `LGT.YangMills.exists_isLinkBasis_degree` |
| `SU(N)`, the hypercubic lattices, `SU(2)` in three dimensions | `LGT.YangMills.exists_groundVector_network_specialUnitary`, `LGT.YangMills.exists_groundVector_network_hypercubic`, `LGT.YangMills.exists_groundVector_network_su2` |
| Symmetric tensors | `LGT.YangMills.exists_groundVector_symmetricNetwork_specialUnitary`, `LGT.YangMills.exists_groundVector_symmetricNetwork_hypercubic` |

Differences from the text. In Lean the orders larger than `M` are put into one polymer for every set `I`, so that the family is finite and no limit `n₀ → ∞` is needed. The numbers of the states are bounded by those of degree at most `h`, `C(h + 2N², 2N²)`, instead of those of degree exactly `h`; this
gives `z = 1/(2N² + 2)`, `Z = e` and the constant `b` above.

*Symmetric tensors.* The network of order `M` lives on the states of degree at most `4 M`, of which there are at most `(4M + 1)^{2N²}`, and they are invariant under the translations. So the bond dimension is multiplied by `(4M + 1)^{4N²}`, with `M = ⌈log(K/ε)/log λ⌉ - 1`.

*Open*: the infinite volume.

## 7. Heavy fermions: the signs (in Lean)

**In Lean.** The expansion of sections 1–3 holds for every exchange factor `σ`, if the terms are local for `σ` and preserve a charge whose neutral configurations are central, for fermions the parity: the bound of the error (`LGT.ProductVacuum.norm_truncatedVacuum_sub_le`),
the form as a sum over disjoint clusters with the factor `familyFactor` of their order (`truncatedVacuum_eq`), and the bounds for the clusters (`clusterFun_ne_zero`). The statements for `σ = 1` are cases of these, not separate theorems. **The network is in Lean as well**: for terms that act on sets of sites connected
by the bonds of a graph, the truncated expansion is the state of a fermionic projected entangled pair state on this graph, with even tensors, a tensor at every site that depends on the states of this site only, and a bond space of dimension at most `4 (1 + 2 (e k d Z^k / z^r)^M)`
(`LGT.FermionicPEPS.exists_projectedState_eq_truncatedVacuum`, from `projectedState_clusterTensor` for any sum over disjoint clusters). 

**The theorem** (`LGT.YangMills.exists_groundVector_fermionicNetwork_specialUnitary` in `LGTLean/Examples/CompactGroupFermionExpansionPEPS.lean`; for a compact group of matrices `LGT.YangMills.IsLinkBasis.exists_groundVector_fermionicNetwork`). Let `N ≥ 2`, let the masses, of either sign, satisfy `|m_v| ≥ M₀ > 0`, let `|t_e| ≤ t₀`, `lam > 1`, and

`23040 e d² N² max(1/(2g²), t₀) lam ≤ min(M₀, (g²/2) C_F)`.

Then the Hamiltonian of `SU(N)` with fermions, without a cutoff and on any finite lattice, has a normalized gauge-invariant ground vector `Ω` with a gap on all states, and for every `0 < ε ≤ 1` a vector within `ε` of `Ω` is a multiple of the state of a fermionic projected entangled pair state
on the links and vertices with a bond space of dimension at most `4 (1 + 2 (K/ε)^w)`, `w = log(128 e⁹ d 256^N (N²+1)⁴) / log lam`, `K` the number of links and vertices, `d` the number of terms at a site, a plaquette counted at its links and vertices. `SU(3)` is included; no element of the group has to act as the parity of the fermions.

**The vector near `Ω` is gauge invariant**, for `SU(N)` and for every compact group of matrices. A gauge transformation is a product of matrices on the sites that preserve the parity at every vertex, because the charges commute with the parity of the fermions. So it does not change the exchange factor and is an endomorphism of the algebra of excitations, `W a†(T) = a†(W T) W`
(`LGT.ProductVacuum.ofMatrix_piKronecker_mul_creation`, for every exchange factor `σ` with `σ.IsPreservedBy w`), and fixes the truncated expansion (`LGT.ProductVacuum.IsWeakPerturbationIn.mulVec_truncatedVacuum`). The statement without a cutoff, for any family of product symmetries whose matrices have finite blocks, is `LGT.LocalCutoff.IsProductSymmetry.apply_truncatedVacuum`; the gauge transformations are such a family
(`LGT.YangMills.MatterSites.IsFermionMatter.isProductSymmetry_gaugeL2`, `exists_finset_blocks`).

**On the hypercubic lattices** of dimension `D ≥ 2`, open for `L ≥ 1` and periodic for `L ≥ 2` (`LGT.YangMills.exists_groundVector_fermionicNetwork_hypercubic`): `d = 2 D²`, so the condition is `92160 e D⁴ N² max(1/(2g²), t₀) lam ≤ min(M₀, (g²/2) C_F)` and the bond space has dimension at most `4 (1 + 2 ((D+1) L^D/ε)^w)`, `w = log(256 e⁹ D² 256^N (N²+1)⁴) / log lam`.
The number `d` follows from the numbers of links at a vertex and of plaquettes at a link, because a closed path that uses no link twice has at least two links at each of its vertices (`LGT.Lattice.Path.two_le_card_filter_ends`).

*Not proved:* that the tensors can be chosen covariant under the gauge group; only the state of the network is shown to be invariant. The constants are not optimized. No search of the literature for this statement was made.

Let the sites be the vertices, with fermions, and the links, with the gauge field. **The graph of the network** has these sites as its vertices: a site is a vertex or a link of the lattice, and a bond of the network is a half link, between a link and one of its two ends. So the trees below are trees in this graph. Let the dressing be a function on configurations of even fermion number. Then the creation operators `a†(T)` of its parts commute, every cluster `J` with a configuration `y` gives an operator of even parity, `K_J(y) a†_y`, and
`Φ_M = ∑ ∏_i (∑_y K_{J_i}(y) a†_y) |o⟩`, the sum over the sets of pairwise disjoint clusters. The question is whether this is a *fermionic* tensor network with even tensors.

**Claim.** It is, with the labels of section 4 as a graded bond space of the same dimension. If the bond space has to be the Fock space of virtual modes, as in the library, the dimension grows by a factor of at most four (below). The Gauss law is not used, so that `N` may be odd.

*Proof.* Choose for every cluster `J` a spanning tree of the graph of its sites, depending on `J` only, and let `p_v(y)` be the parity of the fermion number of `y` at the site `v`, zero if `v` is a link of the lattice. For an edge `e` of the tree let `q_e(J, y)` be the sum of the `p_v` on one side of `e`. As `∑_v p_v = 0`, the side does not matter, and
`p_v + ∑_{e ∋ v} q_e = 0` for every site, by comparing the sides of the edges at `v`. Give the label `(J, y)` the parity `q_e(J, y)` on the edges of the tree and zero on the other edges, and "no label" the parity zero. Then the tensor of every site is even. For a link of the lattice `p_v = 0`, so the parities on its two bonds are equal: the tensors on the links are even as well. The contraction of the
tensors of one cluster in the fixed labels `(J, y)` is a product of one fermion operator for each site and of pairs of virtual fermions for the edges; it equals `± a†_y`, with a sign `η(J, y)` that depends on `(J, y)` and the order conventions only. Put the weight `η(J, y) K_J(y)` at the root of `J`.
The contracted clusters are even, so they commute, and there is no sign between different clusters. ∎

The parity `q_e` is a function of the label at `e`. This is the reason why the bond dimension does not change. For the construction from the Gauss law the parity at `e` has to be a function of the state of the link, which fails for odd `N`; here it is not needed.

How the proof in Lean uses the networks of `LGTLean/States/PEPS/Fermionic/`:

- *The bond space.* There a bond is a set of virtual modes, with the same modes on every edge. A label has to be encoded as a subset with the prescribed parity. For `q` labels this needs `2^(m-1) ≥ q` for `m` modes, so `2^m < 4 q` for the least such `m`.
- *The sign `η`.* The sign of a term is a product over pairs of interlaced odd edges and one sign for each vertex. The part from pairs inside one cluster depends on `(J, y)` only and can be divided out at the root.
- *Two clusters.* **Done.** The sign has also pairs of interlaced edges from two different clusters. For parities `q`, `q'` of the edges without a common vertex their number is, modulo two, the number of pairs `u < v` of sites with odd parity of `q` at `v` and of `q'` at `u` (`LGT.Lattice.sum_interlaced_eq`). Neither parity has to be even for this.
- *Connected clusters.* A plaquette acts on its four links only, and these are connected through vertices that are not sites of the term. Then two disjoint clusters can have a common vertex in their trees. In Lean the supports have to be connected by the bonds (`LGT.FermionicPEPS.IsSiteConnected`). For a plaquette this means to add its four vertices to the support, with larger constants in the condition of weak coupling.
- *The gauge field.* The physical index of these networks consists of fermion modes. The states of the links enter as a tensor for each configuration of the links, and the sites that are links have no fermion modes.
