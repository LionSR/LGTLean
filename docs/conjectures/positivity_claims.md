# Claims of positive weights

Search of 2026-12-26 for statements that a representation of a lattice gauge theory has positive weights or
no sign problem. It covered `hep-lat` abstracts and the TeX sources of about 60 papers on dual, flux, subset, fermion
bag and tensor network formulations. It is not complete. Line numbers refer to the TeX sources on arXiv. Nothing
on this page is formalized, except where a separate record is named.

## Two-flavor lattice QCD at strong coupling in continuous time

**The claim.** P. Pattanaik and W. Unger, arXiv:2212.11328, abstract, lines 44–46: "We have extended this
formalism to two flavors, and after a resummation, there is no sign problem both for non-zero baryon and isospin
chemical potential." Line 477: "The simulations are sign-problem free." The same authors, arXiv:2112.11875, line
164: "We will argue that in the strong coupling limit, the Nf=2 formulation remains sign problem-free"; line
526: "Some matrix elements are negative, but in the combination of a closed charged meson loop the total weight
remains positive." The argument given is the diagonalization of the static lines and examples of matrix elements.

**The model.** The Hamiltonian is `H = (1/2) ∑_{⟨x,y⟩} ∑_i (J_i⁺(x) J_i⁻(y) + J_i⁻(x) J_i⁺(y))` with four pion charges
`i`. A configuration consists of a baryon number `B_x` at each site and a time-ordered list of pion exchanges. After the
sum over the internal states its weight is, up to a positive factor, the product over the sites of
`tr_{B_x}(J ⋯ J)`.

**Identification of the operators.** A site carries fermions with four flavor labels `u, d, u', d'` and `N_c` colors. Its
color singlets with `N_c k` fermions form the representation of `SU(4)` with a rectangular Young diagram of `k` rows and
`N_c` columns, and `B = k - 2` up to sign. For `N_c = 3` the dimensions are `1, 20, 50, 20, 1`, in sum the 92 states of the
source. The eight operators are `J = E_{ab} / √N_c`, `E_{ab} = ∑_c ψ†_{ac} ψ_{bc}`, with one primed and one unprimed label.
They have the matrix elements `1, 2/√3, 1` of the source for one pion charge. Independent check: the Haar and
Grassmann integrals of a single site of staggered fermions with eight time slices and two or four
insertions `χ̄_f χ_g(t)` agree with the traces of the `E_{ab}` in the sectors `B = -1, 0, 1`: for `SU(2)` in six sequences, for `SU(3)` in
the two below, each at two placements in time.

**A negative weight.** Take two neighboring sites, `x` with `B = 1` and `y` with `B = 0`, and four exchanges with the
operators `E_{du'}, E_{u'u}, E_{d'd}, E_{ud'}` at `x`, in this order, and their transposes at `y`. For `SU(3)` the traces are `8`
and `-75`, so the weight is `-600/81`. For `SU(2)` they are `1` and `-12`.

The sign does not disappear in the sum over the baryon numbers of both sites at fixed exchanges. For the operators
`E_{d'd}, E_{du'}, E_{u'u}, E_{ud'}` at `x` the traces for `k = 1, 2, 3` are `1, -40, 36` at `x` and `36, -40, 1` at `y`, and
the summed weight is negative for `μ_B/T = 0.1` and larger values. In random samples with three or four sites the
summed weight was negative in some configurations already for `μ_B = 0`.

**Without baryons** all weights are nonnegative; this is proved, together with a rule for the sign of every weight.

**Status.** Refuted, with proofs in Lean on the identification above. See `strong_coupling_two_flavors.md`, also for the
size of the effect.

## Center subsets in one-dimensional QCD with several flavors

**The claim.** J. Bloch, F. Bruckmann, T. Wettig, arXiv:1307.1416, section "Larger N_f", lines 795–802: "there is no
general argument for the positivity of these real subset weights for arbitrary number of flavors. In fact, we found
that the subset weights are only strictly positive for small enough N_f. … This first happens for N_f ≈ 5.11 at μ ≈
0.96 and for the subset containing the Polyakov loop with eigenvalues (1,-1,-1)." Summary, lines 1183–1184: "For
N_f=2,…,5 the real parts of the subset weights are still positive." The source proves `N_f = 1` and states an
analysis for `N_f = 2`. arXiv:1310.6645, line 201, repeats the threshold as a fact.

**As a theorem.** For `P ∈ SU(3)`, real `μ`, `A ≥ 2` and `N_f = 1, …, 5`,
`Re ∑_{k=0}^{2} det(e^{μ} ω^k P + e^{-μ} ω^{-k} P† + A)^{N_f} > 0`, `ω = e^{2πi/3}`; for `N_f = 6`, `A = 2`, `P = diag(1,-1,-1)` and
`μ = 0.96` the sum is negative.

**Numerical test.** Minimization of the sum divided by the sum of absolute values gives `0.605`, `0.335` and `0.034` for
`N_f = 3, 4, 5`, the last two at `P = diag(1,-1,-1)` up to a center element, `A = 2`, `μ = 0.962`, and `-0.270` for `N_f = 6`. So
the claim appeared to be true, and `N_f = 5` is close to the boundary.

**Status: proved in Lean** (`LGTLean/Models/SubsetMethod/`), for `N_f = 1, …, 5`, with the Haar average not involved: the
statement is pointwise in `P`.

| Statement | Declaration |
|---|---|
| The determinant in the eigenvalues of `P`; the two inequalities for `tr P` | `diracDet_eq_prod`, `neg_le_re_cube`, `deltoid_le` |
| The weight `σ(Ω_P)` | `subsetWeight` |
| `σ(Ω_P)` as a polynomial | `subsetWeight_eq` |
| `σ(Ω_P) > 0` for `N_f ≤ 5`, all `P ∈ SU(3)`, all real `μ`, all masses | `subsetWeight_pos` |
| `σ(Ω_P) = -193393034` for `N_f = 6`, zero mass, `P = diag(1,-1,-1)`, `cosh(3μ/T) = 9` | `exists_subsetWeight_neg` |

*Proof.* The weight is a polynomial in `A`, `cosh(3μ/T)`, `|tr P|²` and `Re (tr P)³`. Shifted to the corner `A = 2`,
`cosh(3μ/T) = 1`, and with the slack of the inequality for `Re (tr P)³` as a variable, it has only nonnegative coefficients
for `|tr P| ≥ 1` and, in the Bernstein form, for `|tr P| ≤ 1`. For `N_f = 5` one part is a quintic in
`cosh(3μ/T) - 1`, which is a sum of a square and positive terms. The positive factor `2^{-3 N_t N_f}` of the source is left
out. The threshold `5.11` for fictitious noninteger `N_f` is not treated.

## Scalar QCD at strong coupling with more than three flavors

**The claim.** F. Bruckmann, J. Wellnhofer, arXiv:1710.08243, abstract, line 25: "For higher flavor number we analyse
examples for a potential sign problem in the baryon sector and conjecture that all weights are positive upon exploring
the current conservation of each flavor." Line 243: "In our opinion, these examples point at the positivity of all
diagrammatic weights even for N_f > 3, when flavor dependent constraints, i.e., the conservation of each flavor current,
are used at all sites. … Using these finer constraints means to break down the flavor-summed exponents {j,…,n̄} into
flavor-dependent exponents through multinomials." The source proves positivity for `N_f ≤ 3`. A search in December 2026
found no later paper that settles the question; it was not exhaustive.

**Status: refuted in Lean for flavor-dependent exponents and every `N_f > 3`; open for flavor-summed exponents and
`N_f ≥ 5`.**

| Statement | Declaration |
|---|---|
| The weight with all factors, for configurations with baryons and mesons `X` | `resolvedWeight` |
| `N_f ≥ 4`: a negative weight on a `3 × 3` block, one baryon and three mesons | `resolvedWeight_ring_neg` |
| `N_f ≥ 5`: a negative weight on a plaquette, two baryons and no mesons | `resolvedWeight_plaquette_neg`, `weight_plaquette_neg` |

The files are `LGTLean/Models/DualWeights/ScalarBaryons.lean` and `ScalarMesons.lean`. Both hold for every mass and chemical potential.

**The example for `N_f ≥ 5`.** Two baryons run around one plaquette. Their flavors are `125, 345` on the first link, `135, 245` on
the second and `145, 235` on the last two. After the integration over the scalar fields the weight is negative, for every
mass. There are no mesons, and every flavor current is conserved.

*Proof.* The products `a = d₁₂₅ d₃₄₅`, `b = d₁₃₅ d₂₄₅`, `c = d₁₄₅ d₂₃₅` satisfy the Plücker relation `a - b + c = 0` and have the
same norm. So `⟨a,b⟩ = ⟨b,c⟩ = D/2` and `⟨c,a⟩ = -D/2`, and the weight is `-D⁴/8` up to a positive factor. An exact computation with
unit Gaussian weight gives `D = 48`.

**The weight in the source.** Equation `partition_function_dual`, lines 113–125: a configuration is a set of exponents
`j, k, l, n, n̄` on every link. Its weight is the integral over the scalar fields with the factor `exp(-(m² + 2d) ∑ |φ|²)` of
the product over the links of `2 α^{3(n-n̄)} X^j Y^k Z^l Δ^n (Δ^*)^{n̄} / (g₁! g₂! j! k! l! n! n̄!)`, with `g₁ = k + 2l + n + n̄ + 1` and
`g₂ = j + 2k + 3l + n + n̄ + 2` (lines 105–108). By lines 157–165, `Δ = (1/3!) ∑ d_{fgh}(y) d_{fgh}(x)^*` over ordered triples,
that is, the sum over sets of three flavors with coefficient one. The multinomial expansion of `Δ^n / n!` gives the
flavor-resolved weights with the factors `1 / ∏ n_{fgh}!`.

For the example above every link has `n = 2` with two different sets of flavors, so the link factor is `2 / (3! 4!) = 1/72`. With
the normalized measure and `m² + 2d = 1` the weight is `24 · 24 · 48 · (-24) / 72⁴ = -2/81`, by exact integration of the monomials.

**The example for `N_f ≥ 4`.** Take a block of `3 × 3` sites. One
baryon runs around the eight outer sites. Three mesons `X` connect the center with three of its neighbors, and carry the
flavors `(3,4)`, `(2,3)`, `(4,2)`, so that the baryon changes from `123` to `124` to `134` to `123`. The integrals are `6, 6, -6` at these
three neighbors, `3` at the center and `6` at the five other sites, with the product `-5038848`. The link factors are positive. The
examples in the source have two changes of flavor, where the signs cancel.

**Flavor-summed exponents: open, and probably positive.**

- Mesons do not matter for the sign. With `Φ` the matrix of the fields of a site, `X, Y, Z` depend on `Φ Φ†` only, and the
  determinants factor into a positive function of `Φ Φ†` and a part that depends on the flavor rotation. The sign is that of
  a closed network. Its lines carry `Λ³ℂ^{N_f}`, and at a site with `p` incoming and `p` outgoing baryons it has the projector on the
  representation of `U(N_f)` with `p` columns of length three.
- For `N_f = 4` this projector is the symmetrizer on `p` copies of `ℂ⁴` up to duality, and the network is a sum of positive
  terms. So the conjecture holds for `N_f = 4` in this reading. This is a proof on paper, not in Lean.
- For `N_f ≥ 5` no negative network was found, for `N_f = 5, 6`, `p = 2, 3` and up to eight sites, also with a search that
  minimizes the value. The smallest value found is the dimension of the representation, for a ring with double links.
- An induction that removes one flavor at a time does not work directly: after the first step the lines have different
  lengths, and the projector at a site is no longer determined by the types of its lines.

**Open conjecture (from the computations here).** Let `Γ` be a finite directed graph without loops in which every site has
two incoming and two outgoing links; several links between two sites are allowed. For `N ≥ N_c` let
`I_Γ(N) = E ∏_{x→y} det(Φ_y Φ_x†)`, where the `Φ_x` are independent `N_c × N` matrices of standard complex Gaussian variables.
This is a polynomial in `N`. *Conjecture:* written as a polynomial in `N - N_c` it has only nonnegative coefficients.

It would imply that the weights with flavor-summed exponents are nonnegative if at most two baryons pass through every
site. For one passing baryon this is elementary. Cases computed, all in agreement, by the exact sum over Wick contractions for
randomly chosen connected graphs:

| `N_c` | Sites | Graphs | Different polynomials |
|---|---|---|---|
| 3 | 2, 3, 4 | 1, 3, 10 | 1, 2, 4 |
| 2 | 3, 4, 5, 6 | 3, 37, 57, 25 | 2, 5, 11, 15 |

No proof is known to us, and no work on it is planned.

## Vertex functions of the principal chiral model

**The claim.** P. V. Buividovich, A. Davody, arXiv:1705.03368, line 1712: "An important property of the vertex functions is
that they are positive for all values of q₁, …, q_{2v+1}. While we don't have an explicit proof of this statement, in our
Monte-Carlo simulations with over 10¹⁴ Metropolis updates in total we have explicitly checked that the values of vertex
function were always positive." The definition is in line 1690; for small momenta the source proves it in an appendix.

**Status: proved in Lean** (`LGTLean/Models/DualWeights/ChiralModelVertex.lean`: `vertex_eq`, `vertex_pos`), for every number of
legs, every dimension and every bare mass `m₀ ≠ 0`; in the source `m₀² = λ/4`.

*Proof.* With `S_j = q₁ + ⋯ + q_j` and `S₀ = 0` the vertex function is
`m₀² + ∑_μ |∑_{j=0}^{2v+1} (-1)^j exp(i S_{j,μ})|²`. This follows from `4 sin²(x/2) = 2 - 2 cos x`, and from the fact that an
alternating sum of an even number of ones vanishes. A search in December 2026 found no published proof; it was not
exhaustive. The expansion itself keeps its sign problem, from the signs `(-λ/8)^v` of the orders.

## Decoupling operators for `SU(N)`: are they independent?

**The question.** G. Gagliardi, W. Unger, arXiv:1911.08389, line 455: "For SU(N) the situation is not completely clear as
we could not prove that the Decoupling Operators corresponding to the SU(N) contributions (non-zero q) are independent.
The question whether the complexity can be reduced using a different parameterization is thus still open." The operators
`P^ρ` are defined in `DecouplingOperators`, and their number `n_ρ` in `numberOfOperators` (line 298).

**Answer: they are dependent**, and the number of terms can be reduced, for `N ≥ 2`, `q ≥ 1` and `(q, p) ≠ (1, 0)`.
**Status: proved in Lean** (`LGTLean/Models/DualWeights/DecouplingOperators.lean`), except for the formula at the end.

| Statement | Declaration |
|---|---|
| The operators `P^ρ`, for all `N, q, p`; the partitions `(α, β)` | `operator`, `Partition` |
| The relation, for all coefficients | `sum_operator_moved` |
| The operators are linearly dependent | `not_linearIndependent` |
| `∑_ρ P^ρ P^ρ` can be written with fewer terms | `exists_fewer_terms` |
| The smallest number of terms is the dimension of the span of the operators | `isLeast_terms` |
| For `q = p = 1` it is `N`, with `N + 1` operators; for `SU(3)` `3` and `4` | `isLeast_terms_one`, `card_partition_one` |

*Proof.* Exchange the `N` indices of a block and one more index. The alternating sum of the `N + 1` operators is
antisymmetric in `N + 1` indices with `N` values, so it vanishes. For `q = 2, p = 0, N = 2` the relation is
`ε₁₂ε₃₄ - ε₁₃ε₂₄ + ε₁₄ε₂₃ = 0`.

**The smallest number in general (on paper, not in Lean).** The operators span the invariants of `SU(N)` in the tensor
product, so by Schur–Weyl duality the smallest number is `∑_λ f_λ f_{λ + (q^N)}`, over the partitions `λ` of `p` with at most `N`
parts. This was compared with the rank of the tensors in nine cases, all in agreement. The last column of the table is
this number for six of them.

| `(N, q, p)` | `n_ρ` in the source | Rank of the operators = smallest number |
|---|---|---|
| (2, 1, 1) | 3 | 2 |
| (2, 1, 2) | 12 | 5 |
| (2, 2, 1) | 15 | 5 |
| (3, 1, 1) | 4 | 3 |
| (3, 1, 2) | 20 | 11 |
| (3, 2, 0) | 10 | 5 |

## Others

| Claim | Source | Remark |
|---|---|---|
| "for `2³`, `2²×4`, and `2⁴` lattices the product `Z_3` subsets always give positive weights (as was verified on samples of 200 configurations)" | arXiv:1310.6645, line 272 | Proved for `N_t = 2` in arXiv:1508.03522. For `2² × 4` the counterexample in `center_subsets.md` applies at small mass |
| Dual weights of Polyakov loop models with static quarks "appear to be strictly positive" | Borisenko, Chelnokov, Voloshyn, arXiv:2005.11073, line 48 | The text gives the reason: products of Littlewood–Richardson coefficients and Schur functions of positive arguments |
| Baryon bag determinants are positive | Orasch, Chandrasekharan, Gattringer, Törek, arXiv:1910.09249, line 151 | Argument in arXiv:1802.09417 |
| The first thousand `SU(2)_k` and Laughlin theories violate the spectral criterion for sign-free Hamiltonians | arXiv:2005.05343, line 475; arXiv:2005.05566, line 1688 | Proved for all members in Lean, see `modular_spectrum.md` |
| "Every sign-free bosonic non-Abelian topological order is compatible with time-reversal symmetry" | arXiv:2503.21925, near line 475 | A conjecture; open, not examined further |
| Complex `Z_N` and `PT`-symmetric models: "each universality class contains at least one model with a manifestly positive representation" | arXiv:2110.14009, line 206 | A conjecture, too general to be a precise statement |
| Complex fermion bags nearly cancel and simple bags dominate | Chandrasekharan, Li, arXiv:1008.5146 | A belief about sizes, not about a sign |
