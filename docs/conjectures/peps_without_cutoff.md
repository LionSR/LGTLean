# PEPS of polynomial bond dimension for a gauge theory without a cutoff: a plan

**Status, 2026-12-25: proved in Lean**, with the error `3/(2 L)`: (P′), a gauge-invariant PEPS, given the gap, and (P″), for `SU(N)` at strong coupling, without a
hypothesis on the gap; and both with commuting matter. See "What is proved". For the literature see the last section. The order of the sections is that of the plan.

## What is proved

`Examples/CompactGroupPEPS.lean`.

- `LGT.YangMills.IsLinkBasis.exists_hasInvariantPEPS_of_physical_gap`: (P′). `L ≥ 2`, `Ω` gauge invariant with `H Ω = E₀ Ω` and a gap `Δ` on the gauge-invariant
  algebraic states (**hypothesis**). Then `HasInvariantPEPS b s A w (3/(2 L)) Ω`: a unit vector `χ` within `3/(2 L)` of `Ω`, on the states `s` of a link with
  `E² ≤ C ⌈log (L + h₀)⌉²`, invariant under all gauge transformations at the vertices, is a multiple of the vector of a PEPS on the vertices with bond
  dimensions at most `A L^w`. `C, h₀, A, w` depend on the group and its representation, `a₀, a₁, B, Δ` only. The cutoff is `⌈log (L + h₀)⌉` and not
  `⌈log (3 L)⌉`, so that all `L ≥ 2` are covered. The error is the same without gauge invariance (`exists_hasNearbyPEPS_of_physical_gap`).
- `LGT.YangMills.IsLinkBasis.exists_groundVector_hasInvariantPEPS`: the same at strong coupling, `160 e N B < a₀ c`, without a hypothesis on the gap.
- `LGT.YangMills.exists_hasInvariantPEPS_specialUnitary`: (P″), `SU(N)`, `20 N ≤ g⁴ C_F`.
- **With matter** (`Examples/CompactGroupMatterPEPS.lean`): `LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_gap`, given a gap `Δ` on all states, and
  `exists_groundState_matter_hasGaussPEPS`, at strong coupling and for heavy matter, `320 e N B < Δ₀`, without a hypothesis on the gap. The error is `3/(2 (L + 1))` on the
  `(L + 1) × (L + 1)` square of vertices, `L ≥ 1`. The physical space of a vertex is its matter and its outgoing links. See "With matter".
  From a gap on the gauge-invariant states only and a bound of the electric energy of every link with probability `3/4`, at any coupling: `exists_hasGaussPEPS_of_physical_gap` (`Examples/CompactGroupMatterPhysicalGapPEPS.lean`), see `physical_gap.md`.
- **For any sites at the vertices** (`States/PEPS/SiteApproximation.lean`): `LGT.LocalCutoff.exists_hasNearbySitePEPS` and `HasNearbySitePEPS.exists_invariant`. The theorems
  for the links and for the links with matter are instances.
- `LGT.LocalCutoff.exists_hasNearbyPEPS` (`States/PEPS/PlanarApproximation.lean`): the approximation for planar Hamiltonians on the links with any set of
  states of a link, from a gap on all states.

**Symmetric tensors.** For the pure theory the network can be chosen with tensors on the vertices and links that satisfy the local conditions of Zohar and Burrello, with a polynomial
bond dimension: `LGT.YangMills.IsLinkBasis.exists_hasSymmetricPEPS_of_physical_gap`, `exists_hasSymmetricPEPS_specialUnitary` (`Examples/CompactGroupSymmetricPEPS.lean`). It follows from a general
statement for every compact group and every finite lattice, `LGT.PEPS.exists_isSymmetric_of_gaugeOp_eq` (`States/PEPS/SymmetricTensors.lean`): if the state of any tensors is gauge invariant, it is the state of
symmetric tensors, with bond dimensions multiplied by `|K|²`, `K` the states of a link, without injectivity. The state is its mean over the gauge transformations, and this mean factorizes over the vertices. That the projection onto the gauge-invariant space is a
tensor network is known, arXiv:1405.4811, `gauge_magnets_prx.tex`, lines 479–535 and 620–625. For a *global* symmetry the argument fails for infinite compact groups, since the mean is over one group element.
The representations on the bonds are not decomposed into irreducible ones, and matter is not included in the corollary.

**Limits.** The proofs depend on TNLean's formalization of the approximation for spins. The exponent `w` contains TNLean's congestion number `685013510424821760` as
a factor: this is a statement about polynomial growth and not a practical bound. An exact network has a bond dimension of at most `q^{O(L²)}`,
which is smaller than `A L^w` until `L` is of the order `10⁸` (an estimate). See `area_law_overview.md`. Errors below the order of `1/L` are not treated.

## Target

The setting of `area_law_compact_group.md`: the pure theory of a compact matrix group on the `L × L` square lattice, `a₀ ≤ a_e ≤ a₁`,
`|β_p| ≤ B`, on the untruncated space, and a normalized gauge-invariant ground state `Ω` with a gap `Δ` among the gauge-invariant states.

**(P)** There are `C, c` that depend on the group, `E²`, `a₀`, `a₁`, `B` and `Δ` only, such that for every `L ≥ 2` there is a PEPS on the
vertices, with the two outgoing links of a vertex as its physical space and the states of a link of height at most `h = ⌈log (3 L)⌉`
(electric energy `O(log² L)`), with bond dimension at most `C L^c`, whose normalized vector is within `2/L` of `Ω`, up to a phase.

**(P′)** The same with a gauge-invariant PEPS. **(P″)** For `SU(N)` with `20 N ≤ g⁴ C_F` both without a hypothesis on the gap.

The error `L^(-s)`, or any `ε < 1/L`, is a separate question, see "The error".

## What the present theorem uses

`LGT.PlanarLinks.exists_peps_of_gapped` applies TNLean's `rangePolynomialPEPSApproximation` as a black box, with `q` states of a site
and a bound `J` of all terms, the on-site terms included. **An area law for the von Neumann entropy alone is not the input.** It does not
suffice in two dimensions in general, and TNLean's proof does not claim that it does. The proof uses the state through two properties
only (`TNLean.PEPS.Approximation.hasPEPSApproximation_of_patchSupply`, for any family of unit vectors):

- **(I) decay of information**, `IsAngularScale`: the mutual information of two regions that are separated by an angular sector of width
  `D log L` is at most `L^(-60)`. By `isAngularScale_of_bounds` it follows from
  - **(I1)** `SquareCellInformationBound`: the information of a cell of side `s`, given other cells, with everything at a distance `c s`
    is at most `C₁ (1 + log s)^K`. Source of it: the collar bound and the amplification, that is, the *positive constraints*;
  - **(I2)** `SquareResetBound`: if `I(A : C) ≤ b`, the information of the cores at a depth `C_p (1 + b + log L)` is at most `L^(-p)`.
    Source of it: a Gaussian filter of the doubled Hamiltonian `H ⊗ 1 + 1 ⊗ H`, conjugated by the swap of the two copies on `A`, and
    its locality. The gap of `H` itself is used, not the constraints.
- **(II) patches**, `AdaptivePatchSupply`: on every square of side `u ≤ 20 D log L` the state is in a sum of cylinders over nested squares
  with total dimension at most `C L^c`, up to `L^(-60)`. Source of it: the *area law* for squares, and the *energy* of an optimal
  product of filters on nested squares (`exists_closedSquare_cylinders_of_marginal_closeness`).

So the inputs are the area law, the constraints, and the gap in two more places. The rest of the proof, the geometry and the
compression of the network, does not mention a Hamiltonian.

## Where `q` and `J` enter

With heights `h = O(log L)`, `q` is a power of `log L`: the number of states of a link with `E² ≤ r` is at most `K r^(2N²)`
(`LGT.RepFunctions.exists_card_casimir_le`). The on-site norm is `O(log² L)`.

| Place | Dependence in TNLean | Effect for `q`, `J` like powers of `log L` | Without a cutoff |
|---|---|---|---|
| Prefactor of the bond dimension, `pepsLargeSizePrefactorOf` | a fixed power of `q` and of `D` | a power of `log L`, harmless | nothing to do |
| Sizes `L < L₀`, exact network | `q^(L₀²)` | bounded, if `L₀` does not grow | nothing to do |
| (I2), threshold | `1 + log q` | harmless | nothing to do |
| (I2), width `C_p`, hence `D`, **in the exponent** | the velocity, proportional to `J` | exponent grows like a power of `log L` | the velocity and the swap see the terms on several sites only: **I2, proved** |
| (I1), `C₁`, `K`, **in the size threshold** `exp(max(S, e^K)/D)` | closed forms of `q`, `J` | the condition `L ≥ L₀(q, J)` may fail for every `L` | the bounds of the scan and the amplification have constants without `q` and without the on-site norm: **I1, proved** |
| (II), area law constant, **in the exponent** | closed form of `q`, `J` | grows | `LGT.LocalCutoff.exists_configEntropy_le` |
| (II), filter exponent `κ = √(Δ/(1024 C_E))`, `1/κ` **in the exponent** | `C_E` proportional to `q^(4R(R+1)) J` | exponent grows like a power of `log L` | number of products `N²` in place of `q^(4R(R+1))`, and no on-site terms: **II below** |

**The black box is not enough, not even for `exp (polylog L)`.** Its exponent grows like a power of `log L`, and, worse, it is not clear that
the threshold `L₀(q, J)` stays below `L`: it is a double exponential of a constant that comes from the area law for `q` and `J`. So the
intermediate statement with a bond dimension `exp (polylog L)` is not a cheap first step. With the three replacements the exponent and
the threshold are constants, and the bond dimension is `(log L)^(c₁) L^(c₂)`, hence polynomial.

## The steps

**0. One cutoff for all links.** Heights `h = ⌈log (3 L)⌉` for every link. The truncated Hamiltonian with the penalties has a unique ground
state `Φ` with a gap `Δ/2`, and `‖Ω - Φ‖ ≤ L^(-k)` for every fixed `k` and `L ≥ L₀(k)`: the tail of the height of a link is smaller than every
exponential (`exists_norm_cut_height_le`, `exists_isGapped_boxMatrix_of_tails`). All links have the same number `|K|` of states, so
the vertices have `|K|²` states each, as TNLean asks. **Proved**, with `⌈log (L + h₀)⌉`: `LGT.LocalCutoff.exists_uniform_cutoff` (`States/UniformCutoff.lean`).

**0′. From `Ω` to `Φ`.** The bounds of the scan, the amplification and the area law are stated for the normalized restriction `Ω_s` of `Ω`.
Here they are needed for `Φ`. The space of any region has a dimension of at most `exp (L² (log L)^(c))`, and `Φ` is within `L^(-k)` of `Ω_s`,
so entropies and mutual informations differ by at most `L^(-k/4)` for a large fixed `k`. **Proved**: `exists_uniform_cutoff` and
`LGT.LocalCutoff.exists_stateBounds` (`States/PEPS/UniformCutoffBounds.lean`).

**I1. The cell. Proved**, given the two bounds: `LGT.AreaLawInterface.cell_information_le` and `squareCellInformationBound`
(`States/PEPS/CellInformation.lean`). The hypotheses are `CollarBound` and `Amplification` (`States/AreaLawInterface.lean`) for one vector `Φ` and the
set of all sites, and a bound of the site entropies, which replaces TNLean's `log q`. No Hamiltonian occurs and the spaces of the sites are arbitrary.
For the vector `Φ` of step 0 they are proved in `exists_stateBounds`, from `States/PlanarScan.lean` and `States/PlanarAmplification.lean`.

**I2. The reset. Proved**, given the gap: `LGT.ProductTerms.information_reset_onsite` and `IsProductTermGroundState.squareResetBound`
(`States/PEPS/InformationReset.lean`). The terms on two or more sites have norm at most `J`, the terms on one site are arbitrary. The width
`onsiteResetWidth R J Δ p` does not depend on `q`, and the threshold `onsiteResetThreshold q R J Δ p` depends on it through `1 + log q`. The proof is
written out in the section "The information reset with on-site terms apart" below.

**II. The patches. Proved**, given the gap and the area law for squares: `LGT.ProductTerms.adaptivePatchSupply_of_invariantGap`
(`States/PEPS/PatchSupply.lean`). The exponent `patchExponent R N J Δ B₀ p C_A` contains neither the number `q` of states of a site nor
the on-site terms; `q` is in the prefactor `max (q^81) (1 + B₀/2)` only. Of the Hamiltonian only the energy of the optimal filters is used. On-site
terms never cross a square, and for a term that is a sum of `N²` products across the cut the factor `q^(4R(R+1)) J` of TNLean becomes
`N² J` (`rangeNestedPatch_minimizer_energy_le`, `Net/ProductTerms/PatchEnergy.lean`). The hypothesis `HasProductTerms` holds
for the truncated gauge theory (`isProductTermGroundState_embedVector`).

**III. Assembly. Proved: (PV)**, `LGT.ProductTerms.exists_hasPEPSApproximation` (`States/PEPS/PolynomialApproximation.lean`). For given `R, N, J, Δ` and
constants of the bounds there are `A, k, c, L₀` such that every vector on the `L × L` lattice with `q` states of a site and `L ≥ L₀ (1 + log q)`, which is the
unique ground state, with gap `Δ`, among the vectors invariant under a local symmetry, of a Hamiltonian with product terms (`IsProductTermGroundState`; without a symmetry, among all vectors) and has the bounds `StateBounds`, is within `1/L` of a PEPS
of bond dimension at most `A q^k L^c`. The constants depend neither on `q` nor on the terms on one site. Its application to `Φ` is `exists_hasPEPSApproximation_site`; the number of
states `q` is a power of `L` there, which is enough.

**IV. Gauge invariance. Proved**: `LGT.LocalCutoff.HasNearbyPEPS.exists_invariant` (`States/PEPS/GaugeInvariantApproximation.lean`), an instance of `HasNearbySitePEPS.exists_invariant`, from the general statements
`LGT.PEPS.exists_tensor_mulVec` (`LocalOperator.lean`) and `exists_invariant_tensor` (`InvariantProjection.lean`). `P = ∏_v P_v` is the projection onto Gauss' law.
It commutes with the cutoff, `P Ω = Ω` and `‖P‖ ≤ 1`, so for a unit vector `u` the vector `P u` has the same inner product with `Ω` and is not longer than `u`: normalizing does not increase the distance from `Ω`. `P_v` commutes
with all operators on the other links, so it acts on the links at `v` only, that is, on `v` and on the vertices to the left and below. Expanded in the matrix units of these two
vertices it is a network with one bond from `v` to each of them, and every edge of the lattice is used by one `P_v` only. **The bond dimension is
multiplied by at most `|K|⁴`**, which is a power of `L` by the bound used. Matrix units of the single links would give `|K|²`.

**V. `SU(N)` at strong coupling. Proved.**

## The error

**Out of scope: `ε < 1/L`.** The target is `2/L`. TNLean fixes the accuracy: `HasPEPSApproximation` has the error `1/L`, and the powers `60`, `20` and `5` are numerals in the protocol. A PEPS within
`L^(-s)`, with an exponent that depends on `s`, needs these files with a variable power. In the inputs the power is variable already: `p`
in (I2) and in (II). Embedding the lattice into one of side `L^s` with trivial sites does not help: the tensors outside the
original square have to be contracted, and this joins all bonds at its boundary. **So the target with `ε` is a second project, inside TNLean.**

## The first obstacle, removed

TNLean's Propositions 3.1 and 3.2 take the collar bound and the amplification as statements on a class of Hamiltonians given by `q, R, J, Δ`. The truncated
gauge theory lies in such a class only with `J` of the order `log² L`. The two proofs apply the hypotheses to the given state and use nothing else of the
Hamiltonian, and `log q` can be replaced by the site entropies. This is step I1.

## The information reset with on-site terms apart

*Status: proved in Lean, with `J` in place of `b₀`, that is, `b₀ ≤ μ J`. The text was written before; it follows TNLean's proof of its Lemma 3.3 (read in Lean: `Information/RangeInformationReset.lean`,
`DoubledHamiltonian/{RangeResetUnitary,SwappedPlaneInteraction,SupportedPhysicalBufferGaussian}.lean`, and QICLean's
`ManyBody/Hamiltonian/PlaneLocalization.lean`, `ManyBody/Dynamics/DisjointRelativeEvolution.lean`). New is only the bookkeeping of the on-site terms.*

**Setting.** `H = ∑_x K_x + ∑_j h_j` on a finite `Λ ⊂ ℤ²` with `|Λ| ≤ L²`; `K_x` is any Hermitian operator at `x`; `h_j` is Hermitian on `S_j`, with
`‖h_j‖ ≤ J`, diameter at most `R`, so at most `v = 1 + 2R(R+1)` sites, and `b₀ = max_x ∑_{j : x ∈ S_j} ‖h_j‖`. `Ω` is the unique ground state, energy `E₀`,
gap `Δ`. `A`, `C` are disjoint, `I(A : C) ≤ b`, `Q = (A ∪ C)ᶜ`. In the application `J = τ` and `b₀ ≤ n b τ`, with the `n`, `b`, `τ` of `PlanarBounds`, for the
compressions to the cutoff as for the operators themselves.

**Claim.** For every `p > 0` there are `C_p`, a function of `R, b₀, Δ, p`, and `L₀`, a function of `R, J, b₀, Δ, p` times `1 + log q`, such that for `L ≥ L₀` and
`A₀ ⊆ A`, `C₀ ⊆ C` at a distance of more than `C_p (1 + b + log L)` from the complements of `A` and `C`, `I(A₀ : C₀) ≤ L^(-p)`. No norm of a `K_x` enters.

**1. Two copies.** `K = H ⊗ 1 + 1 ⊗ H`, a sum and not a difference; `F = F_A` exchanges the two copies on the sites of `A`; `K' = F K F*`. Put `Ψ = Ω ⊗ Ω`,
`Φ = F Ψ`. `Ψ` is the unique ground state of `K` and `Φ` that of `K'`, both with the energy `2 E₀` and the gap `Δ`.

**2. Where the on-site terms cancel.** Write `k_x = K_x ⊗ 1 + 1 ⊗ K_x` and `d_j = h_j ⊗ 1 + 1 ⊗ h_j`. For `x ∉ A`, `F` acts on other sites; for `x ∈ A` it
exchanges the two summands of `k_x`. So `F k_x F* = k_x` for **every** `x`. In the same way `F d_j F* = d_j` if `S_j ⊆ A` or `S_j ∩ A = ∅`. Hence

`K' = ∑_x k_x + ∑_j F d_j F*`,  `D := K' - K = ∑_{j crosses A} (F d_j F* - d_j)`,  `‖D‖ ≤ 4 J #{j crosses A} ≤ 4 J μ |Λ|`,

with `μ` the number of terms at a site. `K` and `K'` have the same on-site terms, and `F d_j F*` has the support `S_j` and norm at most `2 ‖h_j‖`. `D` acts
on the set `Z` of the sites of crossing terms.

**3. The filter.** From `I(A : C) ≤ b` there are `W` on the two copies of `Q`, `‖W‖ ≤ 1`, and `z ≥ e^(-2b)` with `⟨Φ, W Ψ⟩ = z`, and the same for the adjoint. This
is a statement on the state only. Let `γ` be the centred Gaussian of variance `η`, and

`M = ∫ e^{itK'} W e^{-itK} dγ(t)`.

As `K Ψ = 2E₀ Ψ`, `M Ψ = g(K' - 2E₀) W Ψ` with `g(s) = e^(-η s²/2)`. `K' - 2E₀` is zero on `Φ` and at least `Δ` on its complement, so `‖M Ψ - z Φ‖ ≤ e^(-η Δ²/2)`; and
`‖M* Φ - z Ψ‖` likewise. **Only the gap is used**, and no norm of `K`. With `B = 1 + b + log L`, `η` proportional to `B/Δ²` and a cutoff `|t| ≤ T`, `T = 2 (30 + r) B / Δ`, both
errors are at most `3 e^(-10 b) L^(-r)`. (`regional_physicalBuffer_filter_twoSheet`, valid for any Hermitian `H` with a gap.)

**4. Which commutators occur.** `U(t) = e^{itK'} e^{-itK}` satisfies `U' = i τ_t(D) U`, `τ_t(X) = e^{itK'} X e^{-itK'}`, and the integrand of `M` is `τ_t(W) U(t)`. So only the
evolution of `W`, on `Q`, and of `D`, on `Z`, under **one** Hamiltonian `K'` is needed. For a set `N ⊇ Q ∪ Z` let `E_N` be the normalized partial trace outside of
`N`, and let `Ũ' = i E_N(τ_t(D)) Ũ`, `Ũ(0) = 1`. `Ũ(t)` is unitary and acts on `N`. By Duhamel's formula, for `|t| ≤ T`,

`‖τ_t(W) U(t) - E_N(τ_t(W)) Ũ(t)‖ ≤ ‖τ_t(W) - E_N(τ_t(W))‖ + T sup_{|s| ≤ T} ‖τ_s(D) - E_N(τ_s(D))‖`.

The commutators are those of `τ_t(W)` and `τ_s(D)` with operators outside of `N`; neither `K_x` nor `K` is ever commuted with anything by itself.

**5. The velocity.** Let `X` act on `S`, and let `Y` act outside of `N_ℓ(S)`, the sites within distance `ℓ` of `S`. In the interaction picture of
`K₀ = ∑_x k_x`, `τ_t(X) = e^{itK₀} σ_t(X) e^{-itK₀}`, up to the order of the factors, with `σ` the evolution under the time-dependent terms
`e^{∓isK₀} F d_j F* e^{±isK₀}`. As the `k_x` commute with each other and act on one site, such a term has the same support `S_j` and the same norm
as `d_j`. So `[τ_t(X), Y]` is bounded as if there were no on-site terms. In Lean this is `ManyBody.norm_lie_flow_onSite_le`: if `ω ≥ 0`, `ω ≥ 1` on `S` and

`∑_{j : x ∈ S_j} ‖F d_j F*‖ ∑_{y ∈ S_j} ω(y) ≤ J_ω ω(x)` for all `x`,

then `‖[Y, τ_t(X)]‖ ≤ 2 ‖X‖ ‖Y‖ e^{2 J_ω |t|} ∑_{x ∉ N_ℓ(S)} ω(x)`. Take `ω(x) = ∑_{a ∈ S} e^{-d(a,x)}`. For `y ∈ S_j`, `d(a, y) ≥ d(a, x) - R`, so `ω(y) ≤ e^R ω(x)`, and the hypothesis holds
with `J_ω = 2 b₀ v e^R`. The number of sites at distance `d` from a site is at most `4 (d + 1)`, so `∑_{x ∉ N_ℓ(S)} ω(x) ≤ c |S| e^{-ℓ/2}` with a numerical `c`. With
the average over unitaries outside of `N_ℓ(S)`,

`‖τ_t(X) - E_{N_ℓ(S)}(τ_t(X))‖ ≤ ‖X‖ min {2, 2 c |Λ| e^{w |t| - ℓ/2}}`,  **`w = 4 b₀ v e^R`**.

The velocity `2 w` is a function of `R` and of `b₀`, thus of `τ`, `n`, `b` and `R` only.

**6. The width.** With `N = N_ℓ(Q ∪ Z)` and step 2, the localized `M̃ = ∫ E_N(τ_t(W)) Ũ(t) dγ` acts on `N`, `‖M̃‖ ≤ 1`, and
`‖M̃ - M‖ ≤ 2 c |Λ| (1 + 4 J μ |Λ| T) e^{w T - ℓ/2}`. For `ℓ = ⌈κ B⌉`, `κ = 2 (w T/B + 15 + r)`, this is at most `C e^(-10b) L^(-r)`; the factors `|Λ|²` and `T` are absorbed since
`e^{-ℓ/2} ≤ e^{-wT} e^{-(15 + r) B}`. The sum `4 J μ |Λ|` is the only place where a sum of norms over the lattice occurs, and it is one over the `h_j`.
(`reset_localized_filter_of_supported_gaussian`, which takes the bound of `M̃ - M` as a hypothesis, with any `w`.)

**7. The unitary and the information.** The polar part of `M̃/z` gives a unitary `U_N` on `N` with `‖U_N Ψ - Φ‖ ≤ C L^(-r)`. If the cores avoid `N`, `U_N Ψ` has on the
cores the marginal of `Ψ`, with the information `I(A₀ : C₀)` of the first copy. In `Φ` the two cores of the first copy come from different copies and have no
information. By continuity `I(A₀ : C₀) ≤ C' L^(-r/2) (1 + |Λ| log q)`. This is the only place where `q` occurs, and gives the factor `1 + log q` in `L₀`. With
`r = 2p + 10` the claim follows, and `C_p = κ + 1 + R`. ∎

**In Lean.** Step 2 is `swapped_doubled_boundary_bound_onsite`, step 5 `region_localization_onsite`, step 6 `supported_gaussian_integral_onsite`
(`Net/ProductTerms/RegionLocalization.lean`) and `reset_unitary_onsite`; steps 3 and 7 are used as they are in TNLean. The constants are
those of the Lean proof and differ from the ones above.

## Order

1. II. Done.
2. I2. Done.
3. I1 and III. Done, for one vector.
4. 0, 0′ and V. Done.
5. IV. Done.

## With matter

**Status, 2026-12-25: proved in Lean** for matter that commutes at different vertices (`Examples/CompactGroupMatterPEPS.lean`), in the setting of
`LGT.YangMills.IsLinkBasis.exists_groundState_matter` (`Examples/CompactGroupMatter.lean`).

**1. One theorem.** `LGT.LocalCutoff.exists_hasNearbySitePEPS`: a finite set `𝔼` of sites with vertices `vtx : 𝔼 → L × L` square, at most `b` at a vertex. With the set `s` of
the states of a site below the cutoff, the vertex `v` has `n(v) = |s|^(number of sites at v)` states. They are labelled by any injective map `j v` into the numbers below
`q = |s|^b`, and `χ` becomes the vector `ManyBody.embedVector j χ` on the vertices, zero on the labels that are not used (`Net/EmbeddedSites.lean`). The conclusion holds for every `j`.
The pure theory is the case `b = 2` of bijections, where the vector is `blockVector`; the theory with matter has `b = 3` on the `(L + 1) × (L + 1)` square. The range, the number of products
and all other bounds are the parameters `PlanarBounds`, `J`, `N` of the area law; no matter occurs.

**2. TNLean asks for the same `q` at every vertex.** In the last row and column `n(v) < q`, since links are missing there. The vertex `v` gets an idle factor
with `m(v) = q / n(v)` states, `H` becomes `H ⊗ 1 + Δ Σ_v 1 ⊗ (1 - |0⟩⟨0|)_v`, and `Ω` becomes `Ω ⊗ |0⟩`. The gap is `Δ` again, the entropies and the numbers of products across a cut are
unchanged, and the new terms are on one vertex (`Net/ProductTerms/Padding.lean`, `PaddedSites.lean`). This replaces a first plan with a large energy on the missing states.

**3. Idle factors, the second kind.** The Hamiltonian with matter has one set `κ × m` of states for links and vertices, with an idle factor at every site. At the end the network is
projected onto the idle states and onto the labels that are used. This is an operator on one vertex, so that the bond dimensions stay as they are. In the general theorem it is a
set `good e` of states for every site `e`, outside of which `Ω` vanishes.

**4. Gauss' law with matter** (`Models/YangMills/MatterSitesGauss.lean`). The transformation at `v` is in the algebra of the matter at `v` and of the links at `v`
(`vertexGaugeL2_mem`); transformations at two vertices commute; the adjoint is the inverse; the matrix elements between different electric energies of a site, or between different idle values, vanish.
So it acts on the vertex `v` and on its left and lower neighbor, and every edge is used once. The bond dimension is multiplied by at most `|s|^(2 b) = |s|⁶`.

**What is left.** Fermions. The general theorem applies to a Hamiltonian in which the signs are absorbed into the links, if it satisfies `IsPlanarHamiltonian` and `HasSiteProducts`; the
invariance needs in addition that a gauge transformation acts on one vertex and its neighbors only, with every edge used for one of them. If the transformations are dressed and act on
more sites, `HasNearbySitePEPS.exists_invariant` does not apply as it is.

## Relation to the literature

Searches of 2026-12-25 on the web, four queries; not exhaustive. "Abstract" means that only the abstract was opened.

- **PEPS from a gap in two dimensions, finite local dimension.** OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24,
  2026, Theorem 1.1, as formalized in TNLean. The manuscript was not opened for this note. The constants depend on the local dimension.
- **An area law does not suffice.** Ge and Eisert, arXiv:1411.2995v2 (abstract and the theorems `thm:areaLaw`, `thm:approx` read): there are states
  with an area law for all Rényi entropies that polynomial PEPS do not approximate. This concerns states in general, not ground states of gapped Hamiltonians.
- **PEPS for free fermions.** Cirac and Trivedi, arXiv:2611.17936 (abstract): PEPS with a global error `ε` and a bond dimension polynomial in the
  size and `1/ε`, for critical free fermions in two dimensions and for gapped quadratic Hamiltonians in any dimension. No gauge field.
- **Local properties.** Huang, arXiv:1903.10048 (abstract): in two dimensions an area law for a Rényi entropy with `α < 1` gives a PEPS with bond
  dimension `e^{O(1/δ)}` for all local properties up to `δ`. Not an approximation in norm.
- **One dimension without a cutoff.** Abrahamsen, Tong, Bao, Su and Wiebe, arXiv:2203.16012v2: see `area_law_result.md`.
- **Cutoffs of the link space, numerical tensor networks.** Buyens et al., arXiv:1702.08838 (abstract): in the Schwinger model the weight of a
  representation decays exponentially with the Casimir. In 2+1 dimensions there is much numerical work with PEPS for gauge theories.

**No theorem was found** on the approximation in norm by PEPS of the ground state of a gapped gauge theory in 2+1 dimensions, or of any system
with infinite-dimensional sites in two dimensions, with a bond dimension polynomial in the size.
