# PEPS of polynomial bond dimension for a gauge theory without a cutoff: a plan

**Status: a plan of 2026-12-25. The target is not proved.** Declarations that are named exist. Everything marked *to do* or
*paper argument* has no proof in Lean. No literature search was made, so nothing is said about novelty.

## Target

The setting of `area_law_compact_group.md`: the pure theory of a compact matrix group on the `L × L` square lattice, `a₀ ≤ a_e ≤ a₁`,
`|β_p| ≤ B`, on the untruncated space, and a normalized gauge-invariant ground state `Ω` with a gap `Δ` among the gauge-invariant states.

**(P)** There are `C, c` that depend on the group, `E²`, `a₀`, `a₁`, `B` and `Δ` only, such that for every `L ≥ 2` there is a PEPS on the
vertices, with the two outgoing links of a vertex as its physical space and the states of a link of height at most `h = ⌈log (3 L)⌉`
(electric energy `O(log² L)`), with bond dimension at most `C L^c`, whose normalized vector is within `2/L` of `Ω`, up to a phase.

**(P′)** The same with a gauge-invariant PEPS. **(P″)** For `SU(N)` with `160 e N < g⁴ C_F` both without a hypothesis on the gap.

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
| (I2), width `C_p`, hence `D`, **in the exponent** | the velocity, proportional to `J` | exponent grows like a power of `log L` | the velocity and the swap see the terms on several sites only: **I2 below** |
| (I1), `C₁`, `K`, **in the size threshold** `exp(max(S, e^K)/D)` | closed forms of `q`, `J` | the condition `L ≥ L₀(q, J)` may fail for every `L` | the bounds of the scan and the amplification have constants without `q` and without the on-site norm: **I1 below** |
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
the vertices have `|K|²` states each, as TNLean asks. *To do, short.*

**0′. From `Ω` to `Φ`.** The bounds of the scan, the amplification and the area law are stated for the normalized restriction `Ω_s` of `Ω`.
Here they are needed for `Φ`. The space of any region has a dimension of at most `exp (L² (log L)^(c))`, and `Φ` is within `L^(-k)` of `Ω_s`,
so entropies and mutual informations differ by at most `L^(-k/4)` for a large fixed `k`. *To do, short.*

**I1. The cell.** `Φ` satisfies `CollarBound` and `Amplification` (`States/AreaLawInterface.lean`) with constants without a cutoff, in
the forms for one state that `States/PlanarScan.lean` and `States/PlanarAmplification.lean` prove. For `A = Λ` there is no boundary, so
the conditions on the distance from it are empty. TNLean derives (I1) from the same two bounds in
`cell_conditionalMutualInformation_le_of_sublinearCollarBoundAt`, **but its hypotheses `SublinearCollarBoundAt q R J Δ` and
`AmplificationBoundAt q R J Δ` speak of all Hamiltonians with terms of norm at most `J`**, and not of one state. This is the first obstacle, below.
In small cells TNLean uses `log q`; there the entropy of a site is to be used, which is bounded without a cutoff
(`exists_configEntropy_le_rpow` for a single position).

**I2. The reset.** `H = ∑_x K_x + ∑_j h_j`. On two copies `K_x ⊗ 1 + 1 ⊗ K_x` commutes with the swap of the copies at `x`. So the difference `D`
between the doubled Hamiltonian and its conjugate by the swap on `A` consists of the crossing `h_j` only, and `‖D‖ ≤ 4 μ J |Λ|` with `J` the bound
of the `h_j`. TNLean's `reset_localized_filter_of_supported_gaussian` holds for every Hamiltonian with a gap and takes one estimate as a hypothesis: an
operator near the buffer that approximates the Gaussian filter up to `‖W‖ C |Λ| (1 + c |Λ| T) e^{v T - ℓ/2}`. As read in
`ManyBody.supported_gaussian_integral_of_localization` (QICLean, private), that estimate follows from two facts: the bound of `‖D‖`, and the
localization of an evolved operator of a region `S` in the neighbourhood of `S`, with an error `C |Λ| e^{v |t| - ℓ/2}`. **The norm of the
Hamiltonian occurs nowhere.** The localization is that of `LGT.ProductTerms.norm_heisenberg_sub_regionExpectation_le_onsite`, whose
velocity does not see the `K_x`; there `S` lies in a ball. For a region one takes the sum over `a ∈ S` of its weights in
`ManyBody.norm_lie_flow_onSite_le`, whose hypothesis is linear in the weight. So `C_p` and `D` do not depend on the cutoff. *Paper argument; to do.*

**II. The patches.** Of the Hamiltonian only the marginal closeness of the optimal filters is used. Its proof bounds the energy of the
filtered state by the sum over the crossing terms of `a² d² J`, `d` the dimension of the inner part of the term. On-site terms never cross.
For a term that is a sum of `N²` products across the cut, `d² J` can be replaced by `N² J`. **For the maximizer of the area-law proof this is
proved**: `LGT.ProductTerms.re_inner_sub_le_of_max`, with `HasProductTerms`. The patches use the minimum of a regularized objective instead,
for which TNLean supplies the same data (commutation with the regional state and the clipping, `exists_clipped_filter_of_isMinOn_…`).
*To do: the same proof with these data.* The hypothesis `HasProductTerms` holds for the plaquettes and the penalties on every cutoff.

**III. Assembly.** `isAngularScale_of_bounds` and `hasPEPSApproximation_of_patchSupply` for the family that consists of the vector `Φ` at
one `L` only; the constants do not depend on this `L`. A fixed power of `|K|` is at most `C L`. *To do.*

**IV. Gauge invariance.** Let `P = ∏_v P_v`, `P_v = ∫ Θ_v(g) dg`. `P` commutes with the cutoff of the heights, `P Ω = Ω` and `‖P‖ ≤ 1`, so for the
PEPS vector `ψ` of (P) `‖P ψ - Ω‖ ≤ ‖ψ - Ω‖`, and the normalization costs a factor two. On links with `|K|` states the matrix elements of `Θ_v(g)`
span a space of functions of `g` of dimension at most `|K|^8`. By Carathéodory's theorem there are `n ≤ 2 |K|^8 + 1` elements `g_i` and weights
`w_i ≥ 0` with sum one such that `P_v = ∑_i w_i Θ_v(g_i)` on the cut space. `Θ_v(g)` is one product over the four links at `v`
(`hasSiteProducts_vertexGaugeL2`); so `P` is a network in which the vertex `v` sends the label `i` to its neighbours below and to the
left, whose outgoing links end at `v`. **The bond dimension is multiplied by `n²` at most, a power of `log L`.** *Paper argument; to do.*
The cost is not a constant factor, but it does not change the statement. For a finite group `n = |G|`.

**V. `SU(N)` at strong coupling.** `exists_isGappedGroundState_specialUnitary`, as for the area law.

## The error

TNLean fixes the accuracy: `HasPEPSApproximation` has the error `1/L`, and the powers `60`, `20` and `5` are numerals in the protocol. A PEPS within
`L^(-s)`, with an exponent that depends on `s`, needs these files with a variable power. In the inputs the power is variable already: `p`
in (I2) and in (II). Embedding the lattice into one of side `L^s` with trivial sites does not help: the tensors outside the
original square have to be contracted, and this joins all bonds at its boundary. **So the target with `ε` is a second project, inside TNLean.**

## The first obstacle

TNLean's Propositions 3.1 and 3.2 (`Information/CoarseInformation.lean`, `Information/CellConditionalInformation.lean`) take the collar bound and the
amplification as statements on a class of Hamiltonians given by `q, R, J, Δ`. The truncated gauge theory lies in such a class only with
`J` of the order `log² L`. The two proofs apply the hypotheses to the given state and use nothing else of the Hamiltonian, as far as
read. The way around is a version for one state, in the terms of `LGT.AreaLawInterface.CollarBound` and `Amplification`,
stated here with a note, as was done for the scan. It is a rewriting of about 700 lines and not a new argument. **If it fails, the reason would
be a use of `log q` that the site entropies do not replace.**

The risk seemed to be in I2, that some error there is multiplied by the norm of the Hamiltonian. By the reading above it is not. What remains is
that the private lemma of QICLean has to be stated here again for a Hamiltonian with on-site terms apart.

## Order

1. II, since most of it exists, and it removes `q` from the exponent.
2. I2: the localization for a region, then the supported Gaussian estimate, then `SquareResetBound`.
3. I1, 0 and 0′; then III. This gives (P) and, with V, the case of `SU(N)`.
4. IV.
