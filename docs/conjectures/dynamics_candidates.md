# Candidates: real-time dynamics and error robustness

A search of about half an hour on 2026-12-25: three web searches and the TeX sources of 17 papers,
read by keyword, not in full. No arXiv number below occurred on another branch, except
2111.02427, which is cited in `noncompliant_protection.md`.

| Source | Claim supported by numerics or by a formal expansion | Remark |
|---|---|---|
| Halimeh, Hauke, arXiv:2004.07248 and arXiv:2004.07254 | **Chosen.** Staircase prethermalization in the `ℤ₂` theory: after a gauge-breaking error of strength `λ` the violation has plateaus at times `λ^{-s}`, `s ≤ L/2`; the last, at `λ^{-L/2}`, is full violation; "the maximal violation seems to always occur at the final timescale" | Exact diagonalization for `L = 4, 6, 8` and a Magnus expansion. See below |
| Lang, Hauke, Knolle, Grusdt, Halimeh, arXiv:2203.01338 | Stark gauge protection keeps disorder-free localization "up to all accessible times" | Same type of question as the noncompliant sequence; **Settled for the emergent symmetry `W_j` of the `ℤ₂` theory**: it is not conserved for indefinite times, see `docs/conjectures/stark_protection.md`. The localization itself is not contradicted |
| Halimeh, Homeier, Schweizer, Aidelsburger, Hauke, Grusdt, arXiv:2108.02203; Van Damme et al., arXiv:2110.08041 | Local pseudogenerators with noncompliant sequences protect up to all accessible times | arXiv:2108.02203 is **settled for an even number of bosons**: false, see `docs/conjectures/pseudogenerator_sequence.md`. arXiv:2110.08041: not computed |
| Halimeh, Zhao, Hauke, Knolle, arXiv:2111.02427 | The lifetime of localization under the alternating sequence is "at least quadratic" in `V` | Thermodynamic question |
| Halimeh, Hauke, arXiv:2001.00024 | Under `V Σ G_j²` the violation is of the order `(λ/V)²` for infinite times | Follows for all times from the conservation of energy per site, as `LGT.TruncatedU1.penalty`, with the power `1/V` |
| Halimeh, Kasper, Hauke, arXiv:2009.07848; arXiv:2010.00009 | Crossover of the violation from `γ t` to `λ² t²` | Short-time perturbation theory, derived there |
| arXiv:2404.16454, arXiv:2405.18504, arXiv:2510.12800, arXiv:2403.14656 | Dissipative correction, a Zeno transition under monitoring, slow growth in a classical limit, protection against `1/f` noise | No precise statement within reach of the present lemmas |

## Staircase prethermalization

The results are in `docs/conjectures/staircase_prethermalization.md`.

## Stark gauge protection (arXiv:2203.01338v3)

Proposal 1 is proved in Lean; see `docs/conjectures/stark_protection.md`. Proposal 2 stays on paper.

Line numbers refer to `main.tex`. The source protects the `U(1)` quantum link model by
`V Σ_j j (-1)^j G_j` and the `ℤ₂` theory by `V Σ_j j (W_j - 1)` with pseudogenerators `W_j`. It computes
rings with `L = 4` by exact diagonalization and `L = 8` by Krylov methods.

Claims: "the gauge symmetry itself is stabilized up to all accessible times" (line 83); in the
`U(1)` model the projector onto a gauge sector stays "very close to its initial value up to all
accessible evolution times in ED" (line 164); in the `ℤ₂` theory a large `V` "induces an effective model
with an enhanced local symmetry" (line 257); the performance improves with the size (line 264).

The proposals follow as they were made. All numbers below are numerical, with the couplings of the source where it gives them.

### Proposal 1: the `ℤ₂` theory, a mobile dipole of violations

- A pair `W_j = 3`, `W_{j+1} = -1` has the protection energy `2 V j - 2 V (j + 1) = -2 V` at every `j`.
  So the Stark term does not fix its position, and the shift `(1, -2, 1)` of the violations moves it
  by one site in second order in `λ`, at the rate `λ² / V`.
- The move flips one link and costs the energy `2 h`, so a resonance needs a compensation. Example
  for `L ≥ 6` sites and two bosons, on rings and open chains: bosons at the sites `2` and `6`, links
  such that `W = (-1, 3, -1, 1, 1, 3, 1, …)`. This product state is an eigenvector of the part that
  commutes with the protection. Its partner has the first boson in the state of middle energy on the
  sites `3, 4, 5`, with `W = (1, -1, 1, 1, 1, 3, 1, …)`. Checked for `L = 6, 7` with random `J`, `h`, `λ`:
  same energy, nonzero coupling. For the ring with `L = 4` one boson suffices, with
  `W = (-1, 3, -1, 1)` and the partner on the sites `3, 4, 1`.
- Ring, `λ = 0.5`, `h = 0.54`: the time-averaged probability to leave the sector of the
  pseudogenerators, for the worst product state, is `0.51` (`L = 4`, one boson), `0.58` (`L = 4`, two
  bosons) and `0.64` (`L = 6`, two bosons) at `V = 300`, and does not decrease with `V`. The time is of
  the order `V / λ²`.
- **Not affected**: the target sector `G_j = 1`, where the violation is of the order `1 / V²` for
  `L = 3, 4`. The localization survives too: for the initial state of the source at `L = 4` the
  imbalance at infinite time is `0.34`-`0.37` instead of `0.40`, against `0.07` without errors and
  protection. At `V = 10` and `L = 4`, one boson, the loss is only `0.19`.
- Idea of a proof: the theorem on resonances of second order
  (`ManyBody.exists_le_norm_transition`), as for the noncompliant sequence. The two eigenvectors
  involve three sites and frozen surroundings, so that one computation gives all `L ≥ 6`.

### Proposal 2: the `U(1)` ring with four sites, an exact symmetry

- `Q = Σ_j (-1)^j n_j` is conserved by `H₀`, by the error and by the protection. For `L = 4` the
  reflection `R` that exchanges the sites `1, 2` and the sites `3, 4` changes the protection by a
  multiple of `Q`. So for `Q = 0` it commutes with the full Hamiltonian, for every `V`, `J`, `μ` and `λ`
  (checked with random parameters: the commutator is zero). It maps the gauge sector
  `(e₁, e₂, e₃, e₄)`, `e_j = n_j + s_{j-1,j} + s_{j,j+1}`, to `(e₂, e₁, e₄, e₃)`.
- Hence a state in a sector that `R` moves is found there with probability `1/2` only, on average
  over infinite time, unless levels that are even and odd under `R` coincide and are coupled. Numerically
  this is so for `22` of the `134` sectors at `V = 10` and `λ = 0.5`, also from product states.
- The time grows as `V³ / λ²`: the splitting is `6.4e-7` at `V = 10`, `λ = 0.5`, so about `5·10⁶ / J`. The
  statement concerns infinite times, not the times that the source reaches.
- The initial state of the source is invariant under `R`, and so cannot show the effect. The
  neutral sectors with all `e_j` equal are not affected. For `L = 6` no such loss is found at `Q = 0`.
- Idea of a proof: `P_g - P_{Rg}` is odd under `R`, so that `ManyBody.exists_norm_mean_flow_le` gives
  the time average, under a condition on matrix elements between levels of equal energy.

### Looked at and not pursued

- arXiv:2106.09032, single-body protection in a `U(2)` theory: "up to all accessible evolution times"
  for a special error (line 316), but the source itself says that it cannot guarantee this in
  general (line 360). Not computed.
- arXiv:2211.01380, `U(1)` theory in `2 + 1` dimensions with an emergent linear protection: read by
  keyword. It gives perturbation theory and a numerical benchmark, and no sentence about indefinite
  times was found.

## arXiv:2505.18143 (version 1): statistical localization in a Rydberg simulator

Line numbers refer to `main.tex`. The model is a `U(1)` quantum link chain with constrained hopping,
`PPXPQ + QPXPP` on the configurations of `N` atoms without neighbouring excitations, with two atoms in
the ground state added at each end. The source derives the sizes and numbers of the fragments (lines
702-735) and reads the asymptotic statements from plots:

- "the number of Krylov fragments grows exponentially, as `N_Krylov ∝ 1.22^{N_a}`", "the dimension of
  the largest fragment vanishes relative to the entire Hilbert space dimension […], verifying strong
  fragmentation", "the fraction of fragments that remain completely frozen appears to rapidly approach
  `1/3`" (all line 735);
- "SLIOM widths in the bulk, normalized to the system size, scale approximately as `N^{-1/2}`", while
  "the normalized width of boundary charge clusters is observed to scale almost exactly as `N^{-1}`"
  (line 140; the fits are `0.48` and `1.00`, line 120).

A web search found no proof of these statements. The checks are in `scripts/numerics/rydberg_fragments.py`.

**Both proposals are proved in Lean**, in `LGTLean/Models/RydbergChain/`, for the convention of the
source (line 78): `N` atoms, and two atoms in the ground state added at each end.

| Statement | Theorem |
|---|---|
| Two configurations are joined by flips exactly if `H` has a matrix element between them | `fragmentGraph_adj_iff` |
| Same fragment if and only if same pattern of net charges | `reachable_iff` |
| Number of fragments `a_{N+6} + a_{N+5} + a_{N+4} - 1`, with `a_{n+4} = a_{n+1} + a_n` | `card_fragment_add_one` |
| It is asymptotic to a positive multiple of `η^N` | `exists_tendsto_card_fragment_div` |
| Dimension of a fragment, the binomial coefficient of the source | `Fragment.dim_eq` |
| Fraction of the space in one fragment at most `η⁴ (η² / φ)^N`, with `η² / φ < 1` | `Fragment.dim_div_le`, `growth_sq_div_lt_one` |
| Number of frozen fragments `a_{N+5} + 1`, and limit `1 - η⁻²` of their fraction | `card_frozen`, `tendsto_frozen_fraction` |
| Mean square of `X_k - k √5 φ²` at most `C k`, for all `N` and `k` | `sum_sq_clusterStart_le` |
| Mean square of `X_k - a` at least `c k`, for every `a`, large `N` and `k ≤ N / 7` | `exists_le_sum_sq_clusterStart` |
| For these `k` a positive fraction of the configurations has more than `k` clusters | `exists_le_card_lt_clusters` |

Limits of the statements. A fragment is a connected component of the configurations, the set that the
source counts; that the Hamiltonian has no finer invariant subspaces is not claimed. The mean squares
are those of the left end of a cluster, over all configurations, with the ones with at most `k` clusters
counted as zero; the source plots the full width at half maximum of the distribution of the centre.
The source fits the bulk clusters for `N ≤ 200`; the range `k ≤ N / 7` contains the middle of the chain,
since there are `N / 5.85…` clusters on average.

Independent check, by another session with its own program: the number of fragments, the number of
frozen ones and the size of the largest one agree with a direct count of the components for every
`N = 1, …, 26`.

The paper proofs that led to the Lean proofs follow.

### Proposal 1: the constants of the strong fragmentation

Let `η = 1.22074…` be the positive root of `η⁴ = η + 1` and `φ` the golden ratio. Then

- the number of fragments is of the order `η^N`;
- the largest fragment has at most `C η^{2N}` states, and `η² = 1.4902… < φ`, so that its fraction of
  the Hilbert space is at most `C (η² / φ)^N = C (0.921…)^N`;
- the fraction of frozen fragments converges to `1 - η⁻² = 0.32896…`, which is close to `1/3` but not
  equal to it. This refines the reading of the plot.

Proof on paper, from the formulas of the source. With `T = N + 5`, a fragment is a word of blocks of
lengths `3` and `4` together with `k` pairs, `T = 3 q + 4 r + 2 k`. If `a_n` counts the words of length `n`,
then `a_n = a_{n-3} + a_{n-4}`, whose dominant root is `η`, and it is simple. The number of fragments is
`Σ_k a_{T-2k}` and the frozen ones are those with `k = 0`, which gives the first and the third claim.
A fragment has `binom(k + 2(q+r) - 2, k)` states, which is at most `x^{-2k} (1 - x²)^{-2(q+r)+1}` for every
`0 < x < 1`. At `x = η⁻²` one has `x³ = (1 - x²)²`, since `η⁻³ = 1 - η⁻⁴`, so that `x^{-2k} (1 - x²)^{-2(q+r)}
= x^{-T} x^r ≤ η^{2T}`.

Checked: the components of the moves agree with the formula for `N ≤ 16`, and for `N = 400` the frozen
fraction agrees with the limit to ten digits. One block (`q + r = 1`, `k > 0`) also has one state, but
there are at most two such fragments for each `N`.

### Proposal 2: the localization of the clusters

In the uniform measure on all configurations, let `X_k` be the end of the `k`-th block (a cluster with
the vacuum up to the next one). There is a constant `C`, independent of `N` and `k`, with

`E[(X_k - k √5 φ²)² ; there are more than k blocks] ≤ C k`.

So the `k`-th cluster from the boundary has a width of the order `√k`: bounded for the boundary clusters,
and at most `C √N` in the bulk. This one inequality contains the upper bounds behind both exponents.

Proof on paper: the weight `φ^{-length}` makes the blocks independent and identically distributed,
because `(x³ + x⁴) / (1 - x²)² = 1` at `x = φ⁻¹`. A block has the mean `√5 φ² = 5.854…` and the variance
`6 + √5 = 8.236…`. The uniform measure is this renewal process conditioned on a renewal at the end of
the chain, an event whose probability is bounded below since the number of configurations is a
Fibonacci number. Conditioning multiplies the second moment `k (6 + √5)` by at most a constant.

Numerically `X_k` has the mean `k √5 φ²` and the variance `k (6 + √5)` to four digits up to the middle of
the chain, for `N = 100, 200, 400`. For the lower bound in the bulk the part of the distribution of `k`
blocks beyond the end of the chain is bounded with the weight `2/3` for each atom instead of `φ⁻¹`; the
total weight of a block is then `8/5`, and `(8/5)^{1/7} < 2 φ / 3` makes this part exponentially small.
So the order `√N`, that is the exponent `1/2`, is exact.
The mean also explains the source's "roughly every six increments" (line 835): the density of clusters
is `1 / (√5 φ²) = 1 / 5.854…`.

### Reserve: random gauge transformations

- arXiv:2005.12688 (version 1), `suppression.tex`, line 143: with a random gauge transformation after
  each step "the growth of errors is `O(ε √(t/δ))`", from the argument that the phases are uncorrelated.
- A short proof on paper for a finite or compact group: the average removes the coherences between
  the physical subspace and its complement, and the averaged state outside grows by at most `ε²` in
  each step if `‖(1 - P) U P‖ ≤ ε`. So the probability outside is at most `n ε²` after `n` steps.
- arXiv:2409.04395 (version 2), `main.tex`, line 315: the data "provides evidence suggesting that it is
  unnecessary to fully randomly generate a new gauge transformation every time one is needed".
  For a finite abelian group, a set of transformations that does not generate the group leaves some
  unphysical states without any phase, and an error into these is not suppressed. So two
  transformations cannot protect against all errors on a lattice with three or more independent `ℤ₂` factors.
- Ranked lower, because arXiv:2006.16248 already proves bounds for Trotter errors with random and with
  repeated symmetry transformations. How far these cover the errors here was not compared in detail.

## arXiv:1910.06341 (version 2): the `t-J_z` chain

Line numbers refer to `sliom_0220.tex`. In the open chain the pattern of the spins of the fermions is
conserved. `q_k` is the spin of the `k`-th fermion from the left.

**The conjecture** (lines 994-998, with the numerical support in lines 1002-1006): "Our conjecture is
that in the limit `L → ∞` the correct time average is given by restricting the sum on the right hand
side to the set `{q_k}`, ignoring other conserved quantities", that is, the infinite-time average of
`⟨S_j^z(t) S_i^z⟩` at infinite temperature is
`C_ij = Σ_k ⟨S_j q_k⟩ ⟨S_i q_k⟩ / ⟨q_k²⟩`. For the sum over `i` of the squares of the difference: "this
quantity decreases with system size, approximately as `1/L`".

### Proposal: the conjecture fails at leading order in the bulk

**Proved in Lean**, for the open chain, all `t` and `J_z`, at infinite temperature
(`LGTLean/Models/TJz/`, `LGTLean/Net/Leakage/MazurBound.lean`). Write `A` for the matrix of the limits
of the means over the time `[0, T]`, and `C` for the conjectured one.

| Statement | Theorem |
|---|---|
| The means over the time converge; Mazur's inequality for a family of observables, for every Hermitian matrix | `ManyBody.exists_tendsto_mean_trace` |
| The `q_k`, times functions of the number of fermions, are conserved | `commute_charge` |
| `A - C` is at least the contribution of the `q_k (N_F - m_k)`, as a quadratic form | `exists_timeAverage` |
| `A_jj ≥ (1 + ε / 30) C_jj` for `ε L ≤ j ≤ (1 - ε) L` and large `L` | `eventually_le_timeAverage` |
| `Σ_{j ∈ window} Σ_i (A_ij - C_ij)² ≥ ε⁶ / (2 · 10⁹)` for windows of `60 √L / ε` to `61 √L / ε` sites in the bulk, large `L` | `eventually_le_sum_window` |
| In each such window some `j` has `Σ_i (A_ij - C_ij)² ≥ c(ε) / √L`, so the rate `1 / L` fails | `eventually_exists_le_row` |

So the conjecture fails at bulk sites in the relative sense, and the rate `1/L` fails for the mean over
the window. The constants are not sharp. The Hamiltonian is defined by its matrix elements in the
basis of the configurations; the passage from the fermion operators, which gives no exchange signs
on the open chain, is a remark and not a theorem. The matrix `D` below and the sharp factor
`1 / √(1 - x)` are not in Lean; the proof there uses the explicit conserved quantities of the third item.

The sketch that led to the proof:

- Let `A_ij` be the exact time average and `D_ij` the value from all spin patterns,
  `D_ij = E_n Σ_k h_n(i; k) h_n(j; k)`, with `h_n(i; k) = binom(i-1, k-1) binom(L-i, n-k) / binom(L, n)` and
  `n` binomial with the density `2/3`. The projections onto the patterns and the `q_k` are conserved,
  and the `q_k` are combinations of the former, so `A ≥ D ≥ C` as quadratic forms, for all `t` and `J_z`,
  without any assumption of ergodicity.
- For `j = x L` one has `D_jj / C_jj → 1 / √(1 - x)`, so `√2` at the centre. Both decay as `L^{-1/2}`; the
  conjectured formula has the right power but the wrong scaling function. Reason: `C` contains the
  fluctuations of the number of fermions, and the conserved patterns fix this number.
- Explicit missing conserved quantities: `q_k (N_F - E[N_F | N_F ≥ k])`, orthogonal to every `q_l`.
  They alone raise the bound for `A_jj` by the factor `1 + x / 2` to leading order.
- For the distance: with `v` the indicator of a window of `√L` sites, `⟨v, (D - C) v⟩` is of the order
  `√L`, and `A - C ≥ D - C ≥ 0`. So the sum of squares, averaged over the `j` in the window, is at least
  `c L^{-1/2}`, and cannot decay as `1/L`.
- Literally, "the limit" of each term is zero on both sides in the bulk. What fails is the statement
  at the scale `L^{-1/2}`, and the rate `1/L`. Sites at a fixed distance from the left end are not
  affected: there `x → 0`.

Numerics (`scripts/numerics/tjz_correlations.py`). Exact diagonalization, `L = 3, …, 9`, `t = 1`, `J_z = 1/4`: `A - D`
and `D - C` have no negative eigenvalue up to rounding; at `L = 9` the site `j = 4` has `A = 0.237`,
`D = 0.217`, `C = 0.152`. From the formulas, `D / C` at the centre is `1.436, 1.424, 1.419` for
`L = 32, 64, 128`, and the sum of squares of `D - C` times `√L` is `0.020, 0.019, 0.019`.

What is known: arXiv:2108.10324 (version 2), `draft_fragmentation.tex`, has the formula for `D_jj` and
its asymptotics `(1/3) √(2 / (π L x (1-x)))` by a saddle point approximation (lines 1858 and 1867-1870),
and notes that the `q_k` alone do not give the best bound. So the factor on the diagonal follows
from it. A keyword search in that source found no statement on correlations between different sites, on the
conjecture or on its rate, and two web searches found none either.

## arXiv:2108.10324 (version 2): the pair-flip model in two dimensions

Line numbers refer to `draft_fragmentation.tex`. Each site has one of `m` colours, and the
Hamiltonian changes the colour of two neighbours that have the same colour. In one dimension the
model is fragmented for `m ≥ 3`. In two dimensions the configurations without two neighbours of the
same colour are frozen, and their number grows exponentially with the area for `m ≥ 3`.

**The claim** (lines 1183-1185): "We do not find any Krylov subspaces of larger dimensions, it is likely
that all configurations with at least one dimer can be connected […]. We have numerically verified
this for small system sizes on a square lattice."

Since the numbers of sites of each colour on one sublattice minus those on the other are conserved,
"all" has to be read as "all with the same values of these charges" (the source calls them the
conventional symmetries, line 1193).

### Proposal: a proof for every rectangle

Statement: on the `a × b` square lattice with open boundaries, `a, b ≥ 2`, and for every `m`, two
configurations that both have a pair of neighbours of the same colour are connected by the moves if
and only if they have the same charges.

**Proved in Lean** (`LGTLean/Models/PairFlip/`):

| Statement | Theorem |
|---|---|
| Two configurations are joined by a move exactly if the Hamiltonian, with generic couplings `g^{αβ} + conj g^{βα} ≠ 0`, has a matrix element between them, on every graph | `moveGraph_adj_iff` |
| The charges are conserved on every bipartite graph | `charge_eq_of_reachable` |
| On a flexible bipartite graph with at least two neighbours for each vertex: same fragment if and only if same charges, for configurations with a dimer | `reachable_iff_charge_eq` |
| The same on the `a × b` rectangle, `a, b ≥ 2`, for every set of colours | `rectangle_reachable_iff` |
| Number of fragments: proper colourings, plus the values of the charges of the other configurations | `rectangle_card_fragment` |

A set of vertices is *flexible* if it is connected and a dimer on any edge in it can exchange any two
other vertices on the same side. Flexible sets that share an edge and one more vertex on each side
have a flexible union (`IsFlexible.union`), so that the general theorem also applies to other lattices
made of `2 × 3` blocks; only the rectangles are worked out. The growth of the number of colourings, the
number of values of the charges, periodic boundaries and the examples of graphs for which the
statement fails are not in Lean.

The sketch that led to the proof:

- A pair of neighbours `u, v` of the same colour (a dimer) can take any colour. If `w` is another
  neighbour of `v`, the dimer moves from `u v` to `v w`, and the colour of `w` moves to `u`, on the same
  sublattice.
- At a site with three neighbours, three such moves around it exchange the colours of the two
  neighbours outside the dimer and return the dimer.
- In a `2 × 3` rectangle this gives the exchange of any two sites of one sublattice outside the dimer.
  Two regions with this property whose intersection contains a square have it together: the
  square holds the dimer and one more site of each sublattice. So every larger rectangle has it.
- If a colour is present on both sublattices outside the dimer, exchanges make two of its sites
  neighbours, and this new dimer is recoloured. At the end each colour except one is on one
  sublattice only, in a number given by the charges, and exchanges connect any two such
  configurations. The `2 × 2` square has no exchanges and is a finite case.

Consequence: the number of Krylov subspaces is the number of `m`-colourings plus the number of
values of the charges with a dimer. The first grows exponentially, the second as a power of the area.

A condition on the graph is needed. On a cycle with six sites and `m = 4` there are two classes with the
same charges. A site with three neighbours alone does not give all exchanges either, for example on
some trees.

Numerics: a separate program found one class for each value of the charges on the rectangles `2 × n`,
`n ≤ 7`, and `3 × 3`, `3 × 4`, `3 × 5`, `4 × 4` for `m = 3`, on `2 × 3`, `2 × 4`, `2 × 5`, `3 × 3`, `3 × 4` for `m = 4`,
on `2 × 3`, `2 × 4`, `3 × 3` for `m = 5`, and on `4 × 4` with periodic boundaries for `m = 3`.
`scripts/numerics/pair_flip_grids.py` repeats the smaller cases.

What is known: two web searches and a keyword search in arXiv:1805.07168, 2304.04792, 2308.00738,
2404.07825, 2406.19386 and 2611.19470 found no proof. arXiv:2404.07825 (line 62) states in passing that the
model "is scarred in dimensions larger than one" and cites arXiv:2108.10324.

### Looked at and not pursued

- arXiv:1910.06341, line 378: the width of the distribution of `S_{L/2} S_{L/2+1}` over the eigenstates
  scales as `L^{-1/4}` if the eigenstates are replaced by equal superpositions, "as obtained from Monte
  Carlo simulation". This should follow from the estimates in `Models/TJz/Binomial.lean`, but it is a
  statement on an approximation.

## arXiv:2307.01993 (version 1): the freezing transition of the particle-conserving East model

Line numbers refer to `main.tex`. Particles hop between neighbouring sites `l` and `l + 1` of an open chain
if there is a particle within the distance `r` to the left of `l`. A site is frozen if its occupation is
the same in all configurations of a Krylov sector, and `⟨n_F⟩` is the fraction of frozen sites,
averaged over all configurations with the density `n` (line 121).

**The claims from numerics:**

- line 121, from `10³` samples with `L = 10³`: "`⟨n_F⟩` is zero for `n > 0.5` (thermal phase) and becomes
  nonzero for `n < 0.5` (frozen phase). Furthermore, we find that near the transition,
  `⟨n_F⟩ ∼ (n_c - n)^β` with `β = 1`";
- line 145: the sizes of the thermal regions have a distribution `P(l) ∼ l^{-3/2}` near the critical
  point, and `ξ = ⟨l²⟩ / ⟨l⟩ ∼ (n_c - n)^{-ν}` "with `ν ≈ 2`"; the same is reported for `r = 2`.

The source derives `n_c = 1 / (1 + r)` from the largest sector (line 126 and before).

### Proposal: the exact order parameter

For every range `r ≥ 1`, with `n_c = 1 / (r + 1)`, in the limit `L → ∞` at the density `n`:

`⟨n_F⟩ = 1 - (n / n_c)²` for `n ≤ n_c`, and `⟨n_F⟩ = 0` for `n_c ≤ n < 1`.

So `β = 1`, with the amplitude `2 / n_c`.

**Proved in Lean** (`LGTLean/Models/EastModel/`), for every range `r ≥ 1` and the average of the source over all
configurations with a fixed number of particles:

| Statement | Theorem |
|---|---|
| The hops conserve the records of the walk | `Connected.isRecord_iff` |
| The sites determined by the records are frozen | `IsHoleSite.frozen`, `IsFirstSite.frozen` |
| No others, except near the right end of the chain | `Frozen.isHoleSite_or`, `Frozen.isFirstSite_or` |
| Number of frozen sites up to an error at the right end, for each configuration | `le_numFrozen_add`, `numFrozen_le` |
| Limit `max 0 (1 - (n / n_c)²)` for `N_L / L → n < 1` | `tendsto_frozenFraction` |
| `n_c = 1 / (r + 1)` and `β = 1` with the amplitude `2 / n_c`, as consequences | `frozenLimit_eq_zero_iff`, `tendsto_frozenLimit_div` |

The error of the average number of frozen sites is at most of the order `√L`, relative to the average
number of records (`abs_avg_numFrozen_sub_le`). The model is one of particles with a kinetic
constraint and not a gauge theory. The distribution `P(l)` and the exponent `ν` are not in Lean, and
neither is the version with independent sites.

An independent enumeration by another session, for `r = 1` and `n = 0.4`, gives `0.760, 0.603, 0.540,
0.505` for `L = 5, 10, 15, 20`, with an extrapolation near `0.35`: the corrections for short chains are
large.

The sketch that led to the proof:

- Let a walk go up by `r` at a particle and down by `1` at a hole. An allowed hop from or to the site
  `l` does not change the set of records, the sites where the walk is lower than ever before: the
  particle within the distance `r` to the left keeps the walk above its former minimum at `l`.
- Every record and the `r` sites before it are holes in the whole sector, and a site after a record
  that is not a record is a particle in the whole sector. So these sites are frozen.
- All other sites change, except in the last `r` sites and in a run of particles at the right end of
  the chain. This follows by moving all particles to the left of the site as far to the right as
  possible.
- The number of records is minus the minimum of the walk, `L (1 - n / n_c)` to leading order. After a
  record there is a particle with the probability `n`, and this is the start of a thermal region, which
  has `r + 1` further frozen sites. Hence `⟨n_F⟩ = (1 - n / n_c) (1 + (r + 1) n)`.
- With independent sites, the length of a thermal region and the frozen sites behind it is the time
  at which the walk first reaches `-1`. This gives `P(l) ∼ l^{-3/2}` at `n_c`, and with the variance
  `(r+1)² n (1-n) / (1 - n/n_c)³` of this time also `ν = 2`.

Numerics (`scripts/numerics/east_freezing.py`): the three statements on the frozen sites hold for all
configurations with `L ≤ 11`, `r = 1, 2, 3`. Samples with `L = 4 · 10⁵` give `0.8387`, `0.3608` for `r = 1`,
`n = 0.2, 0.4` (formula `0.84`, `0.36`) and `0.9112`, `0.1906` for `r = 2`, `n = 0.1, 0.3` (formula `0.91`,
`0.19`).

What is known:

- The abstract of the source (line 44) says that "analytic solutions of various diagnostics" and
  simulations give "a set of exact critical exponents". The only analytic results in it are the size of
  the largest sector and `n_c`; `β`, `ν` and the distribution are read from simulations (lines 121, 145).
- arXiv:2004.00096 argues for the exponents `3/2` and `ν = 2` in an approximate model of a chain with
  conserved dipole moment, by a random walk. So the values of the exponents are not new. The new
  part would be the exact function `1 - (n / n_c)²` and a proof for this model.
- arXiv:2503.09452 has the size of the largest sector for general range, and arXiv:2210.02469 an exact
  solution for a model with conserved dipole moment. A keyword search of these papers and of
  arXiv:2210.15607, 2409.15943 and 2501.13930, and two web searches, found no formula for `⟨n_F⟩` in the
  East model.

### Looked at and not pursued

- arXiv:2108.10324, line 1137: the authors expect that the operators for the colours of the unpaired
  sites generate the commutant of the pair-flip model in one dimension. This follows at once, since
  their joint eigenvalues distinguish all patterns.
- arXiv:2604.15820, line 176: all fragments of the spin-1 dipole-conserving chain are not yet
  characterized. This is a question and not a claim.

## arXiv:2311.06773 (version 1) and arXiv:2202.03451 (version 3): sublattice scars of the U(1) quantum link model

**Status: not pursued here.** Claims 1 to 3 are already proved in Lean on the branch `claude/lgt-scar-triangle`
(`two_pow_le_finrank_anomalousZeroModes`, `sublatticeTriangleEquiv`, `chargeConj_eq_of_mem_sublatticeScars`), the
triangle relation for all scars with `O_kin = ±2`. The section is kept for the SU(2) structure, which is on paper
only and may bear on the dimensions of the three spaces of scars, which are open there.

The model is the spin-1/2 U(1) quantum link model on a periodic `L_x × L_y` lattice, both even, with
`H = O_kin + λ O_pot`. Here `O_pot` counts the flippable plaquettes and `O_kin` flips them. A sublattice
scar is an eigenvector of `O_kin` for which all plaquettes of one sublattice are flippable (active) and
none of the other (inactive). Line numbers refer to `main.tex` of arXiv:2311.06773 unless stated otherwise.

**The claims:**

1. arXiv:2202.03451, `QScarsv5.tex`, lines 1534–1537: "We conjecture that the `U(1)` quantum link model also
   hosts an exponential number of anomalous zero modes when `L_x ≫ 1` and `L_y = 4`".
2. Lines 746–747: "We conjecture that such a 'triangle relation' exists for all `(L_x, L_y)` lattices with
   `L_y ≥ 4`". The relation is `O (ψ_{+2} - C_α ψ_{+2}) ∝ ψ_{s,0}` (equation `trianglerelation`), where
   `ψ_{+2}` is a scar with `O_kin = 2`, `ψ_{s,0}` a scar with `O_kin = 0` whose configurations have unequal
   numbers of clockwise and anticlockwise active plaquettes, `C_α` a chirality operator, and `O` a sign that
   depends on which of the two numbers is larger.
3. Lines 606–608: the scars that are not products of singlets also have the charge conjugation
   `(-1)^{L_x L_y / 4}`, "though we do not have an analytic proof in this case".
4. Lines 714–716: "it is striking that the degeneracy of sublattice scars with `O_kin = +2 (-2)` equals"
   that of the scars `ψ_{s,0}`.

### Proposal: the scars form representations of SU(2)

Every link belongs to exactly one active plaquette. So the configurations with all active plaquettes
flippable are the choices of an orientation for each of them, that is `n = L_x L_y / 2` spins 1/2, and
Gauss's law holds for all of them. On these, `O_kin` acts through the active plaquettes as `-2 S^x`,
with `S` the total spin. An inactive plaquette is flippable exactly if its four neighbours have the same
orientation.

Let `L_x, L_y ≥ 4`, so that these four are distinct, and let `W` be the space of states in which the four
spins around each inactive plaquette have no component
of total spin 2. It is invariant under SU(2), as for the ground states of a Klein model.

**The scars with `O_kin = 2m` are the vectors of `W` with `S^x = -m`.** One direction is immediate, since a
state without spin 2 on four spins has no component with all four equal. For the other, an
eigenvector of `S^x` is multiplied by a phase under rotations about the `x` axis. So it has no component
with the four spins all up along any axis orthogonal to `x`, and these vectors span the space of spin 2.

Consequences, on paper:

- **Claim 3**, for all scars and all lattices. Charge conjugation is the product of the `σ^x`, up to
  the convention of the source for its sign, and has the value `(-1)^{n/2 + m}` on a scar with `O_kin = 2m`.
  For `m = 0` this is `(-1)^{L_x L_y / 4}`; for `m = ±1` it is `-1` for `L_y = 4` and `+1` for `6 × 6`, as in lines
  749–751.
- **Claim 2**, on every lattice on which `W` has no spin `≥ 2`, that is without scars with `O_kin = ±4`. Then
  `S^z` maps the scars with `O_kin = 2` injectively into those with `O_kin = 0`. If their configurations have
  only `S^z ∈ {0, ±1}`, as in the source, this map is the left side of the relation, up to a factor.
  A vector of spin 1 has only these values, so the condition follows from the first one.
- **Claim 4**, under the same condition: both numbers count the triplets in `W`.
- **Claim 1**, for every even `L_y ≥ 4`. Divide the lattice into `L_x / 2` vertical strips of width 2. The
  active plaquettes of a strip form a cycle of length `L_y` with two coverings by singlets of neighbours,
  which are linearly independent. Every inactive plaquette has three consecutive members of a cycle
  among its neighbours, so it contains a singlet and has no spin 2. The products over the strips are
  `2^{L_x/2}` linearly independent scars with `O_kin = 0` and `O_pot = L_x L_y / 2`.

**What is new and what is not.** The products of singlets are those of arXiv:2311.06773 (lines 495–524), which
counts the coverings by strips, finds the rank for small lattices by calculation and calls the result
a lower bound. Only the proof of linear independence would be new for claim 1. The invariance
under SU(2), and with it claims 2 to 4, was not found in arXiv:2202.03451, 2311.06773, 2603.03062 or 2403.08892
by keyword, nor by two web searches. The searches do not exclude it.

**Settled on the branch `claude/lgt-scar-triangle`**, in Lean for all even `L_x, L_y ≥ 4`:

- `W` has no spin `≥ 2`: every scar has only `S^z ∈ {0, ±1}` (`nearEqualScars_eq_sublatticeScars`). So claims 2 and
  4 hold without the condition above;
- `W` contains a triplet (`unequalScars_ne_bot`).

**Open:**

- that `W` contains exactly one triplet on every such lattice other than `4 × 4`;
- (proved since) that the rank of the coverings on `(L_x, 4)` is `3 + 2^{L_x/2 + 1}` for `L_x > 4` (line 522); see "Rank of the short singlet
  scars" at the end of this file.

**Numerics.** The dimensions of the spaces of scars with `O_kin = 0, 2, 4` are:

| Lattice | `O_kin = 0` | `O_kin = 2` | `O_kin = 4` | Source, `O_kin = 0` |
|---|---|---|---|---|
| `4 × 2`, `6 × 2`, `8 × 2` | 2 | 0 | 0 | 2 |
| `4 × 4` | 13 | 3 | 0 | 10 + 0 + 3 |
| `6 × 4` | 23 | 1 | 0 | 19 + 3 + 1 |
| `8 × 4` | 53 | 1 | 0 | 35 + 17 + 1 |

The first two rows, the value of charge conjugation and the relation between the scars for `4 × 4` are
checked by `scripts/numerics/sublattice_scars.py`. The rows `6 × 4` and `8 × 4` come from a separate program that is
not in the repository. A run for `6 × 6` did not finish; the absence of spin 2 there follows
from the theorem above.

## arXiv:2508.03802 (version 1): fragmentation of the cubic dimer model

**Status: the layers and the bounds on the number of states are proved in Lean. The refutation of claims 1
and 2 is conditional in Lean**, on a named hypothesis that is a theorem in the literature. Line numbers refer
to `arXiv.tex`.

The model is the spin-1/2 U(1) quantum link model on the cubic lattice with staggered static charges. In
the sector of maximal winding along `z` the fluxes between the layers are frozen, and the states are
stacks of dimer coverings of `L_z` tori of size `L × L`, with `L` even. The winding numbers of each layer are
conserved, and only their sums are winding numbers of the lattice (lines 466–498).

**The claims**, with `N_largest` the largest fragment and `N_total` the dimension of the sector with
winding numbers `(0, 0, W_z^max)`, `L_z = L`, and `n_0`, `n_1` the numbers of coverings of a layer with
winding `(0, 0)` and `(1, 0)`:

1. lines 633–638: "in the thermodynamic limit, 2D lattice planes in the following five winding number
   sectors `(0,0)`, `(0,±1)` and `(±1,0)` have the same number of Fock states", and "`n_1 ≈ n_0`"; the same in
   the appendix from line 1358 on;
2. lines 641–646: hence `lim N_largest / N_total < lim e^{-L ln(5)/2}`. Both limits are zero; what the argument
   gives is a claim on the rate, `-(1/L) ln (N_largest / N_total) ≥ ln(5)/2 = 0.805` for large `L`. By lines
   616–624 `N_largest` is the number `n_0^L` of the stacks with winding `(0, 0)` in every layer;
3. lines 660–666: the leading correction to the entropy density "will also go as `O(α / L²)`, where `α` has a
   weaker dependence on `L` than a logarithm". The fragmentation is weak.

### Proposal: claims 1 and 2 are false, and `α` is a constant

- `n_1 / n_0 → e^{-π/2} = 0.2079`, and not `1`.
- With `θ = Σ_{w ∈ ℤ} e^{-π w² / 2}`, `N_largest / N_total = (θ² + o(1))^{-L}` and `θ² = 2.0150 < √5 = 2.2361`. So for
  large `L` the ratio is larger than the claimed upper bound, by a factor that grows exponentially.
- `α` tends to the constant `ln θ² = 0.7006`. The conclusion of weak fragmentation remains.

**On paper**, from two known theorems:

- arXiv:1310.2603, Theorem `t:gaussian.intro` (line 899): the winding of a random dimer covering of a large torus
  is asymptotically a discrete Gaussian with the weight `exp(-(π/2) (e - μ)ᵗ Σ⁻¹ (e - μ))`. By its formula `Σ` has
  the determinant 1. On an `L × L` torus the symmetry under quarter turns and reflections makes `Σ` the
  identity, and the symmetry `e → -e` gives `μ = 0`. So `n_w / n_0 → e^{-π |w|² / 2}` and `Σ_w n_w / n_0 → θ²`.
- Then `N_total ≤ (Σ_w n_w)^L = n_0^L (θ² + o(1))^L`, which already contradicts claim 2. The opposite bound,
  up to a power of `L`, is the Cauchy–Schwarz inequality for the winding of half of the layers.
- arXiv:1601.06354, Corollary `fluxconec` (`flipconnectorus.tex`, line 620): the coverings of a torus with a given
  flux in the interior of the allowed region are connected by flips, and by line 7 of the same file those with
  a flux on the boundary allow no flip. So the stack of layers with winding `(0, 0)` is one fragment,
  and the largest one for large `L`. The source checks connectivity in examples only.

**Exact counts** (`scripts/numerics/cubic_dimer_layers.py`, transfer matrix in integers):

| `L` | coverings of a layer | `n_0` | `n_1 / n_0` | `Σ n_w / n_0` | `N_largest / N_total` | `5^{-L/2}` |
|---|---|---|---|---|---|---|
| 2 | 8 | 4 | 0.2500 | 2.0000 | 0.800 | 0.200 |
| 4 | 272 | 132 | 0.2424 | 2.0606 | 0.377 | 0.0400 |
| 6 | 90176 | 44176 | 0.2262 | 2.0413 | 0.148 | 0.0080 |
| 8 | 311853312 | 153722916 | 0.2179 | 2.0287 | 0.0511 | 0.0016 |

The ratio `n_1 / n_0` decreases with `L` in this range, away from `1`.

**In Lean** (`LGTLean/Models/CubicDimer/`). Without hypotheses:

| Statement | Theorem |
|---|---|
| With maximal winding a plaquette flip acts on one layer, and the fluxes of each layer are conserved | `IsFlip.exists_layer`, `layerFlux_eq_of_isFlip` |
| The states of the sector are the stacks of states of the layers with total flux zero | `sectorEquiv` |
| `n_0^{L_z}` of them have the flux zero in every layer | `card_zeroStacks` |
| `Z^{L_z} / (a b L_z + 1)² ≤ N_total ≤ Z^{L_z}` for `L_z` even and layers of `a × b` sites with `Z` states | `layerCount_pow_le`, `card_maximalSector_le` |
| The states with flux zero in every layer form one fragment, for `a` and `b` even | `reflTransGen_isFlip_iff` |
| `-(1/L) ln (N_largest / N_total)` is `ln (Z / n_0)` up to `2 ln(L³ + 1) / L`, if `n_0 > 0` | `abs_rate_sub_log_le` |

**Conditional** on `WindingLimit`, the limit of the windings of an `L × L` layer from arXiv:1310.2603:

| Statement | Theorem |
|---|---|
| `n_1 / n_0 → e^{-π/2}`, against claim 1 | `tendsto_card_winding_one_div` |
| The rate converges to `ln θ²`, and `ln θ² < ln(5)/2` | `tendsto_rate`, `log_theta_sq_lt` |
| `N_largest / N_total ≥ e^{cL} e^{-L ln(5)/2}` for some `c > 0` and all large `L`, against claim 2 | `exists_exp_mul_le_ratio` |

Not in Lean: the limit itself, which needs Kasteleyn's formula on the torus with its asymptotics, and that
the fragment of the stacks with winding `(0, 0)` is the largest one. Its connectedness uses
`QuantumDimer.DimerLoop.reflTransGen_move` with `M = 1`, taken over with `Net/HeightMoves.lean` from the
branch `claude/lgt-scar-triangle` without changes.

What is known: two web searches found no correction of these claims. The published version is Phys. Rev. D,
DOI 10.1103/4kzq-t1zs; it was not opened, and it could differ from version 1.

### Strong fragmentation from strict confinement (arXiv:1912.04300, version 3)

Line numbers refer to `manuscript_v3.tex`. The spin chain with the moves `0100 ↔ 0010`, `1011 ↔ 1101` is the
limit of strong confinement of a `ℤ₂` gauge theory with fermionic matter in one dimension, in second order
in the hopping. Lines 118–119, from the numerical values in a figure: "the ratio of the dimension of the
largest emergent subsector within the largest `(n_DW, S^z)` sector to that of the whole sector decreases
exponentially with `L`".

**Proved in Lean** (`LGTLean/Models/StrictConfinement/`), for every `L ≥ 3` and without hypotheses:

| Statement | Theorem |
|---|---|
| The matrix elements of `eq:model` and `eq:Heff2` give the same graph of configurations | `moveGraph_adj_iff`, `moveGraph_adj_iff_effective` |
| Domain walls and magnetization are conserved, so a fragment lies in one sector | `Fragment.exists_subset_sector` |
| A fragment has at most `F_L ≤ φ^{L-1}` configurations (Fibonacci number, golden ratio) | `Fragment.dim_le` |
| The largest sector has at least `2^{L-2} / L²` configurations | `two_pow_le_sectorDim` |
| The ratio is at most `(4 / φ) L² (φ / 2)^L`, with `φ / 2 = 0.809…` | `Fragment.dim_div_sectorDim_le`, `tendsto_ratio` |

- The proof: on the bonds the moves are `110 ↔ 011`, so the string left after deleting pairs `11` is conserved.
  This reduction is standard for diffusing dimers, and the source has the equivalent root configurations.
  What is added is the bound for all `L`.
- Not in Lean: the exact rate of the decay, and the derivation of the spin chain from the gauge theory (the
  duality and the Schrieffer–Wolff transformation of the source). The upper limit `L - 1` of the sum in
  `eq:model` is read as `L - 2`, since the term would otherwise act on a spin `L + 1`.
- Exact enumeration for `L ≤ 18`: the largest fragment has `max_j C(L - 1 - j, j)` states, and the largest sector
  for `L = 18` has 4410 states, as in the source; the ratio falls from `0.33` at `L = 8` to `0.050` at `L = 18`.

## arXiv:2602.10205 (version 1): fragments of the six-vertex ladder

**Status: proved in Lean** for the tile chain, open and on a ring. Line numbers refer to `RK_models.tex`.

The model is the quantum six-vertex model, a `U(1)` lattice gauge theory with a Rokhsar–Kivelson Hamiltonian, on
a narrow torus of length `ℓ` in the sector `n_x = 2`. The source describes its states as tilings of a strip of
length `ℓ` by tiles `A`, `B` of length 1 and `X`, `Y` of length 2 (lines 840–865). A neighbouring pair `AB` or
`BA` is exchanged with `X` and with `Y`. With `S = (X + Y)/√2` and `T = (X - Y)/√2` only `S` takes part in the
moves, and the positions of the tiles `T` are conserved (lines 867–884).

**The claims:**

1. line 1179: "the sector with dimension `∼ 2.73^ℓ` fractures into `∼ 1.62^ℓ` disconnected sectors, with the size
   of the largest sector growing as `∼ 2.41^ℓ`". The appendix (from line 1353) counts the positions of the
   tiles `T`, a Fibonacci number;
2. line 886: "The largest fragment of the Hilbert space is one in which there are no" tiles `T`, and line 157:
   it occupies "an exponentially small fraction of the Hilbert space". No proof is given that it is the largest.

### Result: there are `2^ℓ` fragments

The number `1.62^ℓ` counts the values of the conserved quantities that the source names, the positions of the
tiles `T`. It undercounts the disconnected sectors: a tile `T` cuts the chain, and in each piece between two of
them the number of tiles `A` minus that of `B` is conserved separately. The source uses this charge only for
the whole chain (`eqn:tilechain_charge`), where it has `2ℓ + 1` values at most.

**Boundary conditions.** The source writes the Hamiltonian with the terms `I = 1, …, ℓ - 1` of an open chain
(line 865) and counts tilings of a strip (lines 1332–1370). The six-vertex model itself is on a narrow torus, and
the appendix on the ground state assumes periodic boundary conditions (line 1261). Both cases are treated.

**Proved in Lean** (`LGTLean/Models/TileChain/`), for every length:

| Statement | Theorem |
|---|---|
| In the basis `A, B, S, T` the kinetic term exchanges only `S`, with the amplitude `√2`; the potential term is diagonal | `mix_mix`, `kinetic_mixWord`, `potential_mixWord` |
| The edges of the graph of tilings are the matrix elements of the Hamiltonian of the open chain | `moveGraph_adj_iff` |
| **`2^ℓ` fragments on the open chain** | `card_fragment` |
| The positions of the tiles `T` have `F_{ℓ+1}` values (Fibonacci number) | `card_tPositions` |
| **`2^ℓ + ℓ - 1` fragments on the ring**, for `ℓ ≥ 2` | `card_ringFragment` |
| Open chain: every fragment has at most as many states as some fragment without tiles `T` | `Fragment.exists_isTFree_dim_le` |
| Open chain: a fragment is at most the part `((1 + √2) / (1 + √3))^ℓ / (√3 - 1)` of the space | `Fragment.dim_div_le` |
| Open chain: the largest fragment has at least `(√2 - 1) (1 + √2)^ℓ / (ℓ + 1)` states | `exists_le_dim` |

| Ring, `t > 0`, every real `V`: **every ground state vanishes on all tilings with a tile `T`** | `eq_zero_of_isGroundState_ring` |

**The ground state.** The appendix of the source (lines 1258–1285) replaces every `T` in a ground state by `S` and
finds the same energy, for every `V / t` and periodic boundary conditions. Read for this record, the argument
is complete, and it gives at least one ground state without tiles `T`. The theorem says that there is no
other one: the new state has `S` in fixed positions, while a ground state without tiles `T` has a nonzero
amplitude on every tiling of a fragment. The general statement on matrices is in
`Net/StoquasticGroundState.lean`. The Hamiltonian of the ring is taken in the basis `A, B, S, T`, as in lines
873–882 of the source, with `V_AB = V_S = V_T = 2V`. Exact diagonalization for `3 ≤ ℓ ≤ 8` and ten values
`-10 ≤ V / t ≤ 10` gives a difference of the least energies with and without `T` between `2t` and `40t`.

So the growth `2.73^ℓ` of the dimension and `2.41^ℓ` of the largest fragment in claim 1 are correct, and claim 2,
which the source states without a proof, holds.

**Limits.**

- The formalization starts from the tile Hamiltonian of lines 844–866. The translation of the six-vertex
  model into tiles is given in the source by figures and is not in Lean.
- On the ring the moves are those of the open chain at every position. The source writes no Hamiltonian for
  the ring, and the connection with matrix elements is proved for the open chain only.
- The fragments are the connected components in the basis `A, B, S, T`. The exchange of `A` and `B` in a piece
  between two tiles `T` commutes with all local terms as well, so some fragments split further, and `2^ℓ` is
  a lower bound on the number of irreducible parts.
- Two web searches found no later count.

`scripts/numerics/tile_chain_fragments.py` confirms both numbers by enumeration, for `ℓ ≤ 12`.

### Second: strong fragmentation of the height-conserving dimer model (arXiv:2204.01740, version 1)

Line numbers refer to `2022_04_04_dimer_paper1_arxiv_v1.tex`. Line 550 has the sentence: "We also have strong indications, but not a proof, as discussed below, that this minimal-range hQDM has
strong HSF, so no KS has an entropy density equal to the full entropy density" (HSF: Hilbert space
fragmentation, KS: Krylov subspace). Line 786 has the reason, the spread of apparent dynamical exponents.
arXiv:2607.09580 (version 1, `main.tex`, line 310) reports for its sectors of the `8 × 8` lattice that "a single
giant connected component exhausts the overwhelming majority of basis states".

This is an open question for which no proof is proposed here. Exact enumeration of all states gives the
average part of a symmetry sector that its largest fragment holds, weighted with the dimension:

| Lattice | `4 × 4` | `6 × 4` | `8 × 4` | `10 × 4` | `12 × 4` | `6 × 6` | `8 × 6` | `8 × 8` |
|---|---|---|---|---|---|---|---|---|
| Part | 0.809 | 0.721 | 0.596 | 0.479 | 0.346 | 0.574 | 0.568 | 0.644 |

It decreases quickly with the length at the width 4, but it is larger for `8 × 8` than for `6 × 6`. In the
largest sectors for `8 × 8`, of dimension 387520, one fragment has 379680 states (98 %). So these lattices do
not support strong fragmentation in two dimensions, and they are too small to exclude it. The number of
frozen states for `8 × 8`, 2279320, agrees with arXiv:2607.09580. The program is not in the repository.

## arXiv:2011.10055 (version 1): fragments of the bilayer dimer model

**Status: proved in Lean**: the conservation laws, and the exponential number of fragments with the same labels,
with and without flux. The labels of the source are incomplete; its conclusion of strong fragmentation at finite
flux stands. Without flux the fragmentation is strong too, for every even circumference from 4 on. Found in a search for
fragment counts that rest on the values of conserved quantities instead of connected components.
Line numbers refer to `main.tex`.

The model is the dimer model on two layers of a square lattice, a `U(1)` quantum link model, with the flips of
parallel dimers in all plaquettes (lines 218–240). Dimers between the layers have a charge `±1`, given by the
sublattice. The two layers form directed loops, and the charges inside `φ` loops, counted with sign, have a
conserved sum `Q_φ` (`eq:20`).

**The claim**, for a cylinder of length `L_x` with open ends and finite circumference (line 490): "we investigate the
relative size of the different disconnected subspaces that each can be labelled by a set of values `{Q_φ}` [...]
of the conserved chiral subcharges". From the sizes of these sets, sampled at random, the source infers that the
model is weakly fragmented without flux and strongly fragmented at finite flux density (lines 497, 503–506).

### Result: the labels do not determine the disconnected subspaces

- **On a cylinder of circumference 4 and length `4n` there are at least `2^n` frozen states with the same flux
  and the same values of all `Q_φ`.** There are two frozen states of length 2 with the same labels, a rotation of
  each other around the cylinder. Blocks of these, separated by a frozen block of length 2 with two winding
  loops, give a frozen state for every choice. A plaquette meets two neighbouring blocks at most, so this
  is a finite check, and the labels add up in the same way for both choices.
- So the number of disconnected subspaces for one set of labels can be exponential in the length.

**Exact enumeration** (all states, open cylinder of length `X` and circumference `Y`):

| `X × Y` | states | connected components | values of the labels |
|---|---|---|---|
| `1 × 4` | 9 | 3 | 3 |
| `2 × 4` | 272 | 13 | 9 |
| `3 × 4` | 6345 | 35 | 23 |
| `4 × 4` | 155969 | 121 | 57 |
| `5 × 4` | 3794880 | 347 | 139 |
| `2 × 6` | 3108 | 9 | 9 |
| `3 × 6` | 297296 | 53 | 33 |

`scripts/numerics/bilayer_dimer_fragments.py` has the smaller cases and the family of frozen states for `n ≤ 5`; the rows
`4 × 4`, `5 × 4` and `3 × 6` come from a program that is not in the repository.

**What this does not change.** The components that the labels miss are small: the largest component for each
value of the labels, summed over the values, has more than 98 % of the states in every case above, and 99.97 % for
`5 × 4`. The conclusion of strong fragmentation at finite flux can only become stronger. The conclusion of
weak fragmentation without flux needs that the largest set of labels is dominated by one component. The
enumeration is of no help here, since these cylinders are too short; see the case without flux below.

**What is known.** The model is that of domino tilings of a region with two floors. arXiv:2011.10055 does not
cite this literature.

- *The invariant.* For two equal simply connected floors it is the polynomial `P_t(q)` of arXiv:1404.6509
  (`tilings3D_twofloors_artigo.tex`, line 105), with the `Q_φ` as coefficients; the twist is `P_t'(1)`. By
  `tilings3D_facts.tex`, line 86, two tilings have the same polynomial exactly if they are connected by flips
  after both are placed in a larger box with two floors. Line 336 of the first file has two tilings of one box
  with the same polynomial that are not connected.
- *Exponentially many components with the same twist, on open strips with two floors and width at least 3.* This
  is in arXiv:1912.12102 (`regulardisk.tex`, abstract, lines 261–268; lines 576–592; `lemma:thin`, line 1894),
  and more precisely in arXiv:2209.03109 (`irregdisks.tex`): two random tilings are connected with a probability
  `o(c^N)`, `c < 1` (`thm:sizecomp`, line 208, with line 220 for the strips), also under the condition of equal
  twist (the remark after it). The components are distinguished by the ordered product `Φ` (line 649) of letters
  `a_φ^{±1}`, one for every dimer between the floors, in a group where `a_m` and `a_n` commute only for close
  `m`, `n` (`thm:thinrectangles`, line 230).
- *The same for equal `Q_φ`.* The `Q_φ` with `φ ≠ 0` are the exponent sums of `Φ`, so exponentially many
  components with the same `Q_φ` on open strips follow at once from `thm:thinrectangles`. This is not stated there.
- *Cylinders and tori.* arXiv:2211.10935 (`dominotiling10.tex`, lines 65, 110, 260) treats cylinders and tori with
  one floor only. arXiv:1702.00798 treats three-dimensional tori and other regions that are not simply connected:
  flux and twist decide the connection after refinement; no number of components without refinement was found.

**Not found in these papers**: the cylinder with two floors, whose cross-section is not simply connected and which
has a winding flux, and an explicit family of `2^n` frozen states there with equal flux and equal `Q_φ`. The
exponential number as a phenomenon is due to Saldanha and de Marreiros. The check covers the papers named here and, by
searches in their sources, the companion papers of Milet and Saldanha, Milet's thesis and two later papers of
Saldanha's group on disks, and two searches of the web. A paper of the group on tilings by slabs was only
searched for words, and two further titles of this subject were not read.

**Proved in Lean** (`LGTLean/Models/BilayerDimer/`):

| Statement | Theorem |
|---|---|
| The flux and all `Q_φ` are conserved by the flips, on open cylinders of any length and any even circumference | `Flip.conserved`, `Connected.conserved` |
| The flux does not depend on the height at which it is counted | `flux_add_one` |
| A frozen state is alone in its fragment | `Connected.eq_of_isFrozen` |
| **Circumference 4, length `4n`, every `n`: `2^n` frozen states with equal flux and equal `Q_φ`, no two connected** | `exists_frozen_family` |

Not in Lean: the enumeration. The states of the family have the flux `-3n`; a family without flux and the size of
the fragments are in the next part.

### The case without flux: the ordered word

**Status: proved in Lean** for every even circumference from 4 on: the invariant and strong fragmentation without flux. The family without flux is
for circumference 4. The source finds that without flux "the Hilbert space is only weakly
fragmented" (line 503, also line 497, whose figure has `L_x = 100`, `L_y = 6`), from the values of the `Q_φ`.

**The invariant.** Read the dimers between the layers in the order of `x`, as letters `a_φ^{±1}`. For the
circumference `Y = 2m`, two such dimers in one column differ in `φ` by less than `m`; let `a_φ`, `a_ψ` commute for
`|φ - ψ| < m`. Then the value of the word is conserved, since a flip creates two dimers `a_φ a_φ^{-1}` in one or
two neighbouring columns. It is the map `Φ` of arXiv:2209.03109 (line 649), here for the cylinder.

| Proved in Lean | Theorem |
|---|---|
| Two dimers between the layers in one column have `φ`, `φ'` with `\|φ - φ'\| < m` | `IsState.abs_chirality_sub_lt` |
| **The word is conserved**, for every `m ≥ 1`, every length, every group where `a_φ`, `a_ψ` commute for `\|φ - ψ\| < m` | `Flip.word_eq`, `Connected.word_eq` |
| **Circumference 4, length `12n`: `4^n` states with flux `0` and all `Q_φ = 0`, no two connected** | `exists_flux_free_family` |
| Of the `8^k` ways to exchange `k` closed pieces, at most `32^{k/2}` give the same word (first step of the claim below) | `windowCount_sq_le`, from `productCount_sq_le` in `Net/PingPongCount.lean` |
| **Every even circumference `2r ≥ 4`: every fragment has at most the part `C ρ^X`, `ρ < 1`, of the states with `W = 0`** | `exists_card_fragment_le_flux_zero` |
| The same relative to the states with `W = 0` and `𝒬 = Σ_φ φ Q_φ = 0` | `exists_card_fragment_le_sector` |
| **Finite flux density: for `\|W\| ≤ (1 - η) X` every fragment has at most the part `C ρ^X` of the states with the same `W`** | `exists_card_fragment_le_flux` |
| **For `ε X ≤ \|W\| ≤ (1 - η) X` every set of states with flux `W` and given values of all `Q_φ` has at most the part `C ρ^X` of the states with flux `W`** | `exists_card_labels_le` |
| At `W = 0` some set of states with given `Q_φ` has at least the part `c σ^X`, for every `σ < 1`, and some such set contains at least `c τ^X` fragments, `τ > 1` | `exists_large_label_set`, `exists_many_fragments` |

The family shows that the labels are incomplete without flux. The next two lines are strong fragmentation without flux at fixed circumference, in the
geometry and with the comparison of the source (lines 490 and 506). They include its circumference 6, where the source concludes weak fragmentation from
the labels (lines 497 and 503). They are about the limit of large length; the constants depend on the circumference and are not explicit.
The two lines on finite flux are the two statements of the source (lines 497–506), on the fragments and on the sets of states with given `Q_φ`, by other routes. Only `W` is fixed there, and the second one needs a flux proportional to
the length.

*Argument*, in full with all constants in `docs/conjectures/bilayer_dimer_flux_free.md`: windows of the cylinder in which the
state is one of eight closed pieces without flux occur with a positive density. Exchanging these pieces for each other changes nothing
else, in particular not `W`. Their words are `x^{±1} y^{±1} x^{±1} y^{±1} x^{±1} y^{±1}` with eight choices of the signs, where
`x = a_{φ+1} a_φ^{-1}` and `y = a_{φ-1} a_φ^{-1}` generate a free group. By a ping-pong argument in `ℓ²` every
such window reduces the probability of a given word by the factor `1/√2`. The condition `W = 0` costs a factor of order `X`.

For the circumference `2r` the letters `a_{φ+1}` and `a_{φ+r+1}` are used. The circumference going to infinity together with `X` is not covered.
The literature on open strips has the corresponding theorem (`thm:sizecomp` of arXiv:2209.03109); its proof was
not compared.

**Numerics.** `scripts/numerics/bilayer_dimer_words.py` confirms the conservation for all states of the cylinders `2 × 4`,
`3 × 4`, `4 × 4` and `2 × 6`. Uniform samples, only those with `W = 0`; circumference 4 from the script,
circumference 6 from a program that is not in the repository:

| `Y` | `X` | samples | length of the word / `X` | `Σ\|Q_φ\| / X` | empty word |
|---|---|---|---|---|---|
| 4 | 50 | 610 | 0.039 | 0.038 | 0.298 |
| 4 | 100 | 425 | 0.038 | 0.034 | 0.087 |
| 4 | 200 | 319 | 0.035 | 0.029 | 0.031 |
| 4 | 400 | 224 | 0.033 | 0.025 | 0 |
| 4 | 800 | 161 | 0.032 | 0.020 | 0 |
| 6 | 50 | 623 | 0.050 | 0.050 | 0.236 |
| 6 | 100 | 464 | 0.045 | 0.044 | 0.047 |
| 6 | 200 | 333 | 0.039 | 0.036 | 0.006 |
| 6 | 400 | 196 | 0.035 | 0.028 | 0 |

- There is one letter in 20 to 30 columns. This is why one component has more than 98 % of the states for each label in
  the table of the enumeration: these cylinders are too short.
- For `X = 100`, `Y = 6`, the size in the figure of the source, about 5 % of the sampled states with `W = 0` have all
  `Q_φ = 0`, so the set of states with all labels zero is not dominant even before the finer invariant is used.

### Looked at in the same search and not pursued

- arXiv:2405.08273 and arXiv:2604.12907: in the passages on counting, which were read for this search, the
  number of fragments is given as exponential or by a lower bound, so that finer components do no harm.
- arXiv:2604.15820: the source says itself that its labels do not distinguish all fragments.

## Fragments of the quantum drums (arXiv:2208.13800v3)

Found on 2026-12-26 in a search for counts of Hilbert-space fragments argued by numerics or heuristics. The failure of
both printed upper bounds is proved in Lean. Line numbers refer to `2dmodel_v4.tex`.

**Model.** Particles on an `L × L` square lattice with open boundary, no two on neighbouring sites, with ring exchange on
elementary plaquettes. A "drum" is the fragment of a reference state: particles at `x - y ≡ c (mod 4)` for the
"checkerboard drum", `x - y ≡ c (mod 3)` for the "close packed drum". With `φ` the golden ratio:

| Claim, "when `L ≫ 1`" | Lines | Argument given |
|---|---|---|
| Close packed: `(φ^{1/6})^{L²} < N < 4[(φ^{1/6})^{L²} + (2^{1/9})^{L²}]`, so `N ~ (1.08351…)^{L²}` | 2403–2415 | "all the Fock states can be generated (in fact, overcounted) by considering all combinations of such parallel wires as well as their perpendicular counterparts and the simultaneously flippable elementary plaquettes and their lattice translations" (2397–2401) |
| Checkerboard: `(φ^{1/4})^{L²} < N < 4 (φ^{1/4})^{L²}`, so `N ~ (1.12784…)^{L²}` | 2339–2349 | "All the Fock states of this drum can be generated (in fact, overcounted) by considering simultaneous fluctuations of wires along either of the diagonal directions" (2333–2335) |
| The checkerboard drum "generates the largest Hilbert space fragment for this model" | 2466–2469, 3739 | It maximizes the number of states of parallel wires |

arXiv:2612.27851v1 (`Main_SciPost_LaTeX.tex`) repeats both growth rates as "shown" (line 277). Its table of fragment
dimensions for `L = 6, …, 12` (lines 324–342) agrees with the numbers below. It gives 50146287 states for the
close packed drum at `L = 12`, where the upper bound is 676872; the paper does not comment on this.

**Proposal 1: the close packed bound is false.** The count leaves out states in which wires of different directions
fluctuate in different regions.

- By exhaustive search the largest of the three fragments is above the printed upper bound from `L = 7` on:

  | `L` | 6 | 7 | 8 | 9 |
  |---|---|---|---|---|
  | fragment | 89 | 473 | 2696 | 22530 |
  | printed upper bound | 135.8 | 377.8 | 1231.0 | 4698.9 |

- *All large `L`, argument on paper with one finite count.* In a `6 × 6` block keep the last row and column, and everything
  outside, in the reference state. The other `25` sites then have `24` reachable states (search). Blocks of this
  kind do not influence each other, because each block only borders on frozen rows and columns. So `N ≥ 24^{n²}` for `L = 6n`,
  against `4 (17.95^{n²} + 16^{n²})` for the printed bound: it fails for every `n ≥ 3`, and the growth rate is
  at least `ln 24 / 36 = 0.0883`, not `ln φ / 6 = 0.0802`. A `9 × 9` block has 2328 states and gives `0.0957`.

| Proved in Lean, `LGTLean/Models/QuantumDrum/ClosePacked.lean` | Theorem |
|---|---|
| `24^{⌊L/6⌋²} ≤ N` for every `L` | `le_ncard_drum` |
| **The printed upper bound fails for every `L ≥ 126`** | `printed_bound_lt_ncard_drum` |
| It fails for `L = 6n`, `n ≥ 3` | `printed_bound_lt_ncard_drum_six_mul` |
| For `L = 6n` the growth rate is at least `ln 24 / 36`, and this is larger than `ln φ / 6` | `le_log_ncard_drum`, `log_goldenRatio_div_lt` |

The reference state has particles at `x ≡ y (mod 3)`. The other two positions relative to the corner, the true growth rate and the
printed lower bound are not treated. The sizes `L = 7, 8, 9` in the table are numerical; `L = 18` is the first size covered by a theorem.

**Proposal 2: the checkerboard bound is false, and the drum is a quantum dimer model.** *The bound is
refuted in Lean by another route, see the table below; points 1 to 5 are a proof on paper with one finite count.* Let the reference state have its particles at `x - y ≡ c (mod 4)`. Call a plaquette with the lower corner `(x, y)` even or odd with
`x - y - c`, and include the plaquettes cut by the boundary, so that every site lies in exactly two odd plaquettes.

1. *Conserved numbers.* In the reference state the even plaquettes have two particles or none, and every odd plaquette has one (a cut one: one
   or none). A move on an even plaquette removes one particle from each of the four odd plaquettes around it and adds one to each. Moves on odd
   plaquettes need two particles there. So all moves are on even plaquettes, and the particle number of every odd plaquette is conserved.
2. *Independent squares.* Divide the plane into squares of `M × M` sites, `4 | M`, each with the reference state at the same position. Choose any
   state of the drum of `M × M` in every square. Each odd plaquette on a border has in total one particle, as in the reference state, since each of its parts
   keeps its number. Two neighbouring sites lie in a common odd plaquette, so the exclusion holds across the borders. Moves in
   one square therefore never disturb another one, and `N(k M) ≥ N(M)^{k²}`. Here nothing has to be frozen.
3. *The bound fails.* `N(12) = 52272725` for even `c`, and `φ^{36} = 33385281.99…`. So `N(12 k) ≥ 52272725^{k²}`, which is larger than the printed
   `4 φ^{36 k²}` for every `k ≥ 2`, because `1.5657^4 > 6`. The growth rate is at least `ln N(12) / 144 = 0.1234 > ln φ / 4 = 0.1203`.
   For other `L` and `c` keep the rest of the lattice in the reference state and shift the squares; the bound fails for all large `L`.

The number `N(12)` is in the table of arXiv:2612.27851 (line 338) as the dimension of this fragment; here it was found as a number of matchings in two ways (determinant and
transfer matrix), which gives the fragment by the next point.

4. *Every matching is reached.* Take the odd plaquettes with one particle as unit squares of a lattice turned by 45°, and the sites as the edges between
   them. By 1 the states become perfect matchings, that is domino tilings of a region `R`, and a move turns two parallel dominoes. All
   odd plaquettes that are not cut belong to `R`; of the cut ones along one side every second one does, each attached to an uncut one. For `L ≥ 3` the region is connected,
   and it has no hole, since a missing square lies at the boundary and is connected to the outside. No two squares of `R` touch only in a point: around the centre of an uncut
   even plaquette at most two squares are cut ones, and they are neighbours of an uncut one; around a centre outside, one of the two cut
   squares is missing, except at a corner, where the two squares share the corner site as an edge. So `R` is a simply connected region, and any two
   domino tilings of it are connected by flips, by the known theorem on such regions (Thurston). Conversely every matching satisfies the
   exclusion, since neighbouring sites share an odd plaquette. So `N` is the number of matchings. The search confirms it for `L = 4, …, 8`.
5. *The growth rate* is `G / (2π) = 0.1458`, `G` Catalan's constant, a factor `1.157` and not `1.128`. Above: for `4 | L` a state continued periodically is, by 2, a
   matching of a torus with `L²` edges and `L²/2` vertices, and these have the entropy `G / π` for each vertex. Below: the reference state is a set of strips
   of two rows of vertices with all dimers across the strip, so the large rectangles of vertices can be filled with any matching while the rest stays in the reference state, and by 4
   all these are reached. Rectangles have the same entropy. Other `L` lie between neighbouring multiples of `4`.

- The fragment is above the printed upper bound for every even `L` computed from `14` to `34`: `75303043200 > 6.96 · 10^{10}` at `L = 14`. At
  `L = 10` and `12` it is below.
| Proved in Lean, `LGTLean/Models/QuantumDrum/Checkerboard.lean`, `CheckerboardMoves.lean` | Theorem |
|---|---|
| `8289731^{(⌊L/16⌋ - 1) ⌊(L-10)/8⌋} ≤ N` for every `L` | `le_ncard_checkerboardDrum` |
| **The printed upper bound fails for every `L ≥ 1600`** | `printed_bound_lt_ncard_checkerboardDrum` |
| `ln φ / 4 < ln 8289731 / 128`, that is `0.1203 < 0.1245` | `log_goldenRatio_div_four_lt` |

The Lean proof uses neither the count `N(12)` nor the flip theorem. It takes the wires in pairs and adds to the turned plaquettes of both wires those
between two turned ones. Along a pair these are words in five letters with a growth `2.813 > φ² = 2.618` for each position. Pieces of 16
positions with the last one kept in the reference state are independent, and each has `8289731 > φ^{32} = 4870847` words. The size `1600` comes from a rough estimate
of the boundary. The reference state has particles at `x ≡ y (mod 4)`. Not in Lean: points 2 to 5, in particular the rate `G / (2π)`. The flip theorem in point 4
and the entropy of dimers in point 5 are quoted from memory as known results; no source was opened for them.

**Not contradicted.** Strong fragmentation itself: the source compares with the entropy constant `κ ≈ 1.503` of hard squares (lines
1974–1983), and `1.157 < 1.503`. That the checkerboard drum is the largest fragment is unproved: the argument compares
only states of parallel wires. For `L = 7, …, 11` the close packed drum is the larger of the two (table of arXiv:2612.27851).

**Numerics.** `scripts/numerics/quantum_drum_dimers.py` reproduces the numbers of this section, except the table of arXiv:2612.27851.

### Reserve

arXiv:2210.02469 (dipole-conserving chain, not a gauge theory), file `main.tex`: the fragment of the uniform state "is precisely the
LKS at n = 1" (line 219), the largest one, "checked by explicit numerical enumeration" for `L ≤ 15` (line 220). No idea for a proof, and later
literature was not searched.

## Sizes of fragments: two candidates of 2027-01-01

Found in a search for printed counts and growth rates of fragments. The Lean proofs are named below. The numbers are from
`scripts/numerics/fragment_counts.py`.

**1. The largest fragment of the three-site dipole chain** (arXiv:1910.01137v2, `AmalgamatedShattering.tex`). Open spin-1 chain with all three-site
moves that conserve charge and dipole moment. Claims:

- "The largest subsector for three-site gates is numerically observed to contain exactly `binom(L-1, ⌊(L-1)/2⌋)` states" (line 153).
- arXiv:1910.06341v2, `sliom_0220.tex`: "one can check numerically that the largest connected sectors all have zero defects" (line 791), and the conserved
  quantities given there were "numerically confirmed" to label all connected sectors uniquely (line 732).

**The first claim is proved in Lean for every `L`**: `LGT.DipoleChain.isGreatest_ncard_fragment` in `LGTLean/Models/DipoleChain/LargestFragment.lean`. *Proof.* Let `e_i` be the sum of the first `i` charges, the electric field of a gauge theory with these charges. All
steps of `e` are `0` or `±1`; a move changes `e_i` and `e_{i+1}` by `∓1`, and keeps the steps allowed, so `e_{i+1} - e_i = ±1` before and `∓1` after: **a move exchanges two
neighbouring values of `e`, one even and one odd.** So within a fragment the sequence of the even values is fixed, that of the odd values too, and a state is
determined by the set of the `i` in `{1, …, L-1}` with `e_i` odd, which has a fixed size `k`. Hence a fragment has at most `binom(L-1, k)` states. For values in
`{0, 1}` every exchange is allowed, all sets are reached, and `k = ⌊(L-1)/2⌋` gives equality.

- Search for `L = 3, …, 10`: the largest fragment is `2, 3, 6, 10, 20, 35, 70, 126`, as claimed. Another program gave the same up to `L = 15`.
- The two sequences and the total charge distinguish all fragments for `L ≤ 10`, **but not for `L = 11`**: 27719 fragments, 27715 values. The fields
  `0 -1 -1 0 1 0 -1 -2 -1 0 0 -1` and `0 0 0 -1 -2 -1 0 1 0 -1 -1 -1` have the same sequences, but `1` comes before `-2` only in the first one.

**The labels of arXiv:1910.06341 are complete, in Lean for every `L`**: `LGT.DipoleChain.mem_fragment_iff_label` in `LGTLean/Models/DipoleChain/Labels.lean`, with the
signs of the first and last charge, the signs of the defects, and the dipole moments between them. Step (b) is `mem_fragment_iff` in `Classification.lean`. *Proof.* Let two values of the field *commute* if they differ by exactly one.

(a) *Invariant.* A move exchanges two neighbouring values that commute. So the order of any two values that do not commute is fixed, equal values included. These orders and the
total charge contain the two sequences.

(b) *Two configurations with the same orders and the same charge are connected.* Let `P`, `Q` be their fields at `0, …, L`, equal up to some value `z`, and then `c` in `P` and `d ≠ c` in `Q`. Both are
first among what remains, so they commute, `|c - d| = 1`. In `Q` only values commuting with `c` stand before the next `c`; they have one parity and are
neighbours, so they are equal: `Q = z d^s c w…`, and in the same way `P = z c^r d w'…`. In `Q` the value `c` can be moved to the front by exchanges, `z d^{s-j} c d^j w`, unless `w` does not
fit after `d`. That happens only for `w = 2c - d`. In `P` the value `d` can be moved to the front unless `w' = 2d - c`. Both cannot fail: `2c - d` and
`2d - c` differ by three, so their order is fixed, but the first `2d - c` comes before the first `2c - d` in `P` and after it in `Q`. So one of them can be changed to agree with the other for
one more place. The last value `e_L` never moves: if the first `c` of `Q` were the last place, all of `P` after `z` would consist of `d^s` and one `c`, with `c` both first and last.

(c) *The labels of the source determine the orders.* Between two defects the field takes two values `h`, `h + 1`. Collect equal values into groups: a value shared by successive regions is one group, a value that occurs in one
region only is its own group. The signs of the defects give the values and the order of the groups. The dipole moments give their sizes, one after the other: for a region that begins with a defect `+`, at the
site `x`, the moment is minus the number of the values `h + 1` in it if the next defect is `-`; and if it is `+`, the moment is the number of all values up to the last `h` of this region.
The other sign is the mirror image, and the two end regions are treated in the same way with the known length `L`.

Search: for `L = 8, …, 12` and `14` the numbers of fragments, of values of the orders in (a), and of values of the labels of the source are equal (390049 for `L = 14`).

*Earlier work on these two claims* (searched on 2027-01-01: arXiv listings by keyword, two web searches, the sources below).

- **The classification was known.** arXiv:2108.10324v2, `draft_fragmentation.tex`, appendix "Canonical Configurations in the Spin-1 Dipole-Conserving Model" (from line 2670): every state is brought by moves to a
  canonical configuration, which is fixed by the charge and the dipole moment of each "cluster", a region between defects (lines 2716–2747). "Each of these canonical configurations generates a different Krylov subspace" (line 2747).
  This is an argument for the completeness, with steps such as "It is easy to see that this is always possible". It also gives the number of fragments, `2 P_{L+1} - 1` with the Pell numbers `P` (`eq:commutantdimdipole`), which
  agrees with all the counts here for `L = 3, …, 15`. So `mem_fragment_iff_label` is a formal proof of a known result, by another route. The number of fragments is not in Lean.
- **The size of the largest fragment**: no proof was found. arXiv:2308.16241v2, `main2.tex`, line 959, still calls the fragment without defects "numerically observed to be the largest Krylov subspace". Its size follows from
  the map to bond spins in arXiv:1910.06341; the part for which no source was found is that no other fragment is larger. A short argument of this kind may still be known.

**2. Strong fragmentation of the confined PXP chain** (arXiv:2103.09773v1, `main.tex`), the strict-confinement limit of a `U(1)` gauge theory in one dimension. The fourth-order
Hamiltonian `eq:Heff4` moves an excitation by two sites, `010001 ↔ 000101`, on a ring without neighbouring excitations. Claim: the largest fragment is an exponentially small
part of the largest symmetry sector (`eq:Strong HSF`). Evidence: a plot over `L`, "suggesting that both [Hamiltonians] exhibit strong HSF" (line 416), "indicating" (line 422).

**Proved in Lean for the fourth-order Hamiltonian and even `L = 2m ≥ 4`**, `LGTLean/Models/ConfinedPXP/StrongFragmentation.lean`: every fragment has at most the part
`14 m (m+1) (2/φ²)^m` of the sector `Z_π = 0` (`ncard_fragment_le_sector`), hence also of the largest sector (`ncard_fragment_le_maxSector`). The bound for `Z_π = 0` comes from two halves of
the ring with opposite imbalance and the Cauchy-Schwarz inequality. *Proof for the largest sector on paper.* A move keeps the excitation on its sublattice and does not pass another one. So the sequence of sublattices, read around the ring, is fixed up to a
rotation, at most `L` possibilities. Each pair of sites `{2y, 2y+1}` has at most one excitation, and the set of occupied pairs together with the sequence determines the state. So a
fragment has at most `L 2^{L/2}` states. There are at least `φ^L` states in total and at most `L + 1` values of `Z_π`, so the largest sector has at least `φ^L / (L+1)`, and the ratio is at most
`L (L+1) (√2/φ)^L`, with `√2/φ = 0.874`. On paper only: the nested Hamiltonian `G^(4)` has fewer moves and one more conserved quantity with `O(L)` values, so the same holds with one more factor `O(L)`.
The source takes the sector `Z_π = 0`, the largest one in its words.

| `L` | 14 | 16 | 18 | 20 |
|---|---|---|---|---|
| largest fragment, `Z_π = 0` | 70 | 160 | 315 | 560 |
| sector `Z_π = 0` | 127 | 313 | 778 | 1941 |

**Reserve.** arXiv:2304.02669v1 (`draft_arxiv_2023_04_05.tex`): hard-core particles on the rhombus chain and the Lieb lattice are strongly fragmented "for all fillings" (abstract). The source has an argument for
low filling (lines 118–124); for the other fillings "a scaling collapse strongly suggests" it (line 132). Finite blockades never move, so exchanging two local patterns with and without
a blockade at equal particle number should give a proof at every filling strictly between `0` and `2/3`. Not worked out; the count at fixed filling is the longer part.

## Resonant bonds of the lattice Schwinger model (arXiv:2409.08320v2)

Found on 2027-01-01 in a search restricted to gauge theories: ten keyword listings of arXiv, and about 25 TeX sources read by keyword. Line numbers refer to
`main_v3.tex`. Earlier work: one web search and the sources of the arXiv papers listed under disorder-free localization and under localization or fragmentation in the Schwinger model,
searched by keyword, show neither the number of resonant bonds nor the width `N^{1/4}`.

**Model.** The Schwinger model on `N` sites with background charges `q_j ∈ {-1, 0, 1}`, the gauge field eliminated, `θ = π`, `m = 0`, in the sector with total spin zero. For strong coupling `J / w → ∞` the exchange of
opposite spins at `ℓ, ℓ+1` is resonant only if (`eq:resonant_hop_condition`, lines 294–297) `Σ_{j<ℓ} σ_j + 2 Σ_{j≤ℓ} q_j = (ℓ mod 2) - 1`. Claims:

- "We find numerically that, for a random state in the half-filling sector and a random charge sector, the chance that [the] condition is satisfied for the central bond is `O(N^{-1/2})` for large `N`" (line 488). Derived from it: the mean
  entanglement entropy `∝ N^{-1/2}` and its deviation `∝ N^{-1/4}` (line 489).
- The eigenvalues in the degenerate levels are sums `Σ_j ε_j` over independent "active regions", which "will typically remain small, but increase in number"; "The width of this distribution would also grow as `O(√N)`" (lines 342–344).

**Proposal: the first claim is true, and it makes the width smaller, of the order `N^{1/4}`.** *On paper.* For fixed charges the condition prescribes the value of `Σ_{j<ℓ} σ_j`. In the sector with total spin zero its probability is at most
`max_k binom(ℓ-1, k) binom(N-ℓ+1, N/2-k) / binom(N, N/2) ≤ C √(N / (ℓ (N-ℓ)))`. So:

- for the central bond it is at most `C / √N`, **for every choice of the charges**, not only on average;
- the mean number of resonant bonds is at most `C Σ_ℓ √(N/(ℓ(N-ℓ))) ≤ C' √N`, also for every choice of the charges. So active regions cover only a part `O(N^{-1/2})` of the chain;
- the hopping term `H_res` restricted to the degenerate levels has matrix elements `w` between states that differ by one resonant exchange. So `tr H_res² / tr 1 = w² ·` (mean number of resonant bonds) `≤ C' w² √N`, and the width of the
  distribution of its eigenvalues, over all levels together, is at most of the order `w N^{1/4}`.

As an upper bound `O(√N)` is correct. As a statement on the growth it is not: it would need a number of active regions proportional to `N`, while line 488 gives `√N`. Single Krylov subspaces with more resonant bonds exist; they are rare.
The conclusion the source draws in the same sentence, that towers mix more as `N` grows, still holds with `N^{1/4}`.

*Numerics*, exact sums in `scripts/numerics/schwinger_resonant_bonds.py`, checked by enumeration for `N = 4, 6, 8`:

| `N` | 16 | 64 | 256 | 512 |
|---|---|---|---|---|
| `√N ·` probability, central bond, random charges | 0.7825 | 0.8197 | 0.8299 | 0.8316 |
| mean number of resonant bonds `/ √N`, random charges | 0.4944 | 0.5692 | 0.6103 | 0.6229 |
| bound for every choice of the charges, `/ √N` | 1.0230 | 1.1332 | 1.1920 | 1.2097 |

The local limit theorem gives `√(24/(11π)) = 0.8334` for the first line. The matching lower bound for the mean number is numerical only.

| Proved in Lean for every choice of integer charges, `LGTLean/Models/Schwinger/ResonantBonds.lean` | Theorem |
|---|---|
| The exchange of opposite spins conserves `H_ZZ + H_q` exactly under the condition of the source | `diagonalEnergy_exchange_iff` |
| Central bond: the condition holds for at most the fraction `√(8/N)` of the states | `card_condition_central_le` |
| The mean number of resonant bonds is at most `4√2 √N` | `sum_card_resonantBonds_le` |
| `tr (H^[1])² ≤ 4√2 w² √N · tr 1` | `trace_resonantHopping_sq_le` |

**No second candidate** was found in this search. The other sources had no precise claim within reach, for example towers of states and revival periods read from numerical values.

## Rank of the short singlet scars (arXiv:2311.06773v1, lines 511–532)

Found again on 2027-01-01 in a search for counts of zero modes and exact scars; it was listed above as open.
**The claim of the source is proved in Lean**: `LGT.QuantumLink.finrank_shortSinglets` (`3 + 2^{L_x/2+1}` for every even `L_x ≥ 6`) and `finrank_shortSinglets_four` (`10`), in
`LGTLean/Models/QuantumLink/SingletRank.lean` and `SingletColumns.lean`.
Line numbers refer to `main.tex`.

**Claim.** A short singlet scar of one sublattice is a covering of the active plaquettes by parallel dimers in strips of width two, vertical or horizontal. There are
`2^{L_x/2+1} + 2^{L_y/2+1} - 4` of them. For `L_y = 4`: "For a `(4,4)` lattice, 10 out of 12 such dimer coverings are linearly independent scars while the number appears to be
`3 + 2^{L_x/2+1}` for `L_x > 4`" (lines 519–522, from `L_x = 6, 8, 10`). For general lattices the source gives `𝒪(2^{L_x/2+1} + 2^{L_y/2+1} - 4)` as a lower bound (lines 523–525).

**General formula**, for all even `L_x, L_y ≥ 4`: the rank is `2^{L_x/2+1} + 2^{L_y/2+1} - 4`, minus one if `L_y = 4` and minus one if `L_x = 4`. This contains both numbers of the source.

- *Numerics*, `scripts/numerics/singlet_scar_rank.py`, rank of the matrix of overlaps modulo a prime. It is equal to the formula for `4×4` (10), `6×4` (19), `8×4` (35), `10×4` (67), `12×4` (131), `6×6` (28), `8×6` (44), `10×6` (76),
  `8×8` (60), `10×8` (92). The source has the cases up to `10×4` and `6×6`. Modulo a prime the rank can only be too small.
**The vectors.** Fix one sublattice of active plaquettes; all of them are flippable and carry a spin 1/2, clockwise or anticlockwise. A covering `c` gives the vector `ψ_c = ∏ (1/√2)(|A,C⟩ - |C,A⟩)` over its dimers
(line 466), in the space of the configurations of these `L_x L_y / 2` spins. The orientation of a singlet changes only the sign of `ψ_c`, so the rank does not depend on it. Here all singlets go from an even to an odd column. The rank counted is that of the `ψ_c` for one sublattice.

**Proof on paper for `L_y = 4`: the rank is `3 + 2^{L_x/2+1}` for every even `L_x ≥ 6`, and `10` for `L_x = 4`.** Let `L_x = 2n`. Every column has two active plaquettes. The coverings are

- `V_0(σ)`, `σ ∈ {±}^n`: the columns `2k, 2k+1` are joined by two dimers, in one of two ways `σ_k`; `V_1(σ)`: the same for the columns `2k+1, 2k+2`. These are `2 · 2^n` vectors. The uniform horizontal coverings are among them;
- four more horizontal coverings `h_1, …, h_4`. Each has one dimer between any two neighbouring columns, and they form one ring around the torus.

1. *Types.* Divide the two spins of each column into singlet `s` and triplet `t`. This splits the space into `2^{2n}` orthogonal parts, one for each word of types.
2. *Vertical coverings.* For two columns joined by two dimers, the two ways give `T + S` and `T - S`, up to signs, where `T` joins the triplets of both columns to spin zero and `S` is the product of their singlets. So the span of the `V_0(σ)` has the basis of the `2^n`
   products with `T` or `S` for each pair, of the type with `t t` or `s s` on each pair; the same for `V_1` and the shifted pairs. A word occurs for both only if it is constant. For all `s` the two vectors are equal up to a sign: **this is the one relation**. For all `t` they are two different
   pairings of `2n ≥ 4` triplets and not proportional. So the vertical coverings have the rank `2 · 2^n - 1`.
3. *The four others.* The exchange of the two spins of a column permutes `h_1, …, h_4`: all exchanges in even columns, and all in odd columns, generate a group of four elements that acts on them simply transitively, `h_g = g h_1`. On a part with the word `ε` the element `g`
   is a sign `χ_g(ε)`, given by the parities of the numbers of `s` in the even and in the odd columns. Along the ring, `h_1` is a matrix product state `tr(M_1 ⋯ M_{2n})`, where `M` is a multiple of the identity for a singlet column and a Pauli matrix for a triplet column. So its part in `ε` is zero only if `ε` has exactly one `t`.
4. *Independence.* Let `Σ e_g h_g` be in the span of the vertical coverings. Take words that do not occur for these, one for each pair of parities: `s` only in column 0; only in column 1; only in 0 and 2; only in 0 and 3. For `n ≥ 3` the last one is not a vertical word, since the columns 0 and 3 are not neighbours. The
   part in `ε` gives `Σ_g e_g χ_g(ε) = 0` for the four different characters, so `e = 0`. Total rank `2^{n+1} - 1 + 4`.
5. *`4 × 4`.* For `n = 2` the word with `s` in one even and one odd column is always vertical, and there the part of `h_1` and the product of `S` and `T` are both the unique state of the two triplets with spin zero. So the combination of the `h_g` with this character lies in the span of the vertical coverings, and the other three
   are independent of it: the rank is `7 + 3 = 10`.

`scripts/numerics/singlet_scar_columns.py` confirms the steps for `L_x = 4, 6, 8`: ranks 7, 15, 31 of the vertical coverings, and components of a horizontal covering that vanish exactly for one triplet column.

**`L_x, L_y ≥ 6`, our extension, not a claim of the source: not proved.** For `6×6` and `8×6` each covering has a configuration on which all other coverings vanish (enumeration), which would give independence; the general construction is not written down.

*In Lean* the argument is shorter than above. Each `h_g` has a configuration with opposite spins only in the columns 0 and 3 on which all other coverings vanish, so steps 1 and 3 are not needed. For the vertical coverings the coefficients of a
common vector of both divisions depend only on the number of strips of one kind modulo two, and one further configuration leaves one free number.

**Earlier work.** The lower bound `2^{L_x/2}` is in Lean (`linearIndependent_stripState`). No later paper with the rank was found: one web search, one arXiv query, and the sources of arXiv:2202.03451 and arXiv:2603.03062.
The four-spin relation is standard.

## Walsh coefficients of the maximally coupled magnetic term (arXiv:2211.10497v1)

Found on 2027-01-01 in a search for gauge violation, energy penalties and Trotter errors. Line numbers refer to `main_arxiv_submission_v1.tex`.
**In Lean**, no hypotheses beyond the parameter ranges: `LGTLean/Models/DualMagneticTerm/WalshCoefficients.lean`, namespace `LGT.DualMagneticTerm`.

| Statement | Theorem |
|---|---|
| the coefficients, for `0 < b ≤ π` | `abs_coeff` |
| `(G^N - \|D\|^N)/2 ≤ ‖a‖₁ ≤ G^N` | `le_sum_abs_coeff`, `sum_abs_coeff_le` |
| `1 < G` for `n ≥ 1`, `b/2^n < π/2`; `\|D\| ≤ 1` | `one_lt_growth`, `abs_smallRate_le` |
| at most `(2 δt/(g² θ_min))²` rotations kept, for every `N`, `n` | `card_kept_le` |
| none kept for large `N`, for `n ≥ 1`, `b/2^n < π/2` | `eventually_kept_eq_empty` |

**The object.** In the `U(1)` theory in 2+1 dimensions with the magnetic Gauss law solved, `H_B` contains `cos(B_1 + … + B_N)`, `N = N_p` plaquettes. Each `B` has the `2^n` values `-b + 2 b l / 2^n` on `n = n_q` qubits, `b = b_max ≤ π`.
The time step is written in Walsh functions `w_S` (products of `Z` over the set `S` of qubits), with the angles `2 δt a_S / g²`; rotations below a cutoff `θ_min` are dropped.

**Claims.**

1. Line 728: the `L_1` norm of the coefficients grows exponentially for `6 ≤ N n ≤ 21`. "While we were unable to show that `||a||_1` will grow exponentially analytically, we expect the exponential growth to continue".
   For each `n` studied it "grows at least as fast as `2^{(N_p n_q-5)/4}`".
2. Line 953: with the cutoff "for values of `1/8 ≤ θ_min/δt < 1` the scaling appears to roughly follow between `O(N_p^{n_q})` and `O(N_p^{n_q+1})`" (`g = 0.1`, `n_q = 3`, plot for `N_p ≤ 6`). Line 591 has `N_p^{n_q-1}` to `N_p^{n_q}` for the transformed operators.

**Exact coefficients.** The qubits of one plaquette have `B = -b/2^n - Σ_m θ_m Z_m`, `θ_m = b / 2^m`, `m = 1, …, n`. The exponential of the sum is a product, so with `φ = N b / 2^n`

`|a_S| = ∏_{S} sin θ · ∏_{not S} cos θ · c_S`, where `c_S = |cos φ|` for `|S|` even and `|sin φ|` for `|S|` odd.

Three consequences:

- **Claim 1 holds, with the exact rate.** Let `G = ∏_m (cos θ_m + sin θ_m) = ∏_m √(1 + sin 2θ_m)` and `D = ∏_m (cos θ_m - sin θ_m)`. Then `(G^N - |D|^N)/2 ≤ ||a||_1 ≤ G^N`. So the growth per plaquette is `G`, and `G > 1` for `0 < b ≤ π`
  except for `n = 1`, `b = π`, where the norm does not grow.
- **The reference line is not in general the asymptotic rate.** The source states it only for the range studied, so this is no contradiction. `G` stays bounded in `n`, while `2^{n/4}` is unbounded. For `b = 0.5 π`, the value in the caption, `G = 1.848, 2.173, 2.375, 2.489, 2.549` for `n = 2, …, 6`, against
  `1.414, 1.682, 2, 2.378, 2.828`: the line stays below the norm for large `N` if `2 ≤ n ≤ 5`, and not for `n = 6`. For `b = 0.3 π`, the value that reproduces the plot, this happens already at `n = 4` (`G = 1.904`), from `N = 11` on. In the text of line 728 the exponent of the first line,
  `N_p (n_q-5)/(4 n_q)`, is negative for `n_q = 3` and looks like a misprint of `(N_p n_q - 5)/(4 n_q)`, which is in the caption. (These comparisons are numerical.)
- **The polynomial scaling of claim 2 does not persist for large `N`.** By Parseval `Σ a_S² ≤ 1`, so at most `(2 δt / (g² θ_min))²` rotations are kept, **for every `N` and `n`**: no positive power of `N`. Moreover `|a_S| ≤ ρ^N` with `ρ = ∏_m max(cos θ_m, sin θ_m) < 1`, so from some `N` on **none** is kept: the cutoff removes the whole term.

**Numerics**, `scripts/numerics/walsh_cutoff_count.py`. The formula agrees with the fast Walsh transform to `6·10^{-16}`. It gives the points of the source's plot of the norm (`1.79`, `89`, `43`, `2.04`, `15.6`) for `b = 0.3 π`, as in the name of the figure file; the caption says `0.5 π`.
For `g = 0.1`, `n = 3`, with `β_R/β_B = √2` (our reading of the prescription for `b`, which the source does not evaluate), `b = 0.50`. The number of rotations kept:

| `θ_min/δt` | `N = 6` | largest value found | none kept for |
|---|---|---|---|
| 1 | 157 | 3361 at `N = 28` | `N ≥ 128` |
| 1/4 | 417 | 36594 at `N = 37` | `N ≥ 161` |
| 1/8 | 942 | 171376 at `N = 45` | `N ≥ 178` |

The last column is the bound `ρ^N`. For `N ≤ 6` and the ratio `1/8` the local exponent is between 3 and 4, as the source says. The source has in mind `N ≳ 1000` (line 466).

**Limits.** The source reads a scaling from small lattices and says "appears to roughly follow"; it does not state an asymptotic theorem. We count rotations, the source counts CNOT gates; a kept rotation needs at most `2 (N n - 1)` of them, so the CNOT count is at most linear in `N`. The fixed quantities are `g`, `n`, `b` and `θ_min/δt`.
For the transformed operators Parseval gives only `≤ (2 (N+1) δt/(g² θ_min))²` rotations; this does not contradict line 591 at `n_q = 3`. The conclusion of the source, that the change of operators is needed, is not affected; it is supported.

**Earlier work.** Coefficients of a cosine of a sum and Parseval are standard. No paper with these statements for this term was found: three web searches, and the sources of arXiv:2208.03333v2, 2212.04619 and 2609.11350 by keyword.

### Reserve: the Trotter error of a `ℤ₂` theory does depend on the size (arXiv:2604.07435v1)

`main.tex` line 311: "both operator 2 error and infidelity doesn't show strong sensitivity against system size". The lower plots of the source show growth by a factor of about `2.5` from `L_x = 1` to `3`, as the number of links `4, 7, 10`.
To leading order in the step the infidelity `1 - |tr U†V|/d` of one step is `(δt⁴/8) tr |[A, B]|²/d`, and the commutator is a sum of orthogonal Pauli strings, so it is proportional to the number of plaquettes and stars. Own check for the splitting of the source's formula: `0.0029, 0.0057, 0.0085` at `δt = 0.1`, `t = 0.4`.
These values are about six times smaller than in the plot; the circuit of the plot was not reproduced. The claim is vague and the mechanism known, so this is weaker than the first.

**Looked at and not pursued**: 2405.10416, 2206.00685, 2608.02756, 2612.25302, 2312.11637, 2310.13757, 2608.00165, 2212.14030, 2603.03799, 2010.07338, 2405.09462, 2402.16780, 2206.07444, 2112.05186, 2105.11548, 2110.08041, 2210.06489 (by keyword; no exponent, constant or count from numerics alone within reach).
