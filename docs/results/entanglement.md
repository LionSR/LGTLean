# Area laws, clustering and approximation by tensor networks

This page covers bounds on the entanglement of ground states and thermal states of lattice gauge
theories, the decay of their correlations, and their approximation by tensor networks. The standing
notation is as follows.

- **Hamiltonian.** The gauge group is a compact group with a unitary representation by `N × N`
  matrices ("a compact matrix group"); `U_e` is the matrix of the link `e`, `U_p` the product around
  the plaquette `p`, and `E_e²` the electric energy of a link. The Kogut–Susskind Hamiltonian is

  `H = Σ_e a_e E_e² + Σ_p (b_p tr U_p + h.c.) + Σ_v M_v + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`,

  with masses `M_v` and hopping amplitudes `t_e`; the pure theory has the first two sums only. For
  `SU(N)` with the coupling `g`, `a_e = g²/2` and `b_p = -1/(2g²)`, and `C_F = (N² - 1)/(2N)` is
  the least nonzero value of `E_e²`. For a general group `c` is a lower bound of `E_e²` on
  the functions orthogonal to the constants; `c > 0` is a hypothesis wherever `c` occurs.
- **Bounded couplings** means `0 < a₀ ≤ a_e ≤ a₁`, `|b_p| ≤ B`, `|t_e| ≤ B` and `|M_v| ≤ M₁`.
- **Matter.** The matter space of a vertex is finite dimensional, the gauge group acts on it by
  unitary operators, and `M_v` is a gauge-invariant function of its basis states; for fermions these
  basis states have a definite parity. *Commuting matter* has operators that commute at different
  vertices, such as hard-core bosons and spins, with `‖ψ_a‖ ≤ 1`. *Fermions* are canonical, with the
  Jordan–Wigner strings of an arbitrary order of the vertices. A *parity element* is a central
  element of the group with square one that is `-1` in the representation of `U_e` and acts on the
  matter of a vertex as `±1` times the fermion parity, such as `-1` in `U(N)` or in `SU(N)` with `N`
  even; `SU(3)` has none.
- **Untruncated** (without a cutoff) means that a link has the full space `L²(G)`, infinite
  dimensional if `G` is infinite. All statements are untruncated unless the entry says otherwise.
- **Gap.** A gap `Δ` *on the gauge-invariant states* concerns only the states that satisfy the Gauss
  law, and includes that the ground state is unique among them. A gap *on all states* includes the
  states with static charges. "`E_e² ≤ ε` with probability `3/4`" is a property of the ground state,
  required for every link `e`; a mean electric energy of at most `ε/4` is sufficient.
- **Entropy.** `S(A)` is the entropy of the ground state on the matter at the vertices of a set `A`
  and the links that begin there, and `|∂A|` is the number of edges between `A` and its complement,
  unless another boundary is named. The strict area law is `S(A) ≤ C |∂A|`.
- **Uniform in the volume** means that the constants do not depend on the size of the lattice. All
  constants `C`, `κ₀`, `A`, `w` below are uniform in the volume and, for bounded couplings, depend
  on the couplings only through their bounds. They are computed only where a formula is given.
- **Tensor networks.** PEPS stands for projected entangled pair state. A network is called
  gauge invariant if its vector is; the single tensors need not be symmetric.

All theorems are at a fixed lattice spacing; nothing is said about a continuum limit. An overview of
what is claimed for the area laws is in
[area_law_overview.md](../conjectures/area_law_overview.md).

## Area laws from a gap: the general theorem and the pure gauge theory

### Planar Hamiltonians whose sites have infinitely many states

Let finitely many links have positions in a finite connected region of `ℤ²`, at most `b` at a
position, and let a link have any set of states `l`, each with a height `f(l) ∈ ℕ`. A *planar
Hamiltonian* is `H = Σ_e u_e + Σ_p T_p`, where

- `u_e(l)` is an energy of the link `e` with `u_e ≥ 0`, `u_e(o) = 0` for one state `o`,
  `γ(f(l)) ≤ u_e(l) ≤ c (1 + f(l))^a` for a function `γ → ∞`, and `Σ_l e^{-β u_e(l)} ≤ Z`;
- `T_p` is self-adjoint with `‖T_p‖ ≤ τ`, acts on links within distance `R`, and raises the height
  of a link by at most one; at most `n` of the `T_p` act on a link.

Let moreover every `T_p` be a sum of at most `N` products of contractions of its links, with
coefficients of at most `J`. If a ground state has a gap `Δ` on all states, then `S(A) ≤ C |∂A|` for
every set `A` of sites, with `C` a function of `Δ` and of the bounds
`b, γ, c, a, β, Z, τ, R, n, N, J` only. The gap is a hypothesis.

Lean: `LGT.LocalCutoff.exists_configEntropy_le` (`States/PlanarAreaLaw.lean`); with Mathlib as the
only import: [`comparator/PlanarAreaLaw/Challenge.lean`](../../comparator/PlanarAreaLaw/Challenge.lean).
Source: the proof for spins is that formalized in TNLean. Notes:
[area_law_general.md](../conjectures/area_law_general.md).

### The same from a gap on the functions invariant under a local symmetry

Let `Ω` be an eigenvector of a planar Hamiltonian that satisfies all conditions of the last entry,
and let it be invariant under a local symmetry, with a gap `Δ` on the invariant functions only. A
local symmetry is a finite family of sets of products of unitaries on links within distance `R`, at
most `n` of them at a link, that preserve heights and energies and commute with the `T_p` and, for
different members of the family, with each other; gauge transformations at the vertices are an
example. If in addition the height of every link is at most a constant `m₀` with probability at
least `3/4`, then `S(A) ≤ C |∂A|`. Exponential decay of the probabilities of large heights follows
from these two hypotheses; in a second form of the theorem such tails are assumed directly. Nothing
is assumed about the energy of functions that are not invariant.

Lean: `LGT.LocalCutoff.exists_configEntropy_le_of_height_le`,
`LGT.LocalCutoff.exists_configEntropy_le_of_groundState` (`States/PlanarAreaLaw.lean`). Notes:
[physical_gap.md](../conjectures/physical_gap.md).

### Pure gauge theory of a compact matrix group on the square lattice

For the pure theory on the open `L × L` square lattice with bounded couplings, a gap `Δ` on the
gauge-invariant states implies `S(A) ≤ C |∂A|` for every set `A` of vertices, at every coupling. The
gap is a hypothesis.

For `SU(N)`, `N ≥ 2`, with `20 N ≤ g⁴ C_F` the gap is proved: the ground state is unique and gauge
invariant, the gap on all states is at least `(8/25) g² C_F`, and the area law holds.

Lean: `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_physical_gap`,
`LGT.YangMills.exists_configEntropy_le_specialUnitary` (`Examples/CompactGroupAreaLaw.lean`).

### Compact QED on the square lattice

For compact QED on the `L × L` square lattice, at every coupling `g ≠ 0`, a gap `Δ` among the states
without static charges implies `S(A) ≤ C |∂A|`, with `C` a function of `g` and `Δ`. For `g⁴ ≥ 19`
the gap is proved, with the value `(3/2) g²`, and the area law holds without a hypothesis.

Lean: `LGT.CompactQED.exists_fluxEntropy_le` (`Examples/CompactQEDAreaLaw.lean`),
`LGT.CompactQED.exists_fluxEntropy_le_of_le` (`Examples/CompactQEDClosedFluxAreaLaw.lean`),
`LGT.CompactQED.exists_isGappedGroundStateOn_square_of_nineteen`
(`Examples/CompactQEDPlaquetteGap.lean`). Source: the proof for spins is that formalized in TNLean.
Notes: [area_law_result.md](../conjectures/area_law_result.md).

### The entropy of the gauge-invariant operators of a region

Let `𝒜_B` be the algebra of the bounded operators on a set `B` of links that commute with all gauge
transformations, and `S(𝒜_B, Ω)` the infimum of the entropies of complete measurements by minimal
projections of `𝒜_B`. For the gauge field of a compact matrix group,

`S(𝒜_B, Ω) = H(p) + Σ_k p_k S(ρ_k)`,

the sum over the sectors `k` of the electric centre, that is, the irreducible representations of the
gauge transformations on `B`, with probabilities `p_k`. For gauge-invariant `Ω` the entropy of the
links exceeds it by `Σ_k p_k log d_k`, `d_k` the dimension of `k`. For `U(1)` the two entropies are
equal.

Hence the area laws hold for `S(𝒜_B, Ω)` too, `B` the links that begin in `A`: for the pure theory
from a gap on the gauge-invariant states, for `SU(N)` with `20 N ≤ g⁴ C_F`, for compact QED, and for
commuting matter at strong coupling (with the gauge-invariant operators of the matter in `𝒜`), under
the hypotheses of the corresponding entries.

Lean: `LGT.YangMills.IsLinkBasis.algebraEntropy_gaugeAlgebra_eq_sectors`,
`LGT.YangMills.IsLinkBasis.configEntropy_eq_algebraEntropy_gaugeAlgebra_add`
(`Models/YangMills/GaugeAlgebraSectors.lean`); `LGT.CompactQED.algebraEntropy_gaugeAlgebra_eq`,
`LGT.YangMills.IsLinkBasis.exists_algebraEntropy_le_of_physical_gap`,
`LGT.YangMills.exists_algebraEntropy_le_specialUnitary`,
`LGT.YangMills.IsLinkBasis.exists_algebraEntropy_le_matter`,
`LGT.CompactQED.exists_algebraEntropy_le`, `LGT.CompactQED.exists_algebraEntropy_le_of_le`
(`Examples/GaugeAlgebraAreaLaw.lean`). Source: the electric centre: arXiv:1312.1183. Notes:
[area_law_gauge_algebra.md](../conjectures/area_law_gauge_algebra.md).

## Area laws from a gap with commuting matter

### Commuting matter on the open square

On the square lattice of any size, with commuting matter and bounded couplings of any sign, let the
ground state have a gap `Δ` on the gauge-invariant states, and let `E_e² ≤ ε` with probability `3/4`
for every link. Then `S(A) ≤ C |∂A|` for every set `A` of vertices. Both properties of the ground
state are hypotheses; nothing is assumed about states with static charges.

Lean: `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_matter_of_physical_gap`
(`Examples/CompactGroupMatterPhysicalGap.lean`). Notes:
[physical_gap.md](../conjectures/physical_gap.md).

### Commuting matter on the torus, from the gap alone

On the `L × L` torus, `L ≥ 2`, let bounded couplings and the commuting matter have a period `ℓ` that
divides `L` (translation invariance is `ℓ = 1`), and let the matter space of every vertex contain a
nonzero gauge-invariant vector, for example the empty vertex. If the ground state has a gap `Δ` on
the gauge-invariant states, then `S ≤ C (a + b)` for every `a × b` rectangle, `1 ≤ a, b ≤ L`; `C`
depends also on `ℓ`. The gap is the only hypothesis on the ground state. The pure theory is the case
of one matter state.

Two ingredients replace the bound on the electric energy and the plane:

- for translation-invariant couplings on `(ℤ_L)^d`, in any dimension, the mean of `E_e²` is at most
  `2 (M₁ + 2 N B d²)/a₀`, whatever the value of the gap `Δ > 0`;
- every rectangle of the torus is a rectangle at the corner of the torus folded in both directions.

Not proved: tensor networks on the torus.

Lean: `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus`,
`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus_pure`,
`LGT.YangMills.IsLinkBasis.mean_electric_energy_hypercubicTorus_le`
(`Examples/TorusMatterAreaLaw.lean`),
`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus_of_isPeriodic`
(`Examples/TorusUnitCell.lean`), `LGT.TorusFolding.exists_foldPos_mem_corner_iff`
(`Gauge/Lattices/TorusFoldingPlane.lean`). Notes: [physical_gap.md](../conjectures/physical_gap.md).

### Heavy commuting matter at strong coupling: the gap is proved

On the square lattice with bounded couplings, let a gauge-invariant idle state of the matter of a
vertex have the energy zero and all other states an energy of at least `Δ₀`, with `Δ₀ ≤ a₀ c` and
`320 e N B < Δ₀`. Then there is a gauge-invariant ground state with a gap of at least `(4/5) Δ₀` on
all states, and `S(A) ≤ C |∂A|` for every set `A` of vertices.

Lean: `LGT.YangMills.IsLinkBasis.exists_groundState_matter` (`Examples/CompactGroupMatter.lean`).

## Area laws from a gap with dynamical fermions

In this section the masses are arbitrary within their bound, zero included, and there is no
condition on the size of the couplings. The gap is a hypothesis, and it is unproved for light
fermions at general coupling.

### Groups with a parity element, on the open square

Let the group have a parity element. If the ground state on the square lattice has a gap `Δ` on the
gauge-invariant states and `E_e² ≤ ε` with probability `3/4` for every link, then `S(A) ≤ C |∂A|`
for every set `A` of vertices. The instance for `SU(N)`, `N` even, holds for every `g ≠ 0` and also
gives a fermionic PEPS (see the section on tensor networks). The lattice of these theorems has a
corner without links; its mass `m` must satisfy `Δ ≤ N |m|`, so not all masses can be zero there.

Lean: `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_physical_gap`
(`Examples/CompactGroupFermionPhysicalGap.lean`),
`LGT.YangMills.exists_lightFermions_specialUnitary` (`Examples/SpecialUnitaryLightFermions.lean`).
Notes: [physical_gap.md](../conjectures/physical_gap.md).

### Every compact matrix group, on lattices placed in the plane

Let a finite lattice be *placed in the plane*: its links and vertices have positions in a finite
connected region of `ℤ²` without holes, at most `b₀` at a position, such that

- a link has the position of the vertex where it begins, and its other end, a different vertex, is
  at a distance of at most one;
- a plaquette has four different links, all within distance one of a common position;
- at most `d` plaquettes contain a link, and at most `d` links meet at a vertex.

Let the couplings be bounded, and let the fermions be coupled to any compact matrix group, `SU(3)`
included. If `E_e² ≤ ε` with probability `3/4` for every link, and the ground state has a gap `Δ` on
the gauge-invariant states, or only on those with its parity of the number of the fermions, then the
entropy is at most `C |∂A|` for every set `A` of positions; `C` depends also on `b₀` and `d`. For
`SU(N)`, every `N ≥ 2` and `g ≠ 0`, this is written out on the open `L × L` square with all links
between neighbours, `L ≥ 2`; all masses may be zero. For even `N` every gauge-invariant state has an
even number of fermions, and the two hypotheses on the gap agree.

In the proof an auxiliary `ℤ₂` field on the edges of the plane absorbs the strings of the fermions;
this keeps the gap and does not decrease the entropy.

Lean: `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph`,
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph_of_parity`
(`Examples/PlacedFermionAreaLaw.lean`), `LGT.YangMills.exists_lightFermions_areaLaw_openSquare`,
`LGT.YangMills.exists_lightFermions_areaLaw_openSquare_of_parity`
(`Examples/OpenSquareLightFermions.lean`), `LGT.PositionParity.configEntropy_le_lift`
(`Reduction/PositionParityEntropy.lean`). Source: the auxiliary field: arXiv:1805.05347. Notes:
[physical_gap.md](../conjectures/physical_gap.md).

### Fermions on the torus, from the gap alone

On the `L × L` torus, `L ≥ 2`, let bounded couplings, masses and fermions have a period `ℓ` that
divides `L`, and let every vertex have a nonzero gauge-invariant vector, such as the empty state. If
a gauge-invariant ground state has a gap `Δ` on the gauge-invariant states, for all numbers of
fermions at once, then the entropy of every `a × b` rectangle is at most `C (a + b)`. The gap is the
only hypothesis on the ground state. The theorem is proved

- for every compact matrix group, and separately for groups with a parity element;
- for `SU(N)`, every `N ≥ 2` and `g ≠ 0`, with `|m_v| ≤ m₁` and `|t_e| ≤ t₀`;
- for `SU(N)` with several flavours, staggered masses `(-1)^v M_f` and chemical potentials `μ_f`,
  `L` even and `ℓ = 2`.

The mean of `E_e²` in such a ground state is at most `2 ℓ² (M₁ + 6 N B)/a₀`. Not proved: tensor
networks on the torus.

Lean: `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_isFermionMatter`,
`LGT.YangMills.exists_fermionEntropy_le_torus_specialUnitary` (`Examples/TorusEveryGroup.lean`),
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus` (`Examples/TorusFermionAreaLaw.lean`),
`LGT.YangMills.exists_fermionEntropy_le_torus_staggered` (`Examples/StaggeredFlavours.lean`),
`LGT.YangMills.IsLinkBasis.mean_electric_energy_fermions_torus_le`
(`Examples/TorusFermionEnergy.lean`); the translations commute with the Hamiltonian with its
strings: `LGT.YangMills.MatterLattice.IsLatticeSymmetry.fermionSymmetry_sum`
(`Models/YangMills/FermionTranslation.lean`). Notes:
[physical_gap.md](../conjectures/physical_gap.md).

### Additional local terms in the Hamiltonian

On a lattice placed in the plane, or on the `L × L` torus, one may add to the Hamiltonian with
fermions self-adjoint gauge-invariant operators of norm at most `J` that are even in the fermions,
act on regions of bounded size, boundedly many at a site, and, up to a constant, connect only
configurations with bounded electric energies in their region. If the ground state has a gap on the
gauge-invariant states, or on those with its parity of the fermion number, and `E_e² ≤ ε` with
probability `3/4` for every link, then the entropy is at most `C |∂A|` in the plane and `C (a + b)`
for the rectangles of the torus. Both properties are hypotheses, on the torus too; no periodicity is
needed.

Lean: `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph`,
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph_of_parity`
(`Examples/AddedFermionAreaLaw.lean`),
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_torus`,
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_torus_of_parity`
(`Examples/TorusAddedInteraction.lean`), `LGT.YangMills.MatterLattice.IsAddedInteraction`
(`Examples/AddedInteraction.lean`).

## Several nearly degenerate ground states

### Spin systems with a local order parameter

Let a Hamiltonian of finite range on a finite region of the plane, with finitely many states at a
site, have `k` orthonormal low states with energies within `δ ≤ δ₀` of each other and a gap `Δ`
above them, and let a local observable be diagonal on them with entries at least `ε` apart. Then
every unit vector in the span of the low states satisfies `S(A) ≤ C (|∂A| + 1)`, with `C` and `δ₀`
independent of the region. The gap and the observable are hypotheses. Not covered: low states that
no local observable distinguishes.

Lean: `LGT.exists_regionEntropy_le_of_orderParameter` (`States/OrderParameterAreaLaw.lean`). Notes:
[degenerate_vacua.md](../conjectures/degenerate_vacua.md).

### Low states of different fermion parity

For fermions coupled to a compact matrix group on a lattice placed in the plane, let `q` low states
`Ψ_j` (so `q ≤ 2`) have different parities of the number of the fermions and energies in
`[E₀, E₀ + δ]`, let all other gauge-invariant states have energies of at least `E₀ + Δ`, `δ < Δ`,
and let `E_e² ≤ ε` with probability `3/4` for every link in every `Ψ_j`. Then every normalized state
in the span of the `Ψ_j` has an entropy of at most `q C |∂A| + q log q`. The gap above the low
states and the bound of the electric energy are hypotheses. The instance for `SU(N)` is on the open
`L × L` square.

Lean: `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_parities`,
`LGT.YangMills.exists_fermionEntropy_le_openSquare_of_parities` (`Examples/ParitySectorVacua.lean`).
Notes: [degenerate_vacua.md](../conjectures/degenerate_vacua.md).

### All states of several nearly degenerate vacua on the torus

On the `L × L` torus, with fermions coupled to any compact matrix group, let there be at most `q`
low gauge-invariant states within `δ ≤ δ₀` of each other and a gap `Δ` above them; let the mean of
`E_e²` be bounded for every link in the span of the low states; and let a local, even,
gauge-invariant observable be diagonal in an orthonormal basis of the span with values at least `ε`
apart. Then every normalized state of the span has an entropy of at most `C (a + b)` on every
`a × b` rectangle. For two vacua it is enough that the observable has expectation values at least
`ε` apart in two states of the span. The gap, the bound of the electric energy and the observable
are hypotheses.

Lean: `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_vacua_torus`,
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_vacua_torus_pair`
(`Examples/VacuumAreaLawTorus.lean`). Notes:
[degenerate_vacua.md](../conjectures/degenerate_vacua.md).

### Selecting one vacuum by a local penalty

With fermions coupled to a compact matrix group, let there be at most `q` low gauge-invariant states
within `δ ≤ δ₀` of each other and a gap `Δ` above them; let `E_e² ≤ ε` with probability `3/4` for
every link in every normalized state of their span; and let a local, even, gauge-invariant
observable be diagonal in an orthonormal basis `v_j` of the span with values at least `ε'` apart.
These are hypotheses. Then for each `v_j` and each `θ > 0` there is a local, even, gauge-invariant
operator `h` of bounded norm such that `H + h` has a ground state `χ` on the gauge-invariant states
with the gap `Δ/2` and `1 - |⟨v_j, χ⟩|² ≤ θ`. The lattice is any finite one with a bounded number of
sites of a term and of terms at a site, and no link twice in a plaquette. On a lattice placed in the
plane, and on the torus if the mean of `E_e²` is bounded in the span, `χ` satisfies the area law.
Not proved by this argument: the area law for `v_j` itself, which does not follow from the closeness
to `χ`; on the torus it is the preceding entry.

Lean: `LGT.YangMills.IsLinkBasis.exists_selected_vacuum` (`Examples/SelectedVacuum.lean`),
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected`
(`Examples/SelectedVacuumAreaLaw.lean`),
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected_torus`
(`Examples/SelectedVacuumTorus.lean`).

## Gap and area law at strong coupling, without a hypothesis on the state

### Pure gauge theory in every dimension

Let every plaquette of a finite lattice have four different links, let every link belong to at most
`d` plaquettes, and let `Δ ≤ a_e c` and `640 e d² N² B ≤ Δ`. Then the ground state of the pure
theory of a compact matrix group is gauge invariant and unique, the gap on all states is at least
`(4/5) Δ`, and `S(A) ≤ |∂A|/(8d)` for every set `A` of links, also for the algebra of the
gauge-invariant operators of `A`. Here `∂A` is the set of the links of `A` in a common plaquette
with a link outside `A`.

For `SU(N)`, `N ≥ 2`, on the open and the periodic hypercubic lattice of dimension `D ≥ 2`, the
condition is `2560 e (D-1)² N² ≤ g⁴ C_F`, the gap is at least `(2/5) g² C_F`, and
`S(A) ≤ |∂A|/(16(D-1))`. The proof is a cluster expansion.

Lean: `LGT.YangMills.IsLinkBasis.exists_groundVector_expansion`,
`LGT.YangMills.exists_groundVector_expansion_specialUnitary`,
`LGT.YangMills.exists_groundVector_hypercubic_specialUnitary`
(`Examples/CompactGroupExpansionAreaLaw.lean`). Notes:
[area_law_expansion_nonabelian.md](../conjectures/area_law_expansion_nonabelian.md).

### Heavy fermions in every dimension, for every compact matrix group

Let every plaquette of a finite lattice have four different links, let at most `d` plaquettes and
hopping terms involve a given link or vertex, let a gauge-invariant matter state have the energy
zero and every other one at least `Δ ≤ a_e c`, let the operators `ψ_v`, `ψ†_v` generate all
operators of the matter at `v`, and let `|b_p|, |t_e| ≤ B` with `640 e d² N² B ≤ Δ`. Then there is a
gauge-invariant ground state, unique up to a factor, with a gap of `(4/5) Δ` on all states, and
`S(A) ≤ |∂A|/(8d)`.

For `SU(N)`, every `N ≥ 2`, on the open and the periodic hypercubic lattice of dimension `D ≥ 2`,
with `|m_v| ≥ M₀` of either sign and `|t_e| ≤ t₀`, the condition is

`2560 e D² N² max(1/(2g²), t₀) ≤ min(M₀, (g²/2) C_F)`,

the gap is at least `(4/5) min(M₀, (g²/2) C_F)`, and `S(A) ≤ |∂A|/(16D)`. Here `∂A` consists of the
links and vertices of the region in a common plaquette or hopping term with one outside. No parity
element is needed: for even configurations the exchange factor of the fermions is a product of
factors of the two sides of a cut.

Lean: `LGT.YangMills.IsLinkBasis.exists_groundVector_fermions`,
`LGT.YangMills.exists_groundVector_fermions_hypercubic_specialUnitary`
(`Examples/CompactGroupFermionExpansion.lean`), `LGT.ProductVacuum.factorsAlong_fermionic`
(`Reduction/ProductVacuum/FermionicCut.lean`). Notes:
[area_law_matter.md](../conjectures/area_law_matter.md).

### Heavy fermions on the square lattice, for groups with a parity element

On the square lattice let the group have a parity element, let `Δ₀` be a lower bound of `a_e c` and
of the energy of the matter states other than the idle one, and let `43264 e N B < Δ₀`. Then there
is a gauge-invariant ground state, unique up to a factor, with a gap of at least `(12/13) Δ₀` on the
gauge-invariant states, and `S(A) ≤ C |∂A|`. The instances, with one flavour in the defining
representation, are `SU(N)` with `N` even (`c = C_F`) and `U(N)` (`c = N/2`), under

`43264 e N max(1/(2g²), t₀) < min(M₀, (g²/2) c)`,

`M₀` the least `|m_v|`, with masses of either sign. The entropy is that of the von Neumann algebra
of the fermions at the vertices of `A` and the links that begin there. On gauge-invariant states the
Jordan–Wigner strings are absorbed by one sign that is a function of the gauge field, without
auxiliary modes.

Lean: `LGT.YangMills.IsLinkBasis.exists_groundState_fermions`
(`Examples/CompactGroupFermionAreaLaw.lean`),
`LGT.YangMills.exists_fermionEntropy_le_specialUnitary` (`Examples/SpecialUnitaryFermions.lean`),
`LGT.YangMills.exists_hasFermionAreaLaw_specialUnitary`,
`LGT.YangMills.exists_hasFermionAreaLaw_unitary` (`Examples/StaggeredFermionAreaLaw.lean`),
`LGT.YangMills.MatterSites.algebraEntropy_fermionAlgebra` (`Models/YangMills/FermionAlgebra.lean`),
`LGT.GaugeSystem.IsParityElement.exists_interlacingSign_mul_fermionHopping`
(`Gauge/SignDressing.lean`). Source: for the strings compare arXiv:1805.05347. Notes:
[area_law_matter.md](../conjectures/area_law_matter.md).

### Quarks much lighter than the hopping amplitude

For `SU(N)`, every `N ≥ 2`, on the `L × L` torus, let the masses, of either sign, satisfy
`M₀ ≤ |m_v| ≤ m₁`, let `|t_e| ≤ t₀`, and let masses and amplitudes have a period `ℓ` that divides
`L`. With `F = (g²/2) C_F` and `K = 1024 e N max(1/(2g²), t₀)`, the conditions are

`0 < M₀ ≤ F`, `K² ≤ M₀ F`, `(1024 e N/(2g²)) K⁴ ≤ M₀⁴ F`.

Then there is a gauge-invariant ground state with the gap `(3/4) M₀` on all states, and its entropy
on every `a × b` rectangle is at most `C (a + b)`; `C` depends on `g`, `t₀`, `M₀`, `m₁`, `ℓ`, `N`.
In particular, for all `t₀, δ > 0` there is `g₀` such that `M₀ = δ t₀` is allowed for all
`g ≥ g₀`; at fixed `t₀` and large `g` the smallest allowed mass is of the order
`max(t₀²/g², t₀/g)`. On finite lattices in any dimension whose plaquettes have four different links
there is such a gap for every compact matrix group with `c > 0` whose representation has no
invariant vectors, under conditions that contain the number of terms at a site. Not covered here:
smaller masses. The constants are not sharp.

Lean: `LGT.YangMills.exists_fermionEntropy_le_torus_lightQuarks`,
`LGT.YangMills.exists_forall_hasTorusAreaLaw`,
`LGT.YangMills.IsLinkBasis.exists_groundVector_lightFermions` (`Examples/LightQuarks.lean`),
`LGT.LocalCutoff.IsTwoScaleFor.exists_isGappedGroundState` (`Reduction/TwoScaleGroundState.lean`).
Notes: [massless_quarks_gap.md](../conjectures/massless_quarks_gap.md), section 4.7.

### Staggered quarks of every bounded mass, zero included

Let `N ≥ 3`, `a_e = a`, real hopping amplitudes with `|t_e| = θ`, real plaquette coefficients with
`|b_p| ≤ K θ`, and a staggered mass `m`. There is `x₀ > 0`, dependent on `N` and `K` only, such that
for `0 < θ ≤ x₀ a`, every bound `m₁` and every even `ℓ` there are `S₀`, `Δ > 0` and `L₀` with the
following property. On the `L × L` torus, for every multiple `L ≥ L₀` of `ℓ`, couplings of period
`ℓ` and every mass `0 ≤ m ≤ m₁`,

- the gauge-invariant states contain one or two low eigenvectors, and all other energies are at
  least `Δ` above theirs;
- every normalized state in the span of the low eigenvectors, and every ground state, has an entropy
  of at most `S₀ (a' + b')` on every `a' × b'` rectangle.

There is no hypothesis on the states. `S₀` and `Δ` depend on the couplings and on `m₁`, not on `L`
or `m`, and are not computed. The theorem is assembled from three ranges of the mass:

- `m = 0`, every even `L ≥ L₀`, no periodicity: two low states with a splitting that is
  exponentially small in `L²`;
- `0 < m ≤ x₀ θ`, every even `L ≥ L₀`, no periodicity;
- `δ θ ≤ m ≤ m₁`, for `N ≥ 2`, every `δ > 0` and `θ ≤ x₁ a`, `x₁` dependent on `δ`: one ground state
  with the gap `(3/4) δ θ`. The periodicity is used here only.

The generators of the group are taken Hermitian, which is a choice of basis.

Lean: `LGT.YangMills.exists_areaLaw_staggered_squareTorus` (`Examples/StaggeredAreaLaw.lean`),
`LGT.YangMills.IsQuarkLinkBasis.exists_areaLaw_massless_squareTorus`
(`Examples/MasslessVacuaSquare.lean`),
`LGT.YangMills.IsQuarkLinkBasis.exists_areaLaw_mass_squareTorus`
(`Examples/MassiveQuarkAreaLaw.lean`), `LGT.YangMills.IsLinkBasis.exists_areaLaw_large_mass`; the
passage between holes and occupied states at the vertices with a negative mass:
`LGT.YangMills.IsLinkBasis.exists_isGappedGroundStateOn_of_hole` (`Examples/StaggeredHoles.lean`).
Notes: [two_pattern_gap_with_mass.md](../conjectures/two_pattern_gap_with_mass.md).

## Exponential clustering from a gap

In this section the gap is a hypothesis. On a torus it excludes a deconfined phase, and it may fail
for light fermions. The argument is that of Hastings and Koma.

### General Hamiltonians with unbounded on-site terms

Let `H` be a sum of on-site terms of any size and bounded local terms such that the norms of the
terms that meet a given one add up to at most `v`, and let the normalized ground state have a gap
`Δ`. Then for bounded operators `O` and `X` on regions at distance `r ≥ 1`,

`|⟨O X⟩ − ⟨O⟩⟨X⟩| ≤ C (|Z| + 1) ‖O‖ ‖X‖ e^{−κ₀ r}`, `Z` the sites of `X`,

with `C` and `κ₀ > 0` functions of `Δ` and `v` only. This is proved for finite systems, for sites
with infinitely many states, and for a gap on a subspace that the terms, and one of the two
operators, preserve.

Lean: `ManyBody.exists_clustering_onsite` (`Net/GroundStateClustering.lean`),
`LGT.FluxTail.exists_clustering` (`Reduction/ConfigClustering.lean`),
`LGT.FluxTail.exists_clustering_on` (`Reduction/ConfigClusteringOn.lean`).

### Pure gauge theory on any finite lattice

Consider the pure theory of a compact matrix group on a finite lattice of any dimension, with a
bounded number of links at a vertex and of plaquettes at a link, plaquettes of bounded length,
`a_e ≥ a₀ > 0` and `|b_p| ≤ B`. A gap `Δ` on the gauge-invariant states implies the bound above for
bounded operators `O`, `X` on sets of links at distance `r`, gauge invariant or not. The constants
depend neither on the lattice nor on an upper bound of the `a_e`.

Lean: `LGT.YangMills.IsLinkBasis.exists_clustering` (`Examples/CompactGroupClustering.lean`). Notes:
[gap_and_confinement.md](../conjectures/gap_and_confinement.md).

### Winding Wilson loops on the torus

Let a central element of the group act by a number `≠ 1`. On the `M × M'` torus, under the
hypotheses of the preceding entry, the Wilson loops that wind around the torus along the rows, of
length `M`, have mean zero, and the correlation of two rows at distance `r` is at most
`C (M + 1) e^{−κ₀ r}`. This is not an area law for Wilson loops.

Lean: `LGT.YangMills.IsLinkBasis.exists_windingLoop_correlation_le`
(`Examples/TorusWindingLoops.lean`). Notes:
[gap_and_confinement.md](../conjectures/gap_and_confinement.md).

### Static charges and open 't Hooft lines

Let `Ω` be gauge invariant and let `ψ` have a static charge, on which a central element acts by `ω`,
inside an annulus and no other charge there. The annulus is made of the sets `A`, `B`, `C` of links,
which contain all links that leave the inside. If `Ω` and `ψ` differ by at most `δ₁` on the
operators of norm one on `A ∪ B` and by at most `δ₂` on those on `B ∪ C`, then the open 't Hooft
line `T_A` through `A` satisfies `|1 − ω| |⟨Ω, O T_A Ω⟩| ≤ δ₁ + δ₂` for every operator `O` on `B`
with `‖O‖ ≤ 1`. So if the charge is invisible on both halves of the annulus, every open 't Hooft
line through one side, with any such dressing, has expectation value zero. This needs no gap.

Lean: `LGT.YangMills.IsLinkBasis.norm_inner_centerLine_le` (`Models/YangMills/CenterLines.lean`).
Notes: [gap_and_confinement.md](../conjectures/gap_and_confinement.md).

### Commuting matter and meson correlations

With commuting matter and `|b_p|, |t_e| ≤ B`, on finite lattices whose plaquettes have four
different links and with a bounded number of plaquettes and hopping terms at a link or vertex, a gap
on the gauge-invariant states implies the clustering bound for two bounded local operators of which
one is gauge invariant. In particular the connected correlations of the mesons `ψ†_x U(p) ψ_y` decay
exponentially. The constants do not depend on the masses or the electric couplings.

Lean: `LGT.YangMills.IsLinkBasis.exists_clustering_matter`,
`LGT.YangMills.IsLinkBasis.exists_meson_correlation_le` (`Examples/MatterClustering.lean`). Notes:
[gap_and_confinement.md](../conjectures/gap_and_confinement.md).

### Fermions: even operators and mesons, for every compact matrix group

With fermions and `|b_p|, |t_e| ≤ B`, on any finite lattice with a bounded number of links and
vertices in a term and of terms at a link or vertex, in any dimension, a gap on the gauge-invariant
states implies

`|⟨O X⟩ − ⟨O⟩⟨X⟩| ≤ C (|Z| + 1) ‖O‖ ‖X‖ e^{−κ₀ r}`

for bounded even operators of two regions at distance `r`, `O` gauge invariant, strings included. In
particular, for the mesons `M(p) = ψ†_x U(p) ψ_y`,

`|⟨M(p)† M(p')⟩ − ⟨M(p)†⟩⟨M(p')⟩| ≤ C (|S(p')| + 1) e^{−κ₀ r}`,

`S(p')` the ends and the links of `p'`. The constants do not depend on the lattice, the masses, the
electric couplings or the order of the vertices. `SU(3)` is included.

Lean: `LGT.YangMills.IsLinkBasis.exists_clustering_evenFermions`,
`LGT.YangMills.IsLinkBasis.exists_evenFermionMeson_correlation_le`
(`Examples/EvenFermionClustering.lean`).

### Fermions for groups with a parity element

For a group with a parity element, and plaquettes of four different links, there is a second form of
the theorem, for two gauge-invariant operators that become local after conjugation by a sign that is
a function of the gauge field: sums and products of mesons, Wilson loops and local gauge-invariant
operators. In the meson bound `S(p')` then consists of the ends of `p'` and the links that touch it.

Lean: `LGT.YangMills.IsLinkBasis.exists_clustering_fermions`,
`LGT.YangMills.IsLinkBasis.exists_fermionMeson_correlation_le` (`Examples/FermionClustering.lean`).
Notes: [gap_and_confinement.md](../conjectures/gap_and_confinement.md).

### Fermions: odd operators and the baryon correlation

Under the hypotheses for even operators, `|⟨O X⟩| ≤ C (|Z| + 1) ‖O‖ ‖X‖ e^{−κ₀ r}` for bounded odd
operators of two regions at distance `r`, `O` gauge invariant. If the number of colours is odd and
all matrices have determinant one, as for `SU(3)`, then `|⟨B†_x B_y⟩| ≤ C e^{−κ₀ r}` for
`B†_x = ∏_a ψ†_{x,a}`, `r` the distance of `x` and `y`.

Lean: `LGT.YangMills.IsLinkBasis.exists_clustering_oddFermions`,
`LGT.YangMills.IsLinkBasis.exists_baryon_correlation_le` (`Examples/OddFermionClustering.lean`).

## Topological entropy and topological degeneracy

### Charges that a region does not see bound the conditional mutual information from below

Let `A`, `B`, `C` be disjoint regions of a finite system, and let a finite abelian group `Z` act on
the state by operators on `A ∪ B` and, with the same result, by operators `t_z` on `C`. If
`|⟨K t_z⟩| ≤ ε_z ‖K‖` for all `z ≠ 0` and all operators `K` on `B`, then

`I(A : C | B) ≥ log |Z| − 4 √δ log(e |Z|)`, `2δ = Σ_{z ≠ 0} ε_z`;

so `I(A : C | B) ≥ log |Z|` if the expectation values vanish. Conversely, if `I(A : C | B)` is at
most `log |Z| − η`, then there is `z ≠ 0` such that every state with a charge on which `z` acts by
`ω`, `|ω| ≤ 1`, differs from the given one on `A ∪ B` or on `B ∪ C`: the trace norms `δ₁`, `δ₂` of
the differences satisfy `η² |1 − ω| ≤ 8 (|Z| − 1) log(e|Z|)² (δ₁ + δ₂)`.

Lean: `ManyBody.log_card_sub_le_conditionalMutualInformation`, `ManyBody.exists_visible_charge`
(`Net/RegionRedundantInformation.lean`). Notes:
[gap_and_confinement.md](../conjectures/gap_and_confinement.md).

### The quantum double of a finite group and the electric vacuum

For the gauge-invariant states supported on flat configurations, the ground states of the quantum
double of a finite group `G`, on an annulus one link wide on the torus, `I(A : C | B) ≥ log |Z(G)|`,
with `Z(G)` the centre; for `ℤ_N` this is `log N`. For the electric vacuum `I(A : C | B) = 0`. The
lower bound need not be sharp.

Lean: `LGT.GroupElement.log_card_center_le_conditionalMutualInformation`,
`LGT.GroupElement.conditionalMutualInformation_electricVacuum`
(`Models/PureGauge/DeconfinedInformation.lean`),
`LGT.SquareTorus.log_card_center_le_conditionalMutualInformation`
(`Examples/TorusDeconfinedInformation.lean`). Notes:
[gap_and_confinement.md](../conjectures/gap_and_confinement.md).

### The topological term of `ℤ_N` gauge theory at weak coupling

Let `H = −Σ_p (W_p + W_p†) − λ Σ_e (X_e + X_e†)` on the open square lattice of any size, with
`N ≥ 2` and `96 e |λ| ≤ Δ_N = 2 − 2 cos(2π/N)`. The gauge-invariant ground state is unique, with the
gap `2Δ_N/3`. Take a box of `(l + 1) × (h + 1)` vertices, `h ≥ 2r`, `r ≥ 1`, at a distance of at
least `r + 1` from the left, right and upper boundary. Let `A` and `C` be the links that leave it on
the right and on the left, and `B` those that leave it at the bottom and at the top. Then

`I(A : C | B) ≥ log N − 4 ((N−1)ε/2)^{1/2} log(eN)`,
`ε = 16 (l + h + 2r + 3)(1 + 2(l + 2)r) e^{−r/2}`.

There is no hypothesis on the gap. The general theorem is for every finite abelian group on lattices
on which every configuration of fluxes occurs and flatness implies a pure gauge. Not proved: that
`I(A : C | B)` is small at strong coupling.

Lean: `LGT.AbelianDuality.exists_groundState_information_rectangle`
(`Examples/RectangleWeakCouplingInformation.lean`),
`LGT.AbelianDuality.exists_groundState_information`
(`Models/PureGauge/WeakCouplingInformation.lean`). Source: such a statement is expected from the
stability of topological order, arXiv:1001.0344. Notes:
[topological_term_phase.md](../conjectures/topological_term_phase.md).

### The topological degeneracy of `ℤ_N` gauge theory on the torus at weak coupling

For the same Hamiltonian on the periodic `M × M'` lattice, `N ≥ 2`, `96 e |λ| ≤ Δ_N`, there are `N²`
orthonormal gauge-invariant eigenvectors whose energies differ by at most

`M M' (4|λ| + 2) · 8 (M + M')(1 + 5r) e^{−r/2}`, `1 ≤ r ≤ min(⌊M/2⌋, ⌊M'/2⌋) − 2`.

Every gauge-invariant eigenvector outside their span lies at least `4Δ_N/3` above one of them; if
this bound is less than `4Δ_N/3`, as on large tori, the number of the low levels is exactly `N²`.
An operator on a region at a distance greater than `r` from one row and one column has zero matrix
elements between two of them, and its expectation values in them agree up to a term of order
`e^{−r/2}`. For every finite abelian group `G` there are `|G|²` states, one for each pair of values
of the two 't Hooft loops. There is no hypothesis on the gap. The constants are explicit, and need
tori much larger than the numerics suggest.

Lean: `LGT.AbelianDuality.exists_topological_degeneracy_torus`,
`LGT.AbelianDuality.exists_degenerate_groundStates_torus`
(`Examples/TorusTopologicalDegeneracy.lean`). Source: expected from the stability of topological
order, arXiv:1001.0344; the proof here is by duality. Notes:
[torus_degeneracy.md](../conjectures/torus_degeneracy.md).

## Tensor networks for ground states, from a gap

### Pure gauge theory on the square lattice

For the pure theory of a compact matrix group on the `L × L` square lattice, `L ≥ 2`, with bounded
couplings and a gap `Δ` on the gauge-invariant states, a gauge-invariant unit vector within `3/(2L)`
of the ground state is a multiple of a PEPS with bond dimensions at most `A L^w`, on the states of
the links with `E_e² ≤ C ⌈log(L + h₀)⌉²`. The gap is a hypothesis; for `SU(N)` with
`20 N ≤ g⁴ C_F` it is proved. The theorem states only that `A` and `w` exist. The exponent of
the proof is a very large number, `w ≥ 6.8 · 10¹⁷`, so that by an estimate that is not in Lean an
exact network is smaller until `L` is of the order `10⁸`: the statement is asymptotic.

Lean: `LGT.YangMills.IsLinkBasis.exists_hasInvariantPEPS_of_physical_gap`,
`LGT.YangMills.exists_hasInvariantPEPS_specialUnitary` (`Examples/CompactGroupPEPS.lean`). Source:
the approximation for spins with a fixed local dimension is that formalized in TNLean. Notes:
[peps_without_cutoff.md](../conjectures/peps_without_cutoff.md).

### Commuting matter on the square lattice

On the `(L + 1) × (L + 1)` square, `L ≥ 1`, with commuting matter and bounded couplings, let the
ground state have a gap `Δ` on the gauge-invariant states and `E_e² ≤ ε` with probability `3/4` for
every link. Then a gauge-invariant unit vector within `3/(2(L + 1))` of it is a multiple of a PEPS
with bond dimensions at most `A (L + 1)^w`. Both properties are hypotheses; they are not needed for
heavy matter at strong coupling, under the condition `320 e N B < Δ₀` of the area law above. The
general statement is for the planar Hamiltonians with a local symmetry of the first section, with
heights as bounded there and at most `C e^{aM}` states of a link with height at most `M`, on the
square. The exponent `w` is very large, and the single tensors are not shown to be symmetric.

Lean: `LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_physical_gap`
(`Examples/CompactGroupMatterPhysicalGapPEPS.lean`),
`LGT.YangMills.IsLinkBasis.exists_groundState_matter_hasGaussPEPS`
(`Examples/CompactGroupMatterPEPS.lean`), `LGT.LocalCutoff.exists_hasNearbySitePEPS_of_height_le`
(`States/PEPS/SiteApproximation.lean`). Notes: [physical_gap.md](../conjectures/physical_gap.md).

### Fermionic PEPS for groups with a parity element

On the square lattice, `L ≥ 1`, let the group have a parity element, and let the ground state have a
gap `Δ` on the gauge-invariant states and `E_e² ≤ ε` with probability `3/4` for every link. Then it
is within `3/(2(L + 1))` of a gauge-invariant fermionic PEPS with bond spaces of dimension at most
`A (L + 1)^w`, for any bounded masses and couplings. For `SU(N)`, `N` even, this is part of
`LGT.YangMills.exists_lightFermions_specialUnitary`. Both properties of the ground state are
hypotheses, unproved for light fermions.

With heavy fermions at strong coupling, under the condition
`43264 e N max(1/(2g²), t₀) < min(M₀, (g²/2) c)` of the area law above, there is no hypothesis on
the ground state; the instances are `SU(N)`, `N` even, and `U(N)`. For every configuration of the
gauge field the vector is then the state of a fermionic PEPS with virtual fermions on the edges and
even tensors that depend on the outgoing links of their vertex. The exponent `w` is very large.

Lean: `LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_physical_gap`
(`Examples/CompactGroupFermionPhysicalGapPEPS.lean`),
`LGT.YangMills.exists_hasFermionicPEPS_specialUnitary`,
`LGT.YangMills.exists_hasFermionicPEPS_unitary` (`Examples/StaggeredFermionPEPS.lean`). Notes:
[physical_gap.md](../conjectures/physical_gap.md),
[area_law_matter.md](../conjectures/area_law_matter.md).

### The sign of a fermionic contraction

On every finite lattice, the sign of the contraction of a fermionic network is the sign of the pairs
of links that interlace and both have odd parity, up to a sign at each vertex that depends only on
the parities of the links there. So the state of an even tensor is the sum of the products of its
numbers with this sign. In the modes of the network, particles and holes, the hopping terms of the
Hamiltonian are `Σ_{ij} U(p)_{ij} ⊗ Ψ†_{x,i} Ψ_{y,j}` without strings.

Lean: `LGT.Lattice.paritySign_reorderParity_eq` (`Gauge/ContractionSign.lean`),
`LGT.FermionicPEPS.projectedState_ofTensors` (`States/PEPS/Fermionic/TensorNetwork.lean`),
`LGT.YangMills.MatterSites.modeMap_fermionHopping_hole` (`Examples/StaggeredFermionPEPS.lean`).
Notes: [area_law_matter.md](../conjectures/area_law_matter.md).

### Fermionic PEPS for every `SU(N)`, from a gap in one parity sector

For `SU(N)`, `g ≠ 0` and bounded masses and hopping, on the square lattice whose last corner has no
link, `L ≥ 1`, let the ground state have a gap `Δ` on the gauge-invariant states with its parity of
the number of the fermions on every connected component, and `E_e² ≤ ε` with probability `3/4` for
every link. Then it is within `3/(L + 1)` of a gauge-invariant fermionic PEPS with bond spaces of
dimension at most `A (L + 1)^w`,

- for every `N ≥ 2`, if the number of the fermions is even on every component;
- for `N` odd, `SU(3)` included, in every parity sector, with one more mode, always occupied, at one
  vertex of every component with an odd number of fermions, for example for one baryon.

The sum over an auxiliary `ℤ₂` field is a sum over physical indices, so it does not change the bond
spaces. The gap and the bound of the electric energy are hypotheses, unproved for light fermions.
The exponent `w` is very large.

Lean: `LGT.YangMills.exists_lightFermions_hasFermionicPEPS_specialUnitary`,
`LGT.YangMills.exists_lightFermions_hasLabelledFermionicPEPS_specialUnitary`
(`Examples/SpecialUnitaryLightFermionPEPS.lean`),
`LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_sector_gap`
(`Examples/CompactGroupSignFermionPEPS.lean`), `LGT.FermionicPEPS.projectedState_sumNetwork`
(`States/PEPS/Fermionic/SumNetwork.lean`). Notes: [physical_gap.md](../conjectures/physical_gap.md).

### Lattice QED in 2+1 dimensions at strong coupling

With staggered fermions and fluxes truncated to `|l_e| ≤ n`, `n ≥ 1`, let the mass be `M ≥ 0`, and
let `|t_e| ≤ v`, `1/g² ≤ v` and `10368 e v < g²`. The ground state with the Gauss law on the `L × L`
lattice, `L ≥ 2`, is unique with a gap of at least `g²/2 − 144 e v`. It is within `2/L` of a unit
vector with the Gauss law whose amplitudes, up to the signs that eliminate the fermions, are those
of a PEPS of bond dimension at most `C L^κ`.

For pure compact QED without truncation, `g⁴ > 48 e`: for every `ε > 0` and `n` there is, for every
`L ≥ 1`, a PEPS of bond dimension at most `C L^κ` with bounded fluxes that satisfies the Gauss law
exactly and gives the mean value of every bounded operator `O` on at most `n` links up to `ε ‖O‖`.

Lean: `LGT.StaggeredQED.exists_isMatterPEPS` (`Examples/PEPS/StaggeredQED.lean`),
`LGT.CompactQED.exists_isLinkPEPS_forall_norm_sub_le` (`Examples/PEPS/UntruncatedGroundState.lean`).
Source: uses the approximation theorem for gapped ground states on square lattices in TNLean.

## Tensor networks for ground states at strong coupling, to any accuracy

### Pure gauge theory in every dimension

For `SU(N)`, `N ≥ 2`, on the open and the periodic hypercubic lattice of dimension `D ≥ 2`, let
`800 e (D−1)(6D−5) N λ ≤ g⁴ C_F` with `λ > 1`. For every `0 < ε ≤ 1` a gauge-invariant vector within
`ε` of the ground state is the state of tensors on the vertices and links, with bond dimension at
most

`1 + 2 (D L^D/ε)^w`, `w = log(128 e⁵ (D−1)(N²+1)⁴)/log λ`.

- For `SU(2)` in three dimensions and `g⁴ ≥ 1.3·10⁶` the bound is `1 + 2 (3L³/ε)⁸`.
- With symmetric tensors in the sense of Zohar and Burrello the bond dimension is larger by a power
  of `log(L/ε)` only.
- The same holds on any finite lattice whose plaquettes have four different links, for `SU(N)` and
  for every compact matrix group with `c > 0`, with the number of plaquettes at a link in the
  condition.

The ground state is unique, with a gap on all states that is proved.

Lean: `LGT.YangMills.exists_groundVector_network_hypercubic`,
`LGT.YangMills.exists_groundVector_network_specialUnitary`,
`LGT.YangMills.exists_groundVector_network_su2`,
`LGT.YangMills.IsLinkBasis.exists_groundVector_network` (`Examples/CompactGroupExpansionPEPS.lean`),
`LGT.YangMills.exists_groundVector_symmetricNetwork_hypercubic`
(`Examples/CompactGroupExpansionSymmetricPEPS.lean`). Source: the method, a truncated cluster
expansion as a network, is that of arXiv:1406.2973 for Gibbs operators. Notes:
[peps_from_expansion.md](../conjectures/peps_from_expansion.md).

### Heavy fermions on any finite lattice

Let every plaquette have four different links, and let every link or vertex belong to at most `d`
plaquettes and hopping terms, a plaquette counted with its vertices. For `SU(N)`, every `N ≥ 2`,
with `|m_v| ≥ M₀` of either sign and `|t_e| ≤ t₀`, let

`23040 e d² N² max(1/(2g²), t₀) λ ≤ min(M₀, (g²/2) C_F)`, `λ > 1`.

Then for every `0 < ε ≤ 1` a gauge-invariant vector within `ε` of the ground state is a multiple of
a contraction of even tensors on the links and vertices with a bond space of dimension at most
`4 (1 + 2 (K/ε)^w)`, `w = log(128 e⁹ d 256^N (N²+1)⁴)/log λ`, `K` the number of links and vertices.
On the open and the periodic hypercubic lattice of dimension `D ≥ 2` the condition is
`92160 e D⁴ N² max(1/(2g²), t₀) λ ≤ min(M₀, (g²/2) C_F)`. There is a version for compact matrix
groups with `c > 0` if the number of states of a link grows at most exponentially with a height that
a link variable raises by at most one; `w` contains this growth. Not proved: covariance of the
single tensors.

The proof is the cluster expansion for a general exchange factor; the interlaced bonds of disjoint
clusters give the sign of the order of their fermions.

Lean: `LGT.YangMills.exists_groundVector_fermionicNetwork_specialUnitary`,
`LGT.YangMills.exists_groundVector_fermionicNetwork_hypercubic`,
`LGT.YangMills.IsLinkBasis.exists_groundVector_fermionicNetwork`
(`Examples/CompactGroupFermionExpansionPEPS.lean`), `LGT.FermionicPEPS.pairSignValue_sum`
(`Reduction/ProductVacuum/ClusterSign.lean`). Notes:
[peps_from_expansion.md](../conjectures/peps_from_expansion.md).

## Thermal states

Here `β > 0` is the inverse temperature, `ρ` the Gibbs state, and
`I(A : Aᶜ) = S(ρ_A) + S(ρ_{Aᶜ}) − S(ρ)` the mutual information. No gap is assumed. The bounds grow
with `β` and say nothing about ground states.

### Mutual information and the flux through the boundary

For a finite system with a local abelian conservation law, let `P` be the projection on the Gauss
law and `H = Σ_i Φ_i` a Hamiltonian that respects it. In the state `P e^{−βH}/Tr(P e^{−βH})`, for
every region `D`,

`S_flux ≤ I(D : Dᶜ) ≤ S_flux + 2β Σ ‖Φ_i‖`,

the sum over the terms across the boundary and `S_flux` the Shannon entropy of the fluxes through
it.

Lean: `LGT.Thermal.GaussLaw.fluxEntropy_le_regionMutualInformation`,
`LGT.Thermal.GaussLaw.regionMutualInformation_le` (`Reduction/Thermal/AreaLaw.lean`). Source: spin
systems: 0704.3906.

### Hyperplanes: `U(1)` with scalar matter, and finite abelian groups

- For `U(1)` with compact scalar matter of masses `m_f > 0` on `{0,…,L−1}^d`, the mean of the mutual
  information over the parallel hyperplanes is at most `C L^{d−1}`, at every coupling and
  temperature, with `C` independent of `L` and of the cutoff of the fluxes and charges. Not proved:
  the bound for one given hyperplane.
- For a finite abelian group `G` every hyperplane obeys the bound
  `L^{d−1} (log |G| + 4β (b (d−1) + Σ_f |t_f|))`, `b ≥ 0` the coefficient of the plaquettes.

Fermions and nonabelian groups are not covered here; see the next entries.

Lean: `LGT.ThermalAreaLaw.exists_forall_sum_regionMutualInformation_le`,
`LGT.ThermalAreaLaw.regionMutualInformation_halfSpace_le` (`Examples/ThermalAreaLaw.lean`). Source:
spin systems: 0704.3906.

### Thermal area law on all states, with fermions

For `SU(N)`, `N ≥ 2`, with fermions of any mass on any finite lattice, `g ≠ 0` and `β > 0`, the
Gibbs state on all states of the links and vertices has finite entropy, and

`I(A : Aᶜ) ≤ 4 β N max(1/(2g²), t₀) |∂A|`,

`∂A` the plaquettes and hopping terms across the cut. For a compact matrix group with `c > 0`,
`a_e > 0` and `|b_p|, |t_e| ≤ B` the bound is `4 β N B |∂A|`. In Lean every site carries an idle
factor on its side of the cut, which adds to the entropies but not to the mutual information.

The general statements are that the Gibbs state exists for a bounded perturbation of an energy `u`
with `Σ e^{−βu} < ∞`, and that `S(ρ_X) + S(ρ_Y) ≤ S(ρ) + 2β ‖Φ‖` if `Φ` is the bounded interaction
of two parts `X` and `Y`.

Lean: `LGT.YangMills.exists_thermalState_specialUnitary`,
`LGT.YangMills.IsLinkBasis.exists_thermalState` (`Examples/CompactGroupThermal.lean`),
`LGT.IsThermalFamily.marginalEntropy_add_le` (`Net/ThermalEntropy.lean`),
`LGT.exists_isThermalFamily` (`Reduction/ThermalState.lean`). Source: the argument is that of
arXiv:0704.3906 for bounded interactions. Notes:
[thermal_states.md](../conjectures/thermal_states.md).

### Thermal area law on the gauge-invariant states

For `SU(N)`, every `N ≥ 2`, with fermions on the torus `(ℤ_L)^d` of any dimension, `g ≠ 0`, `β > 0`,
masses `|m_v| ≤ m₀` of either sign and hopping `|t_e| ≤ t₀` with a period `ℓ` that divides `L`, the
Gibbs state of `H` on the gauge-invariant states exists, has finite entropy, and satisfies

`I(A : Aᶜ) ≤ C (|∂A| + |F_A|)`

for every set `A` of vertices, taken with all links that touch it; `∂A` are the plaquettes and
hopping terms and `F_A` the links across the cut. `C` depends on `N, d, ℓ, g, β, m₀, t₀` only, and
there is no hypothesis on the state. The same holds for several flavours with staggered masses and
chemical potentials, `L` even and `ℓ = 2`, and for compact matrix groups with `c > 0` and bounded
couplings on finite lattices with

- a family `W` of symmetries of the lattice and the Hamiltonian, `|V| ≤ q |W|` for the set `V` of
  the vertices, that map every link to different links;
- at most `c' |V|` plaquettes and links, and a nonzero gauge-invariant vector at every vertex;

`C` then depends on `q` and `c'`. The translations enter through the mean electric energy of a link;
without them the bound contains the entropy of the cut links:
`I(A : Aᶜ) ≤ 4 β N B |∂A| + 2 S(ρ_{F_A})`.

Lean: `LGT.YangMills.exists_physicalThermalState_specialUnitary`
(`Examples/SpecialUnitaryPhysicalThermal.lean`),
`LGT.YangMills.exists_physicalThermalState_staggered` (`Examples/StaggeredFlavours.lean`),
`LGT.YangMills.IsLinkBasis.exists_physicalThermalState`
(`Examples/CompactGroupPhysicalThermal.lean`),
`LGT.YangMills.MatterSites.IsFermionMatter.thermal_physical_siteEntropy_add_le`
(`Models/YangMills/GaugeThermal.lean`). Notes:
[thermal_states.md](../conjectures/thermal_states.md).

### Tensor networks for thermal states

Consider a compact matrix group with `c > 0`, without matter or with commuting matter, on a finite
lattice whose plaquettes have four different links, with a bounded number of plaquettes and links at
a vertex and a nonzero gauge-invariant vector at every vertex. At every coupling and temperature,
for every `0 < ε ≤ 1` there is a gauge-invariant density matrix within `ε`, in trace norm, of the
Gibbs state on the gauge-invariant states that is a tensor network with tensors at the links and
vertices and bond dimensions at most

`exp(C (1 + β) log²(K (1 + β + 1/β)/ε))`,

`K` the number of vertices, links and plaquettes; `C` depends on the lower bound `a₀` of the `a_e`
and on the bounds of the other couplings, but not on the size of the lattice, on `β` or on `ε`. An
instance is the pure `SU(N)` theory on `(ℤ_L)^d`. Underlying it are a theorem for bounded local
terms on sites with infinitely many states, and a comparison of the Gibbs state with that of a
truncated Hamiltonian.

Lean: `LGT.YangMills.IsLinkBasis.exists_thermal_network`,
`LGT.YangMills.exists_thermal_network_specialUnitary` (`Examples/CompactGroupThermalNetwork.lean`),
`LGT.exists_network_thermal_bound` (`Reduction/ThermalNetworkBound.lean`),
`LGT.IsThermalFamily.norm_expectation_sub_le_of_cutoff` (`Net/ThermalCutoff.lean`). Source: the
network is that of Hastings, arXiv:cond-mat/0508554v3, for bounded terms; tensor networks for Gibbs
states of bounded local Hamiltonians: arXiv:1406.2973. Notes:
[thermal_states.md](../conjectures/thermal_states.md), section 3.

### Fermionic tensor networks for thermal states

With fermions, on finite connected lattices of any dimension with a link at every vertex, under the
same conditions, the preceding statement holds with a
*fermionic* tensor network, a network of numbers with the sign of the pairs of links that interlace
and are both occupied; the links count twice in `K`. Instances are `SU(N)` with several flavours of
quarks of any bounded masses on `(ℤ_L)^d`, `L ≥ 2`, and the same with staggered masses and chemical
potentials, `L` even. Two further forms:

- if the networks have bond dimensions at most `χ`, there is a density matrix within `ε` whose
  vector is a contraction of even fermionic operators with a bond space of dimension at most
  `16 χ⁴`;
- on lattices placed in the plane, as defined for the area law above, if the order of the vertices
  in the strings is that of their positions in some order of the positions, there is a network
  without signs for the state in an encoding with an auxiliary `ℤ₂` field.

Lean: `LGT.YangMills.IsLinkBasis.exists_fermionic_thermal_network`
(`Examples/GraphFermionNetwork.lean`), `LGT.YangMills.exists_fermionic_thermal_network_flavours`,
`LGT.YangMills.exists_fermionic_thermal_network_staggered`
(`Examples/SpecialUnitaryFermionicNetwork.lean`),
`LGT.YangMills.HasFermionicApproximation.exists_projectedState`
(`Examples/DensityOperatorNetwork.lean`), `LGT.YangMills.IsLinkBasis.exists_fermion_thermal_network`
(`Examples/FermionThermalNetwork.lean`). Notes:
[thermal_states.md](../conjectures/thermal_states.md), section 3.
