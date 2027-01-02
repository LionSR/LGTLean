# Yang–Mills theory at strong coupling: gaps, static potentials, glueballs

This page lists the theorems on the Kogut–Susskind Hamiltonian of a compact gauge group, mostly
without matter and mostly for a large bare coupling `g²`: the mass gap, the energy of static
charges, the vacuum and the Wilson loops on the infinite lattice, and the lowest excitations
(glueballs, and mesons of heavy quarks). The lattice spacing is fixed throughout, and no statement
concerns the continuum limit. In particular nothing here is a proof of the mass gap of continuum
Yang–Mills theory.

## Notation

* **Hamiltonian.** On a finite lattice `H = a Σ_e E_e² + Σ_p (β_p Tr U_p + h.c.)`, with the sum over
  the links `e` and the plaquettes `p`. The Kogut–Susskind Hamiltonian has `a = g²/2` and
  `β_p = β = −1/(2g²)`. Statements in terms of `g` are about these couplings.
  `H_E = (g²/2) Σ_e E_e²` is the electric energy. `a` is an energy, not the lattice spacing.
* **Electric energy of a link.** `E²` is the quadratic Casimir of generators with
  `tr(T_i T_j) = δ_ij/2`. The *link gap* `c` of a group is a positive lower bound for the nonzero
  eigenvalues of `E²` on a link. For the defining representation of `SU(N)` the Casimir number is
  `C_F = (N² − 1)/(2N)`.
* **Untruncated.** The links carry all representative functions of the group, without a cutoff of
  the representations. On a finite lattice, energies are min–max values over the algebraic states,
  or eigenvalues of the self-adjoint closure of `H`. The two agree, see
  [the spectrum](#the-spectrum-of-the-self-adjoint-hamiltonian).
* **Gauge-invariant states** satisfy the Gauss law at every vertex. With *static charges* the Gauss
  law at the given vertices is that of a fixed representation. `E₀` is the ground state energy
  without static charges, and `E(x, y)` is the lowest energy with a static quark at `x` and a static
  antiquark at `y`.
* **Lattices.** `d` is the dimension of space. The torus is `(ℤ_L)^d`, and the open lattice is
  `{0, …, L−1}^d`. `dist(x, y)` is the number of links of a shortest path.
* **Uniform in the volume** means that no constant depends on `L`.
* `e` in a numerical condition is Euler's number.

## The Hamiltonian and the electric energy

### The untruncated Kogut–Susskind Hamiltonian and its Gauss law

For a matrix group, such as `SU(N)` or `U(N)`, and any finite lattice, the Hamiltonian
`(g²/2) Σ_e E_e² − (1/(2g²)) Σ_p (Tr U_p + Tr U_p†)` commutes with all gauge transformations and
does not depend on the choice of the normalized generators. For `SU(N)` the gauge-invariant states
are the common kernel of the generators of the Gauss law, also with fermions in the defining
representation. A flux string along a path that follows no link twice has the electric energy
`(g²/2) C_F` per link.

Lean: `LGT.YangMills.hamiltonian_eq`, `LGT.YangMills.hamiltonian_congr`,
`LGT.YangMills.commute_gauge_hamiltonian` (`Models/YangMills/Defs.lean`),
`LGT.YangMills.mem_physical_iff_gauss_specialUnitary`,
`LGT.YangMills.mem_physical_fermions_iff_gauss_specialUnitary`,
`LGT.YangMills.electric_wilsonLine_vacuum_specialUnitary` (`Models/YangMills/SpecialUnitary.lean`).
Source: arXiv:1503.02312, `eq:KS_Ham` (line 699), lines 1106–1157; arXiv:1409.3085, lines 356–407.

### The electric energy of `SU(N)`: link gap, plaquette gap and linear potential

Let `N ≥ 2`. The least nonzero eigenvalue of `E²` on a link is `C_F`. On the gauge-invariant states
the least nonzero eigenvalue of `H_E` is `4·(g²/2) C_F` on the torus (`L ≥ 4`) and on the open
lattice (`L ≥ 2`) in every dimension `d ≥ 2`. With a static quark at `x` and a static antiquark at
`y ≠ x` the least eigenvalue of `H_E` is `(g²/2) C_F · dist(x, y)`.

Lean: `LGT.RepFunctions.isLeast_casimir_eigenvalue_specialUnitary`
(`Realization/SpecialUnitaryGap.lean`), `LGT.YangMills.isLeast_strongCoupling_gap_hypercubicTorus`,
`LGT.YangMills.isLeast_strongCoupling_gap_hypercubicOpen`
(`Models/YangMills/StrongCouplingGap.lean`), `LGT.YangMills.isLeast_electric_quarkPair`
(`Models/YangMills/StaticCharges.lean`).
Source: arXiv:1503.02312, lines 1075–1157.

### The electric gap of `SU(2)` is the girth of the lattice

For pure `SU(2)` with all spins, on any finite lattice with a cycle, the least nonzero eigenvalue of
`H_E` on the gauge-invariant states is `(g²/2)(3/4)` times the length of a shortest cycle, attained
by the Wilson loop of such a cycle. On the torus with `L ≥ 4` and `d ≥ 2` it is `(3/2) g²`.

Lean: `LGT.SU2Lattice.Untruncated.isLeast_strongCoupling_gap_girth`,
`LGT.SU2Lattice.Untruncated.isLeast_strongCoupling_gap_hypercubicTorus`
(`Models/SU2Lattice/StrongCouplingGap.lean`).
Source: arXiv:1503.02312, lines 1075–1135.

### All energies of one `SU(2)` plaquette

Consider untruncated `SU(2)` on a connected lattice with one independent closed path, such as a
single plaquette. Let `A` be the sum of the electric couplings of its links and `b = 2 Re β`. The
characters of all spins form an orthonormal basis of the space of all gauge-invariant vectors, and
there `H = (A/4) J(J+2) + b (S + S†)` with the shift `S`. If `20π|b| ≤ A`, the eigenvalues are
simple and `|E_J − (A/4) J(J+2)| ≤ 80π b²/A` for all `J = 0, 1, 2, …`. The general tool is a
statement on bounded perturbations of an operator with simple, uniformly separated levels.

Lean: `LGT.YangMills.loopHilbertBasis`, `LGT.YangMills.exists_hilbertBasis_onePlaquette`
(`Models/YangMills/OnePlaquette.lean`),
`ManyBody.IsCompactResolvent.exists_hilbertBasis_of_simple_levels`
(`Net/SchriefferWolff/SimpleLevels.lean`).
Source: not taken from a source.

## Electric flux at fixed centre charge

This section is about `SU(N)`, `N ≥ 2`, and the electric energy alone, without a magnetic term and
without dynamical matter. `P_N = (N+1)/N` for `N ≥ 3`, and `P₂ = 3/4`. Put
`C_k = (N+1) k (N−k)/(2N)`, the Casimir number of the `k`th exterior power of the defining
representation.

### The least Casimir number at each central character

Among all irreducible representations of `SU(N)` with the central character `k ∈ {0, …, N−1}`, the
`k`th exterior power is the unique one of least Casimir number, which is `C_k`. Consider a finite
list of irreducible labels (the links of a cut) with total character `k`. Its total Casimir number
is at least `C_k + P_N (n − 1)` for `k ≠ 0` and at least `P_N n` for `k = 0`, where `n` is the
number of nontrivial labels. Splitting the flux among several nonzero residues costs at least an
explicit positive amount above `C_k` that does not depend on the number of links. This amount is
attained by three residues, of which one may be zero. Two nonzero residues suffice except for the
odd character of `SU(2)`. Not proved: that the splittings extend to gauge-invariant states, and any
statement on the string tensions of the theory with the magnetic term, such as Casimir scaling.

Lean: `LGT.RepFunctions.exists_complete_flux_spectrum`
(`Models/YangMills/ExteriorFlux/Realization.lean`),
`LGT.RepFunctions.existsUnique_exterior_minimizer` (`Models/YangMills/ExteriorFlux/Minimum.lean`),
`LGT.RepFunctions.IsFluxMinimum.one_link`, `LGT.RepFunctions.IsFluxMinimum.count`
(`Models/YangMills/ExteriorFlux/Cuts.lean`), `LGT.RepFunctions.exists_pair_splitting`,
`LGT.RepFunctions.exists_three_splitting` (`Models/YangMills/ExteriorFlux/Sharp.lean`).
See [the normalization](../paper-gaps/lt01_antisymmetric_casimir.tex).

### Minimal flux on a graph is carried by a forest

Let every link of a finite graph have a positive weight. For every realizable assignment of centre
charges to the vertices some flow of least weighted cost `Σ_e w_e C_{k_e}` is supported on a forest.
Any assignment of irreducible representations to the links can be replaced, without changing its
divergence in the centre, by exterior powers on a forest inside its support. This lowers the energy
by at least `P_N` times the total weight of the nontrivial links that are removed. The reduction
acts on labels. Whether an invariant state exists for specified matter is a separate question about
intertwiners. The combinatorial part holds for charges in an abelian group and concave costs.

Lean: `LGT.RepFunctions.exists_minimizing_forest` (`Models/YangMills/ExteriorFlux/Forests.lean`),
`LGT.RepFunctions.IsFluxMinimum.exists_forest` (`Models/YangMills/ExteriorFlux/Reduction.lean`),
`LGT.Lattice.exists_subforest_of_concave` (`Gauge/ConcaveTransport.lean`).

### The electric energy is at least the cost of the centre flux

Let the centre act on the static matter at each vertex by a fixed character. On the gauge-invariant
algebraic states, and for nonnegative link weights, the electric energy is at least the least cost
of a centre flow with these charges. For two opposite nonzero centre charges `±k` at a distance of
at least `r`, every eigenvalue of `H_E` is `(g²/2) r C_k` or at least `(g²/2)(r C_k + P_N)`. At unit
weights the excess of the energy above `r C_k` bounds `P_N` times the squared norm of the part of
the state that is not on strings of length `r` in the exterior representation.

Lean: `LGT.RepFunctions.centralMinimum_mul_latticeInner_le_electric`,
`LGT.RepFunctions.electric_pair_dichotomy` (`Models/YangMills/ExteriorFlux/Electric.lean`),
`LGT.RepFunctions.IsFluxMinimum.offPath_le` (`Models/YangMills/ExteriorFlux/Physical.lean`).

### The electric potential between conjugate exterior charges

Put the `k`th exterior power, `k ≠ 0`, at `x` and its conjugate at `y ≠ x`. For all positive link
weights the least eigenvalue of the weighted electric energy on the gauge-invariant states is `C_k`
times the weighted distance of `x` and `y`. At the common coupling `g²/2` every other eigenvalue is
higher by at least `(g²/2)(N+1)/N` for `N ≥ 3` and `3g²/8` for `N = 2`. Strings on different sets of
links are orthogonal. No magnetic energy is included.

Lean: `LGT.YangMills.isLeast_electric_exteriorPair`, `LGT.YangMills.electric_exteriorPair_gap`
(`Models/YangMills/ExteriorFlux/Potential.lean`), `LGT.YangMills.exteriorString_mem_physical`
(`Models/YangMills/ExteriorFlux/String.lean`), `LGT.YangMills.latticeInner_exteriorString_eq_zero`
(`Models/YangMills/ExteriorFlux/StringInner.lean`).

### The multiplicity of the low electric levels counts paths

In the same setting the multiplicity of the lowest eigenvalue is the number of paths of minimum
weight from `x` to `y`. If every weight is at least `δ > 0`, the states with an energy less than
`δ P_N` above the minimum are spanned by the strings along paths without repeated links, one
independent state for each path, with the energy `C_k` times the weight of the path. For general
static sources of fixed centre character the states in this window are a direct sum over forests.
Single summands can then be zero or have a dimension larger than one.

Lean: `LGT.YangMills.finrank_exteriorPair_ground_eq_card_paths`,
`LGT.YangMills.finrank_pairBand_eq_card_paths` (`Models/YangMills/ExteriorFlux/StringCount.lean`),
`LGT.YangMills.pairBand_eq_span_stringVector` (`Models/YangMills/ExteriorFlux/StringBand.lean`),
`LGT.YangMills.electricBand_eq_iSup_fluxSector`, `LGT.YangMills.iSupIndep_fluxSector`
(`Models/YangMills/ExteriorFlux/ForestResolution.lean`).

## Mass gap and linear potential on finite lattices

### A product vacuum under weak local perturbations

Let `H = Σ_e ε_e + Σ_i V_i` on any finite set of sites. The site energies `ε_e` vanish on one vacuum
state of the site and are at least `Δ > 0` on the others. Each `V_i` acts on at most `k` sites and
has column sums at most `v`, and at most `b` terms act on a site. If `2e v b (k+1) ≤ Δ`, then `H`
has a simple eigenvalue, and the real part of every other eigenvalue is larger by at least
`Δ − 2e v b`. The condition and the gap do not involve the number of sites or of states of a site.
This is the method behind most of the gap theorems below.

Lean: `LGT.ProductVacuum.IsWeakPerturbation.exists_isDressedVacuum`
(`Reduction/ProductVacuum/Gap.lean`).
Source: method of Yarotsky, arXiv:math-ph/0412040.

### `SU(2)` with a cutoff of the spin

On the torus with `L ≥ 4`, `d ≥ 2` and spins `j ≤ n/2` on the links, let
`g⁴ ≥ (6250/3) e (d−1)` and `δ = (3/8) g² − (625/4) e (d−1)/g²`, so that `δ ≥ (4/5)(3/8) g²`. The
ground state is unique and gauge invariant, every other energy of a gauge-invariant eigenstate is at
least `E₀ + 4δ`, and with static charges of half-integer spin at `x` and `y` and integer spins
elsewhere the energies are at least `E₀ + δ·dist(x, y)`. The bounds are uniform in the volume and in
the cutoff `n`. A general version holds on any finite lattice with a bounded number of links in a
plaquette and of plaquettes at a link, with the girth in place of `4`.

Lean: `LGT.SU2Lattice.Untruncated.hypercubic_massGap_and_linearConfinement`,
`LGT.SU2Lattice.Untruncated.massGap_and_linearConfinement`,
`LGT.SU2Lattice.Untruncated.strongCoupling_kogutSusskind` (`Models/SU2Lattice/Confinement.lean`).
Source: extends arXiv:1503.02312, lines 1075–1157 (zeroth order in the magnetic term).

### `SU(2)` with all spins

For the same couplings and the same `δ`, without a cutoff: the infimum `E₀` of the energy is also
the infimum over the gauge-invariant states, the second min–max value on the gauge-invariant states
is at least `E₀ + 4δ`, and the infimum with static charges of spin `½` at `x ≠ y` is at least
`E₀ + δ·dist(x, y)`, uniformly in the volume. These theorems are stated for min–max values over
finitely supported wave functions in the spin basis.

Lean: `LGT.SU2Lattice.Untruncated.hypercubic_untruncated`,
`LGT.SU2Lattice.Untruncated.hypercubic_untruncated_kogutSusskind`
(`Models/SU2Lattice/UntruncatedGap.lean`).
Source: extends arXiv:1503.02312, lines 1075–1157.

### `SU(N)`: mass gap and linear static potential

Let `N ≥ 2`, `d ≥ 2` and `320 e N² (d−1) ≤ (N²−1) g⁴`, and put
`δ = (g²/2) C_F − 16 e N (d−1)/g²`, so that `δ ≥ (4/5)(g²/2) C_F`. On the torus (`L ≥ 4`) and on the
open lattice (`L ≥ 2`), without a truncation and uniformly in the volume:

* the gap above the vacuum on the gauge-invariant states is at least `4δ`;
* `E₀ + δR ≤ E(x, y) ≤ E₀ + (g²/2) C_F R` for `R = dist(x, y) ≥ 1`.

The underlying lower bounds hold for a compact matrix group with a link gap on any finite lattice,
with any couplings in a strong-coupling range and static matter in any representation.

Lean: `LGT.YangMills.strongCoupling_specialUnitary`
(`Models/YangMills/ClassicalStrongCoupling.lean`), `LGT.YangMills.isSquareLattice_hypercubicTorus`,
`LGT.YangMills.isSquareLattice_hypercubicOpen` (`Models/YangMills/StrongCoupling.lean`),
`LGT.YangMills.add_girth_le_minMaxValue`, `LGT.YangMills.add_mul_le_minMaxValue_static`
(`Models/YangMills/MassGap.lean`).
Source: not in the sources, which argue at order zero (arXiv:1503.02312, lines 1075–1157).

### `U(N)` and general compact groups

* `U(N)`, `N ≥ 1`: if `g⁴ ≥ 320 e (d−1)`, the gap on the gauge-invariant states is at least `4δ` and
  a static pair at distance `R` costs between `δR` and `(g²N/4) R`, with
  `δ = N(g²/4 − 16 e (d−1)/g²) ≥ N g²/5`.
* A compact group with link gap `c` and an `N`-dimensional unitary representation with scalar
  Casimir number `C ≠ 0`: if `160 e N (d−1) ≤ c g⁴`, the gap is at least `4δ` with
  `δ = (g²/2) c − 16 e N (d−1)/g²`. If moreover a central element acts by a number different from
  `1`, a static pair costs between `δR` and `(g²/2) C R`.
* Every compact connected group has some link gap `c > 0`.

The lattices are those of the previous entry.

Lean: `LGT.YangMills.strongCoupling_unitaryGroup` (`Models/YangMills/ClassicalStrongCoupling.lean`),
`LGT.YangMills.hasMassGap_of_hasLinkGap`, `LGT.YangMills.hasLinearPotential_of_hasLinkGap`
(`Models/YangMills/PhysicalHamiltonian.lean`), `LGT.RepFunctions.exists_hasLinkGap`
(`Realization/CompactLinkGap.lean`).
Source: not in the sources.

### `SO(N)` and `Sp(N)`

The least nonzero eigenvalue of `E²` on a link is `(N−1)/4` for `SO(N)`, `N ≥ 2`, and `(2N+1)/4` for
`Sp(N)`, `N ≥ 1`. On the lattices above, uniformly in the volume:

* `SO(N)`: if `640 e N (d−1) ≤ (N−1) g⁴`, the gap is at least `4δ` with
  `δ = g²(N−1)/8 − 16 e N (d−1)/g²`. For even `N` a static pair of defining charges at distance `R`
  costs between `δR` and `(g²(N−1)/8) R`.
* `Sp(N)`: if `1280 e N (d−1) ≤ (2N+1) g⁴`, the gap is at least `4δ` with
  `δ = g²(2N+1)/8 − 32 e N (d−1)/g²`, and a static pair costs between `δR` and `(g²(2N+1)/8) R`.

Lean: `LGT.RepFunctions.isLeast_casimir_eigenvalue_specialOrthogonal`,
`LGT.RepFunctions.hasLinkGap_specialOrthogonal` (`Realization/SpecialOrthogonalGap.lean`),
`LGT.RepFunctions.isLeast_casimir_eigenvalue_compactSymplectic`,
`LGT.RepFunctions.hasLinkGap_compactSymplectic` (`Realization/CompactSymplecticGap.lean`),
`LGT.YangMills.hasMassGap_specialOrthogonal`, `LGT.YangMills.hasLinearPotential_specialOrthogonal`,
`LGT.YangMills.strongCoupling_compactSymplectic` (`Models/YangMills/ClassicalStrongCoupling.lean`).
Source: not in the sources.

### Finite gauge groups

Let `D` be a unitary representation of dimension `n` of a finite group and `T_e` an electric term on
each link with gap `γ` whose kernel `c` has the sum `C = Σ_{h≠1} |c(h)|`. If `2(γ + 8C)|β| n³ ≤ γ²`,
then `Σ_e T_e − β Σ_p (W_p + W_p†)` has a unique gauge-invariant ground state, and every other
gauge-invariant energy is at least `4(γ − 8C|β| n³/γ)` higher, on every `L × L` torus with `L ≥ 4`
and every open rectangle. On open hypercubic lattices the same holds with `(d−1)|β|` in place of
`|β|`. A variant states the electric term by its energies on the irreducible representations.

Lean: `LGT.GroupElement.hasGroundStateGap_torus`,
`LGT.GroupElement.hasGroundStateGap_torus_energies`, `LGT.GroupElement.hasGroundStateGap_rectangle`,
`LGT.GroupElement.hasGroundStateGap_hypercubicOpen` (`Models/PureGauge/StrongCouplingGap.lean`).
Source: Hamiltonian of arXiv:1409.3085; method of Kirkwood and Thomas; cf. arXiv:math-ph/0412040.

### The spin-gauge model

Replace the links of compact QED by integer spins `ℓ ≥ 1`. On the torus with `L ≥ 4` and
`g⁴ ≥ 40 e (d−1)` put `δ = g²/2 − 4 e (d−1)/g²`. Every other eigenvalue on the gauge-invariant
states is at least `E₀ + 4δ`, and with static charges `±q`, `0 < |q| ≤ ℓ`, at `x ≠ y` the energy is
at least `E₀ + δ·dist(x, y)`, uniformly in the volume and in `ℓ`. A general version covers link
operators of norm at most one with weights.

Lean: `LGT.SpinGauge.hypercubic_strongCoupling` (`Examples/SpinGaugeStrongCoupling.lean`),
`LGT.StrongCoupling.IsWeakPlaquette.strongCoupling` (`Examples/StrongCouplingWeighted.lean`).
Source: model of arXiv:1503.02312, lines 1895–1898; the bounds are not in the source.

### Compact QED on the open square for `g⁴ ≥ 19`

For untruncated compact QED on the open `L × L` square with `g⁴ ≥ 19` the vacuum is unique, with a
gap on all states and a gap of at least `(3/2) g²` on the states without static charges, for every
`L`. The gaps are meant in the sense of quadratic forms. See
[compact QED gap](../conjectures/compact_qed_gap.md). Not proved: a gap for smaller `g⁴`.

Lean: `LGT.CompactQED.exists_gaps_square`,
`LGT.CompactQED.exists_isGappedGroundStateOn_square_of_nineteen`
(`Examples/CompactQEDPlaquetteGap.lean`).

### A heat-bath Hamiltonian in two dimensions with a gap at every coupling

For every strictly positive class function `w` on a finite group there is `γ > 0` such that on all
tori with sides at least two the heat-bath Hamiltonian `Σ_e (1 − P_e)` of the weight `Π_p w(U_p)`
has the simple ground state `√W` of energy zero and all its other eigenvalues are at least `γ`. For
a compact second countable Hausdorff group and a continuous `w` with maximum at most `r` times its
minimum, the heat-bath generator has the simple ground state energy zero and the rest of its
spectrum in `[1/(64 r³), ∞)`. This Hamiltonian is not that of Kogut and Susskind.

Lean: `LGT.exists_forall_isGapped_torus`, `LGT.PlaquetteBounds.isGappedOperator_torus`
(`Gauge/TorusHeatBathGap.lean`).

## The spectrum of the self-adjoint Hamiltonian

### Min–max values are eigenvalues

For a compact group with a continuous unitary representation, positive electric couplings and any
magnetic couplings, the closure of `H` on an invariant space of algebraic states is self-adjoint and
its spectrum is the set of the min–max values. For untruncated compact QED and for `SU(2)` in the
spin basis there is an orthonormal basis of eigenvectors whose `k`th eigenvalue is the `k`th min–max
value, and finitely many eigenvalues lie below every level.

Lean: `LGT.YangMills.spectrumSet_couplingHamiltonian` (`Models/YangMills/HilbertSpace.lean`),
`LGT.StrongCoupling.exists_hilbertBasis_minMaxValue` (`Examples/StrongCouplingU1Spectrum.lean`),
`LGT.SU2Lattice.Untruncated.exists_hilbertBasis_minMaxValueOn_physical`
(`Models/SU2Lattice/UntruncatedSpectrum.lean`).
Source: not in the sources.

### The gap and the static potential as spectral statements

For `SU(N)`, `U(N)` and compact groups with a link gap, under the strong-coupling conditions above,
the self-adjoint Hamiltonian on the gauge-invariant states has the simple lowest eigenvalue `E₀` and
the rest of its spectrum in `[E₀ + 4δ, ∞)`. The least point of the spectrum with a static pair lies
between the two linear bounds.

Lean: `LGT.YangMills.massGap_spectrum_of_isSquareLattice`
(`Models/YangMills/StrongCouplingSpectrum.lean`), `LGT.YangMills.HasMassGap.spectrum`,
`LGT.YangMills.HasLinearPotential` (`Models/YangMills/PhysicalHamiltonian.lean`).
Source: not in the sources.

### The physical Hilbert space and the time evolution

Let the gauge group be compact with a faithful continuous unitary matrix representation. The
gauge-invariant algebraic states are dense in the space of the functions in `L²(G^E; ℂ^m)` fixed by
every gauge transformation. On this space `H` is essentially self-adjoint and generates exactly one
strongly continuous unitary group. The gap and the static potential have there the bounds stated
above.

Lean: `LGT.YangMills.topologicalClosure_map_physical_eq_physicalStateL2`
(`Models/YangMills/PhysicalSpace.lean`), `LGT.YangMills.isSelfAdjoint_physicalOperatorL2`,
`LGT.YangMills.existsUnique_unitaryFlow_physicalL2`, `LGT.YangMills.HasMassGap.physicalL2`
(`Models/YangMills/PhysicalHamiltonian.lean`).
Source: not in the sources.

## More on static potentials

### The potential of `SU(N)` is at most linear at every coupling

For every `g² > 0`, every finite lattice with any plaquettes and every path `p` from `x` to `y ≠ x`
that follows no link twice, `E(x, y) ≤ E₀ + (g²/2) C_F |p|`.

Lean: `LGT.YangMills.groundEnergy_quarkPair_le` (`Models/YangMills/StringTensionUpper.lean`).
Source: not in the sources; extends arXiv:1503.02312, lines 1127–1157.

### The magnetic correction to an axial string of `SU(N)` is quadratic

Let `N ≥ 2` and `8192 e (d−1)² ≤ 3g⁴`, and put the quark and the antiquark at distance `R` along an
axis of the open box. Then

`E₀ + (1 − θ)(g²/2) C_F R ≤ E(x, y) ≤ E₀ + (g²/2) C_F R`,
`θ = (256 e (d−1)/(3g⁴))² (16(d−1) + 5)`,

uniformly in `N`, the size of the box and `R`. The same bounds hold for the string tension defined
by successive lower or upper limits, first in the volume and then in the distance. Not proved:
existence of either limit.

Lean: `LGT.YangMills.openStaticPotential_specialUnitary_quadratic`,
`LGT.YangMills.stringTension_specialUnitary_quadratic`
(`Models/YangMills/QuadraticStringTension.lean`).
Source: [proof and scope](../notes/magnetic_strings.md), extending the strong-coupling picture
in arXiv:1503.02312, lines 1127–1157. See also the
[square-chain example](../notes/square_chain.md).

### `U(N)` in two dimensions: an unbounded potential at every coupling

On the square lattice, periodic or open, of any size, with any plaquettes and for every `g² > 0`, a
static quark and a static antiquark at the maximum-norm distance `R ≥ 1` satisfy
`E(x, y) ≥ E₀ + (g²/(32N)) log(2R+1)`. More generally, if the gauge group contains the scalar
phases, static charges on any finite lattice cost at least a Coulomb energy. For a pair separated by
disjoint cuts with at most `A_k` links this gives `(g²/(4N)) Σ_{k<R} 1/A_k`. On a torus of fixed
width `W` the bound is linear, `(g²/(8NW)) R` along the long direction, and in three dimensions it
is bounded. Not proved: the expected linear potential. The argument does not apply to `SU(N)`.

Lean: `LGT.YangMills.groundEnergy_add_log_le_squareTorus_unitary`,
`LGT.YangMills.groundEnergy_add_log_le_squareOpen_unitary`,
`LGT.YangMills.groundEnergy_add_mul_dist_le_rectangularTorus`
(`Models/YangMills/PlanarConfinement.lean`), `LGT.YangMills.groundEnergy_add_sum_cut_le_quarkPair`,
`LGT.YangMills.groundEnergy_add_coulomb_le` (`Models/YangMills/CoulombLowerBound.lean`).
Source: not in the sources; Euclidean analogue: Glimm–Jaffe 1977, Fröhlich 1979, arXiv:2602.00436.

### `SO(N)`, `N` odd: a bounded potential at every coupling

For odd `N ≥ 3`, on open or periodic boxes of side `L ≥ 2` in dimension `d ≥ 2` and for every
`g² > 0`, `0 ≤ E(x, y) − E₀ ≤ g²(N−1)³/4 + 32(d−1)N/g²`, uniformly in the volume and the distance.
The bound uses that the holonomy of one loop carries the defining vector representation in
polynomials of degree `r` exactly if `r ≥ (N−1)/2`. Not proved: convergence of `E(x, y) − E₀` at
large distance.

Lean: `LGT.YangMills.hasBoundedPotential_specialOrthogonal_hypercubicOpen`,
`LGT.YangMills.hasBoundedPotential_specialOrthogonal_hypercubicTorus`
(`Models/YangMills/OrthogonalScreening.lean`),
`LGT.RepFunctions.hasLoopVector_specialOrthogonal_iff` (`Realization/OrthogonalLoop.lean`).

## Dynamical fermions

The Hamiltonian is now `H + Σ_x m_x ψ†_x ψ_x + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`.

### Massive fermions: a unique vacuum and a gap

Take staggered fermions with masses `|m_x| ≥ m₀ > 0` of either sign and hopping amplitudes
`|t_e| ≤ t` on the torus, `d ≥ 1`, `L ≥ 2`, and a compact group with link gap `c` and an
`N`-dimensional unitary representation. Put `Δ = min((g²/2) c, m₀)` and `w = max(1/(2g²), t)`. If
`160 e N d w ≤ Δ`, the self-adjoint Hamiltonian has one ground state, which is gauge invariant, and
the gap is at least `Δ − 32 e N d w ≥ (4/5)Δ`, uniformly in the volume. For `SU(N)`, `N ≥ 2`, one
has `c = C_F`. A general theorem holds on every finite lattice of bounded degree for matter with a
gauge-invariant state at every vertex, a gap `Δ` above it, and loops and hopping terms that are
small against `Δ` in the same sense.

Lean: `LGT.YangMills.massGap_staggered_specialUnitary`,
`LGT.YangMills.massGap_staggered_hypercubicTorus`, `LGT.YangMills.massGap_massiveFermions`
(`Models/YangMills/StaggeredMassGap.lean`), `LGT.YangMills.IsWeaklyCoupled.hasGappedVacuum`
(`Models/YangMills/DynamicalMatter.lean`).
Source: not in the sources.

### Screening: the static potential is bounded

With fermions in the defining representation of `SU(N)`, `|m_x| ≤ m₀` and `|t_e| ≤ t` on the torus,
`E(x, y) ≤ E₀ + 2N(m₀ + 8dt)` for all `x`, `y`, every `L` and every `g² ≥ 0`. The general theorem
holds for every compact group with a continuous unitary representation, every finite lattice and
every static charge that the fermions of its vertex screen. If the determinant of the representation
is one, these include arbitrary arrangements of quarks and antiquarks. A charge that a central
element distinguishes from the matter is not screened in this sense.

Lean: `LGT.YangMills.staticEnergy_specialUnitary_pair_le`, `LGT.YangMills.staticEnergy_le`,
`LGT.YangMills.minMaxValue_withStatic_le` (`Models/YangMills/Screening.lean`),
`LGT.Matter.Screening`, `LGT.Matter.Screening.isEmpty_of_charge_eq_smul`
(`Rep/ChargeScreening.lean`), `LGT.StaggeredSU.staticEnergy_le`
(`Examples/StaggeredStrongCoupling.lean`).
Source: numerics for truncated `SU(2)`, `d = 1`: 1505.04441, lines 120–125; the bound is not in the
sources.

### `SU(2)` with staggered fermions on open lattices, and matrix product states

On the open lattice in dimension `d ≥ 1` with the staggered mass `M > 0`, let `128|β_p| ≤ v`,
`8√2 |t_e| ≤ v` and `16d(4d+1)(2d−1) e v < Δ = min(M, 3g²/8)`. Without a truncation there is a
gauge-invariant ground state, unique over all static charges, with a gap of at least
`Δ − 8d(2d−1) e v`. On the open chain with `|t_e| ≤ t₀` and `160√2 e t₀ < Δ`, for every `0 < ε ≤ 1`,
it is within `ε` of a normalized gauge-invariant matrix product state of bond dimension at most
`x^{C log log x}`, `x = 24(L+1)/ε`, with spins of order `log x`. The approximation also holds for
any chain with a given gap.

Lean: `LGT.StaggeredSU2.exists_gapped_groundState` (`Examples/StaggeredSU2StrongCoupling.lean`),
`LGT.StaggeredSU2.exists_isOpenMPS_groundState` (`Examples/StaggeredSU2GroundStateMPS.lean`),
`LGT.GroundStateMPS.exists_isOpenMPS_su2` (`States/GroundStateMPS/SU2StrongCoupling.lean`).

## The infinite lattice

### The vacuum on `ℤ^d` at strong coupling

Let the gauge group be a compact matrix group with link gap `c` and an `N`-dimensional
representation, `d ≥ 2`, and `160 e N (d−1)|β| ≤ ρ c a` with `ρ < 1`. The ground-state expectation
values of local operators converge as the lattice grows to `ℤ^d`, with the same limit for periodic
and open boundary conditions. The limit `ω` is a state of the quasi-local algebra, invariant under
translations and gauge transformations, and its correlations decay exponentially.

Lean: `LGT.YangMills.IsLinkBasis.tendsto_vacuumState`,
`LGT.YangMills.IsLinkBasis.exists_state_quasiLocal`,
`LGT.YangMills.IsLinkBasis.infiniteVolumeState_translate`,
`LGT.YangMills.IsLinkBasis.norm_infiniteVolumeState_mul_sub_le`
(`Models/YangMills/InfiniteVolume.lean`), `LGT.YangMills.IsLinkBasis.infiniteVolumeState_gauge`
(`Models/YangMills/VacuumGaugeInvariance.lean`).
Source: not in the sources.

### The gap of the infinite system

In the same setting, `(4/5) c a (ω(O*O) − |ω(O)|²) ≤ Re ω(O*[H, O])` for every local `O` with a
bounded commutator. On the Hilbert space of `ω`, with its vacuum vector `Ω`, the operator
`OΩ ↦ [H, O]Ω` is essentially self-adjoint, its closure generates the dynamics of the infinite
lattice, `0` is a simple eigenvalue, and the rest of the spectrum lies in `[(4/5) c a, ∞)`. At every
coupling the dynamics is the norm limit of the evolutions in finite regions.

Lean: `LGT.YangMills.IsLinkBasis.infiniteVolumeState_gap`
(`Models/YangMills/InfiniteVolumeGap.lean`),
`LGT.YangMills.IsLinkBasis.tendsto_infiniteVolumeDynamics`
(`Models/YangMills/InfiniteVolumeDynamics.lean`),
`LGT.YangMills.IsLinkBasis.closure_infiniteVolumeHamiltonian`,
`LGT.YangMills.IsLinkBasis.isGappedOperator_closure_infiniteVolumeHamiltonian`
(`Models/YangMills/InfiniteVolumeCore.lean`).
Source: not in the sources.

### `SU(N)`, `U(N)`, `SO(N)` and `Sp(N)` on `ℤ^d` with explicit constants

For `d ≥ 2` the infinite-volume vacuum exists, the self-adjoint Hamiltonian has the gap `Δ`, and on
the closed span of the vectors `XΩ`, `X` gauge invariant, it has the gap `4δ`:

* `SU(N)`, `N ≥ 2`, if `320 e N² (d−1) < (N²−1) g⁴`: `Δ = g²(N²−1)/(5N)`,
  `δ = g²(N²−1)/(4N) − 16 e N (d−1)/g²`;
* `U(N)`, `N ≥ 1`, if `320 e (d−1) < g⁴`: `Δ = g²N/5`, `δ = N(g²/4 − 16 e (d−1)/g²)`;
* `SO(N)`, `N ≥ 2`, if `640 e N (d−1) < (N−1) g⁴`: `Δ = g²(N−1)/10`,
  `δ = g²(N−1)/8 − 16 e N (d−1)/g²`;
* `Sp(N)`, `N ≥ 1`, if `1280 e N (d−1) < (2N+1) g⁴`: `Δ = g²(2N+1)/10`,
  `δ = g²(2N+1)/8 − 32 e N (d−1)/g²`.

The theories for two orthonormal eigenbases of the electric energy of a link are isomorphic,
including dynamics and vacuum.

Lean: `LGT.YangMills.hasInfiniteVolumeVacuum_specialUnitary`,
`LGT.YangMills.hasInfiniteVolumeVacuum_unitary`,
`LGT.YangMills.hasInfiniteVolumeVacuum_specialOrthogonal`,
`LGT.YangMills.hasInfiniteVolumeVacuum_compactSymplectic`
(`Models/YangMills/InfiniteVolumeClassical.lean`),
`LGT.YangMills.IsLinkBasis.isGappedOperator_gaugeInvariantSector`
(`Models/YangMills/GaugeInvariantSector.lean`), `LGT.YangMills.IsLinkBasis.exists_quasiLocalEquiv`
(`Models/YangMills/LinkBasisChange.lean`).
Source: not in the sources.

### Area law of the Wilson loops

Let `d ≥ 2`. In the infinite-volume vacuum of the theory without matter, the Wilson loop `W` of an
`R × S` rectangle in a coordinate plane satisfies `|ω(W)| ≤ 2N (√2 e^{1/4})^{2(R+S)} ρ^{RS}` with

* `ρ = 320 e N² (d−1)/((N²−1) g⁴) < 1` for `SU(N)`, `N ≥ 2`;
* `ρ = 320 e (d−1)/g⁴ < 1` for `U(N)`, `N ≥ 1`;
* `ρ = 160 e N (d−1)/(c g⁴) < 1` for a compact matrix group with link gap `c` and an element
  represented by a scalar `ζ ≠ 1`.

For a loop of any form in the `SU(N)` theory the exponent `RS` is replaced by the number of cells of
a coordinate plane around which the projection of the loop winds a number of times not divisible by
`N`. The bound also holds on finite lattices, uniformly in the size. Not proved: a lower bound.

Lean: `LGT.YangMills.wilsonLoop_area_law_specialUnitary`,
`LGT.YangMills.norm_loop_le_specialUnitary`, `LGT.YangMills.wilsonLoop_area_law_unitary`,
`LGT.YangMills.IsInfiniteVolumeVacuum.wilsonLoop_area_law`,
`LGT.YangMills.IsLinkBasis.norm_vacuumState_loopOperator_le_pow_cells`
(`Models/YangMills/WilsonLoopAreaLaw.lean`).
Source: for the Euclidean theory at strong coupling a classical result, see arXiv:2509.04688, line
72.

### A perimeter law for product observables in a perturbed product vacuum

Let `H = Σ_e ε_e + Σ_i c_i V_i` be Hermitian on any finite set of sites, with `|c_i| ≤ ρ < 1`, site
energies with gap `Δ` above a vacuum state, `V_i` with column sums at most `v` on at most `k` sites,
at most `b` terms at a site, and `2e (e^{2k} v) b (k+1) ≤ Δ`. Let `w = Π_e w_e` be a product of
phases of the sites, equal to one on the vacuum states. In the ground state
`|⟨w⟩| ≥ exp(−(K/k)|B|)`, where `B` is the set of the terms that do not commute with `w` and
`Σ_e ρ^{dist(e,e')} ≤ K` for all `e'`. No symmetry is assumed, and the number of sites does not
enter. The constants depend on the number of states of a site, so the theorem does not apply to a
compact group without a cutoff. It is used for the Wilson loops of the `ℤ₂` theory.

Lean: `LGT.ProductVacuum.exp_neg_card_le_norm_vacuumExpectation`
(`Reduction/ProductVacuum/PerimeterLaw.lean`).

### A cutoff of the flux changes local mean values little, uniformly in the volume

For compact QED on the open lattice, `d ≥ 2` and `g⁴ > 48 e (d−1)`, the ground states with the
fluxes restricted to `|l_e| ≤ M` and without a cutoff differ on an observable `A` of the links in
`Y` by at most `C|Y| ‖A‖ x^M/M!`, `x = 2√(d−1)/g²`, for every `L`. The same holds for the `ℤ_n`
theory, uniformly in `n`, if `g⁴ > 12π² e (d−1)`, with `x = π√(d−1)/g²`. The constant `C` depends on
`d` and `g` and is not computed. There is no matter.

Lean: `LGT.CompactQED.exists_norm_fluxBox_sub_le`, `LGT.ZNLimit.exists_norm_fluxBox_sub_le`
(`Examples/CompactQEDFluxTruncation.lean`).

## The energy levels above the vacuum

### All levels above one pattern (no gauge theory)

Let `H = Σ_b h_b + Σ_X V_X`, where the `h_b ≥ 0` are diagonal, vanish together in a single
configuration and have a common gap, and the `V_X` are local, of relative size `s` and exponentially
decaying. For small `s` the levels on a closed invariant subspace that contains this configuration
satisfy `|E_k(H) − E₀(H) − e_k| ≤ C s e_k` for all `k`, where `e_k` are the levels of `Σ_b h_b`.
`C` depends only on the decay rate. It does not depend on the volume, `k`, the energies or the
dimension of a site. The levels are variational. They are eigenvalues if only finitely many of the
configurations that occur in the subspace have energies below each bound. The theorem is restricted
to a single pattern.

Lean: `LGT.PatternGap.exists_levels` (`Reduction/PatternLevels.lean`),
`LGT.FluxTail.abs_level_sub_le`, `LGT.FluxTail.exists_eigenvectors_level`
(`Reduction/EnergyLevels.lean`).

### Every energy level of pure `SU(N)`

Let `N ≥ 2`, on any finite lattice whose plaquettes have four steps, with at most `q` plaquettes at
a link. For `|β_p| ≤ θ ≤ x₀ a` the eigenvalues on the gauge-invariant states satisfy
`|E_k − E₀ − e_k| ≤ K (θ/a) e_k` for all `k`, where `e_k` are the eigenvalues of `a Σ_e E_e²`. The
constants `x₀`, `K` depend on `N` and `q` only and are not computed. The error is relative, so
single levels are resolved only at the bottom of the spectrum. The `e_k` are not computed. A version
holds for compact groups with `c > 0`.

Lean: `LGT.YangMills.exists_spectrum_specialUnitary` (`Examples/PureGaugeSpectrum.lean`),
`LGT.YangMills.exists_levels_pureGauge` (`Models/YangMills/PureGaugeLevels.lean`).
See [particle spectrum](../conjectures/particle_spectrum.md).
Source: arXiv:math-ph/0411042 treats the spectrum as a set.

## Glueballs on finite tori

Conventions for this and the next section. The theory is pure and untruncated, on the torus with
`L ≥ 5` or on `ℤ^d`, and all states are gauge invariant. `|β_p| ≤ θ ≤ x₀ a` with `θ > 0`. The
positive constants `x₀`, `K`, `κ` and those in `O(·)` depend on `N` and `d` only and are not
computed. In particular all bounds on tori are uniform in `L`. If one real `β` is the coupling of
all plaquettes, it is assumed nonzero where a statement says so, and one can take `θ = |β|`; the
Kogut–Susskind coupling has `β < 0`. `|P|` is the number of plaquettes. Momenta are `k ∈ ℝ^d` modulo
`2π`. `C` is the charge conjugation of the gauge field. The leading values are those of
strong-coupling series and are not new; the theorems are the bounds on the remainders. Not proved:
scattering, and any statement on the continuum limit. The general reference in the repository is
[particle spectrum](../conjectures/particle_spectrum.md).

### An isolated band of one glueball for `SU(N)`

Let `N ≥ 2` and `n = |P|` for `N = 2`, `n = 2|P|` for `N ≥ 3`. Above the ground state there are
exactly `n` eigenvalues, with multiplicity, with `|E − E₀ − 4aC_F| ≤ K (θ/a) 4aC_F`, and every
other energy is at least `E₀ + (1 − Kθ/a) a (4C_F + κ)`. The corresponding space has an orthonormal
basis `Φ_i` labelled by the plaquettes, with an orientation for `N ≥ 3`, in which
`HΦ_j = Σ_i t_ij Φ_i` and `|t_ij − (E₀ + 4aC_F) δ_ij| ≤ K θ e^{−dist(i,j)/2}`. The couplings `β_p`
may vary from plaquette to plaquette. The proof uses that only the defining representation and its
conjugate have the Casimir number `C_F`.

Lean: `LGT.YangMills.exists_glueball_band`, `LGT.YangMills.exists_glueball_particle`
(`Examples/GlueballBand.lean`), `LGT.PatternGap.exists_local_band` (`Reduction/BandLocality.lean`,
no gauge theory), `LGT.YangMills.electric_levels_torus` (`Models/YangMills/GlueballLevels.lean`),
`LGT.YangMills.eq_or_eq_of_casimir_eq` (`Models/YangMills/CasimirEquality.lean`).

### Glueballs at a given momentum

Let the coupling of a plaquette depend on its directions only. Then the basis `Φ_i` can be chosen
such that the translations permute it up to a phase. In its plane waves `H` is a Hermitian matrix
`ε(k)` of size `n/L^d` for real `k`, which is entire in `k`. On the strip `Σ_μ |Im k_μ| ≤ 1/8` the
entries of `ε(k) − (E₀ + 4aC_F)` are at most `K θ`, uniformly in `L`. The band has an orthonormal
basis of joint eigenvectors of `H` and the translations.

Lean: `LGT.YangMills.exists_glueball_dispersion` (`Examples/GlueballDispersion.lean`),
`LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_momentum_basis`
(`Models/YangMills/GlueballMomentum.lean`).

### `SU(2)`: hopping and dispersion

The coupling of a plaquette depends on its directions only, and for `d = 2` and `d = 3` below it is
one complex number `β`.

* **Hopping.** The matrix elements between different plaquettes are `−(2 Re β_p)(2 Re β_q)/(21a)` if
  they have a common link and `0` otherwise, up to `K (θ³/a²) e^{−dist/4}`.
* **`d = 2`.** With `m₀` independent of `k`, `ε(k) = m₀ − 2h (cos k₁ + cos k₂) + O(θ³/a²)`,
  `h = (2 Re β)²/(21a)`. If `21 K' θ³ < 8a (Re β)²`, the minimum over the real momenta is at `k = 0`
  and only there, and the energies of the band are not all equal.
* **`d = 3`, at rest.** The three states of momentum zero have the energies
  `E₀ + 3a − (71/105)(2 Re β)²/a`, once, and `E₀ + 3a − (11/105)(2 Re β)²/a`, twice, up to
  `O(θ³/a²)`. The two upper energies are exactly equal, for every `L ≥ 5` and in infinite volume,
  and under the reflections of the axes all three states have the parity `+` relative to the ground
  state.

Lean: `LGT.YangMills.exists_glueball_hopping` (`Examples/GlueballHopping.lean`),
`LGT.YangMills.exists_glueball_dispersion_square` (`Examples/GlueballSquareLattice.lean`),
`LGT.YangMills.exists_glueball_rest_cubic` (`Examples/GlueballCubicLattice.lean`),
`LGT.YangMills.exists_glueball_levels_cubic` (`Examples/GlueballCubicLevels.lean`).

### `SU(3)`: the band splits at first order

Since `∫ (tr U)³ dU = 1`, the two orientations of a plaquette are coupled. The band has two
eigenvectors for each plaquette, with the energies `E₀ + (16/3)a ± |β_p|` up to `O(θ²/a)`. For real
couplings they can be chosen as eigenvectors of `C`, with `C = ±1` at `E₀ + (16/3)a ± β_p`, and `C`
and the translations fix the ground state. Here `β_p` depends on the directions of the plaquette
only.

Lean: `LGT.YangMills.exists_glueball_splitting` (`Examples/GlueballSplitting.lean`),
`LGT.YangMills.exists_glueball_parity` (`Examples/GlueballParity.lean`).

### `SU(3)`: all energies and the gap to second order

For arbitrary complex couplings `|β_p| ≤ θ` the `2|P|` energies of the band, relative to
`E₀ + (16/3)a`, agree with the eigenvalues of an explicit Hermitian matrix, with multiplicity, up
to `O(θ³/a²)`. For a uniform real `β < 0` and `d ≥ 2` the gap above the vacuum is

`m₃(d) = (16/3)a − |β| + (13/40 − 2(8d−12)(11/612)) β²/a`

up to `O(|β|³/a²)`. The second-order coefficient is `1109/6120` for `d = 2` and `−217/2040` for
`d = 3`.

Lean: `LGT.YangMills.glueballMatrixThree` (`Models/YangMills/GlueballMatrixThree.lean`),
`LGT.YangMills.exists_glueball_energies_three` (`Examples/GlueballBandThree.lean`),
`LGT.YangMills.exists_glueball_gap_torus_three` (`Examples/GlueballGapThree.lean`),
`LGT.YangMills.massCoefficientThree_square`, `LGT.YangMills.massCoefficientThree_cubic`
(`Models/YangMills/MassCoefficientThree.lean`).

### `SU(N)`, `N ≥ 3`: all energies to second order

For `N ≥ 3`, `d ≥ 2` and arbitrary complex `|β_p| ≤ θ`, the `2|P|` energies of the band, relative to
`E₀ + 4aC_F`, agree with the eigenvalues of an explicit matrix, with multiplicity, up to
`O(θ³/a²)`. For `N ≥ 4` and `L ≥ 3` the first-order matrix vanishes, and every element of the
second-order matrix in the basis of oriented squares is evaluated. The element between a square and
its reversal is `(1/a)(N z²/((N²−1)(N²+1)) − 1_{N=4} (2/5) z̄²)`, where `z` is the coupling of the
oriented square. For real couplings it changes sign between `SU(4)` and `SU(5)`.

Lean: `LGT.YangMills.exists_oriented_energies` (`Examples/GlueballOrientedBand.lean`),
`LGT.YangMills.IsLinkBasis.firstForm_eq_zero` (`Examples/GlueballLinear.lean`),
`LGT.YangMills.IsLinkBasis.secondForm_eq_glueballForm`, `LGT.YangMills.isHermitian_glueballMatrix`
(`Examples/GlueballForm.lean`), `LGT.YangMills.IsLinkBasis.secondForm_reversal`
(`Examples/GlueballOrientation.lean`).

### `SU(N)`, `N ≥ 4`: the gap to second order and its charge parity

Let `d ≥ 2` and let `β ≠ 0` be real and uniform. The second-order matrix splits into blocks with
`C = ±1`. Its least eigenvalue belongs to `C = −1` if `d = 2` and `N ≥ 5`, and to `C = +1` if
`N = 4` or `d ≥ 3`, and the other block lies strictly higher. The gap on the torus is
`4aC_F + c_{N,d} β²/a + O(|β|³/a²)` for both signs of `β`, with an explicit `c_{N,d}`, for example
`c_{5,2} = −895/9408` and `c_{5,3} = −17195/122304`. The blocks are written with the incidence
matrix of links and squares, signed for `C = −1`.

Lean: `LGT.YangMills.exists_glueball_gap_torus` (`Examples/GlueballGap.lean`),
`LGT.YangMills.isLeast_glueballShifts`, `LGT.YangMills.parity_gap_glueballMatrix`
(`Examples/GlueballMinimum.lean`), `LGT.YangMills.parityLower_five_square`,
`LGT.YangMills.parityLower_five_cubic` (`Examples/GlueballParityShift.lean`),
`LGT.YangMills.parityMatrix_eq_gram`, `LGT.YangMills.isLeast_parityMatrix`,
`LGT.YangMills.parityLower_odd_lt_minimum` (`Examples/GlueballBoundary.lean`),
`LGT.YangMills.squareIncidence`, `LGT.YangMills.squareIncidence_mulVec_const`
(`Models/YangMills/SquareIncidence.lean`).

### `SU(N)`, `N ≥ 3`: the first excitation is a single state at rest

Let `d ≥ 2` and let `β ≠ 0` be real and uniform, with `β < 0` if `N = 3`. The first excited level on
the torus is spanned by one state `φ`. The ground state `Ω` and `φ` are invariant under the
translations, `CΩ = Ω`, and `Cφ = −φ` for `d = 2`, `N ≥ 5` and `Cφ = φ` otherwise. Measured from the
energy of `φ`, the infimum of the energy on the complement of `Ω` and `φ` lies between `A β²/(aL²)`
and `B β²/(aL²)`, and every state of the opposite charge parity orthogonal to `Ω` has at least the
energy `A β²/a`, with `A, B > 0` independent of `L` and `β`. Not proved: an upper bound in the
opposite parity that matches.

Lean: `LGT.YangMills.exists_isolated_glueball_charge`, `LGT.YangMills.exists_glueball_charge`
(`Examples/GlueballChargeMass.lean`). Definitions: `LGT.YangMills.IsLinkBasis.IsTorusMassPair`
(`Models/YangMills/TorusMassPair.lean`), `LGT.YangMills.IsLinkBasis.HasTorusExcitationBounds`
(`Models/YangMills/TorusExcitationBounds.lean`), `LGT.PatternGap.HasExcitationSeparation`
(`Reduction/BandSeparation.lean`). Steps of the proof:
`LGT.YangMills.IsLinkBasis.IsCovariantBand.charge_eq_reverse` (`Examples/GlueballCharge.lean`),
`LGT.YangMills.IsLinkBasis.IsCovariantBand.glueball_separation`
(`Examples/GlueballSeparation.lean`), `LGT.PatternGap.IsIsolatedBand.torus_separation`
(`Reduction/BandTorusSeparation.lean`).

### Bounds on the dispersion on tori

In the setting of the previous entry, at every momentum of the torus the increase of the least
energy above rest is bounded from both sides by positive multiples of `(β²/a) Σ_μ (1 − cos k_μ)`.
The lower bound comes from a coercive estimate of the second-order form, after a change of sign of
one orientation where the lowest state has `C = −1`. A state at rest that attains the lower bound
gives the variational gap on the whole space of gauge-invariant states.

Lean: `LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_form_bounds_three`
(`Examples/GlueballRestMinimumThree.lean`),
`LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_form_bounds_oriented`
(`Examples/GlueballRestForm.lean`),
`LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_oriented_rest`,
`LGT.YangMills.IsLinkBasis.IsCovariantBand.mass_oriented` (`Examples/GlueballRestComparison.lean`),
`LGT.YangMills.glueballWeight_lower`, `LGT.YangMills.glueballCoercivity_pos`
(`Examples/GlueballWeight.lean`),
`LGT.YangMills.IsLinkBasis.IsCovariantBand.isLeast_of_signed_rest`
(`Models/YangMills/GlueballRestVector.lean`), `LGT.signedMatrix` (`Reduction/BlochSign.lean`),
`LGT.restVector` (`Reduction/BlochRestVector.lean`).

### The thresholds of both charge parities, and the parity switch of `SU(3)`

Let `N ≥ 3`, `d ≥ 2` and `β ≠ 0` real and uniform, of either sign. In each of the sectors `C = ±1`,
orthogonally to the vacuum, the least energy is attained by an eigenstate and equals an explicit
second-order expression up to `O(|β|³/a²)`. For `SU(3)` the excitation energies `r₊`, `r₋` of the
two sectors satisfy

`r₋ − r₊ = −2β + ((880d − 1879)/6120) β²/a + O(|β|³/a²)`, `|r₋ − r₊| ≥ |β|`,

so the first excitation has `C = +1` for `β < 0` and `C = −1` for `β > 0`, uniformly in `L`. Not
proved: simplicity of the level in the heavier sector and, for `SU(3)` with `β > 0`, simplicity or a
minimum at rest.

Lean: `LGT.YangMills.exists_glueball_charge_spectrum` (`Examples/GlueballChargeMass.lean`),
`LGT.YangMills.exists_glueball_parity_switch`, `LGT.YangMills.chargeDifferenceThree`
(`Examples/GlueballParitySwitch.lean`), `LGT.YangMills.IsLinkBasis.HasTorusChargeMinima`
(`Models/YangMills/TorusParityMinima.lean`). Steps of the proof:
`LGT.YangMills.isLeast_chargeShifts`, `LGT.YangMills.parityThreshold_three_odd`
(`Examples/GlueballChargeShift.lean`), `LGT.YangMills.exists_matching_parity_states`
(`Reduction/ParityStates.lean`), `LGT.YangMills.IsLinkBasis.IsCovariantBand.charge_matching`
(`Examples/GlueballChargeMatching.lean`), `LGT.PatternGap.IsIsolatedBand.isLeast_eigenspace`
(`Reduction/BandSubspaceMinimum.lean`).

## Glueballs on the infinite lattice

The conventions are those of the previous section. The spectrum is that of the Hamiltonian of `ℤ^d`
on the closed span of the vectors `XΩ`, `X` gauge invariant, in the Hilbert space of the vacuum. The
*mass gap* `m` is the least point of this spectrum above `0`. All plaquettes have the same coupling
`β`, which is complex unless it is said to be real.

### The lowest part of the spectrum and the mass gap for `SU(N)`

As `L → ∞` the matrices `ε_L(k) − E₀(L)` converge, up to similarity, to one matrix `M(k)`, analytic
in `k`. For real `k` its eigenvalues are real and belong to the spectrum, and every other point of
the spectrum is `0` or at least `a(4C_F + κ/2)`. For `N ≥ 2` and `d ≥ 2` the mass gap is a point of
the spectrum and `|m − 4aC_F| ≤ Kθ`. The first statement holds for a compact group if the bands on
all tori are given as a hypothesis, which is proved for `SU(N)`.

Lean: `LGT.YangMills.exists_infinite_spectrum` (`Models/YangMills/GlueballIsolated.lean`),
`LGT.YangMills.exists_mass_gap_specialUnitary` (`Examples/GlueballMassUnitary.lean`),
`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_tendsto_mass`
(`Models/YangMills/GlueballMassLimit.lean`, convergence of the gaps of the tori to `m`).

### `SU(2)`: dispersion relation and mass

* **`d = 2`.** `ε_L(k) − E₀(L)` converges to one function `F(k)`, holomorphic for
  `|Im k₁| + |Im k₂| < 1/16`, uniformly in the momenta of the tori. Its leading dependence on `k` is
  that on the torus, and `F(0) = 3a + (3/35)(2 Re β)²/a + O(θ³/a²)`. If `θ³` is small compared with
  `a (Re β)²`, its minimum is at `k = 0` and only there.
* **Every `d`.** `M(k)` is holomorphic for `Σ_μ |Im k_μ| < 1/16`, and for real `k` it has the
  characteristic polynomial of a Hermitian matrix that is explicit up to `O(θ³/a²)`.
* **The mass gap, `d ≥ 2`,** is `m = 3a + (7/15 − (16d−24)/21)(2 Re β)²/a + O(θ³/a²)`.
* **It is the energy of a glueball at rest.** If also `θ³ ≤ x₀ a (Re β)²`, the least energy of one
  glueball at the momentum `k` exceeds `m` by an amount between two positive multiples of
  `((2 Re β)²/a) Σ_μ (1 − cos k_μ)`.

Lean: `LGT.YangMills.exists_glueball_dispersion_infinite`,
`LGT.YangMills.exists_glueball_matrix_infinite` (`Examples/GlueballIsolated.lean`),
`LGT.YangMills.exists_mass_gap_second_order` (`Examples/GlueballMass.lean`),
`LGT.YangMills.exists_mass_gap_at_rest` (`Examples/GlueballRestEnergy.lean`).

### `SU(3)`: the mass gap

Let `d ≥ 2`. To first order `m = (16/3)a − |β| + O(θ²/a)`, for complex uniform `β`, and the spectrum
below `a(16/3 + κ/2)` consists of `0` and points within `O(θ²/a)` of `(16/3)a ± |β|`. For real `β`
the second-order term is

* `(13/40 − 2(8d−12)(11/612)) β²/a` for `β ≤ 0`, that is `−217/2040` in `d = 3`;
* `(1/4 − (11/612)(8d−12) − 5/306) β²/a` for `β > 0`, that is `11/612` in `d = 3`,

with an error `O(θ³/a²)`. For `β < 0` the masses on the tori converge to `m`, and the error bound
holds with the same constants on the tori and in the limit.

Lean: `LGT.YangMills.exists_mass_gap_three`, `LGT.YangMills.exists_glueball_splitting_infinite`
(`Examples/GlueballSplittingInfinite.lean`), `LGT.YangMills.exists_mass_gap_three_second_order`
(`Examples/GlueballSignedMass.lean`), `LGT.YangMills.exists_glueball_mass_three`
(`Examples/GlueballMassThree.lean`).
See [second-order `SU(3)` glueballs](../notes/su3_glueballs.md).

### `SU(3)`, `β < 0`: the minimum at rest and the computation of the spectrum at one momentum

The mass gap is attained at `k = 0` and only there. The least energy at momentum `k` has the
isotropic quadratic coefficient `(2 − 2/d)(11/612) β²/a + O(|β|³/a²)`. At a momentum whose
coordinates have `n` distinct cosines, the exact eigenvalues of `M(k)` with multiplicity can be
recovered from a matrix of order at most `9n²`, given the entries of a symmetric representative.
These entries are not computed. The second-order characteristic polynomial takes work linear in `d`
for each evaluation. For couplings that vary in space, the second-order matrix on the torus is
applied to a vector with four updates and four reads of incidence records per face. Multiplicities
refer to the matrix `M(k)`, not to the infinite-volume Hamiltonian.

Lean: `LGT.YangMills.exists_glueball_mass_at_rest_three` (`Examples/GlueballMassThree.lean`),
`LGT.YangMills.exists_glueball_quadratic_three` (`Examples/GlueballQuadraticThree.lean`),
`LGT.YangMills.IsGlueballEdgeThree.tables` (`Examples/GlueballCosinesThree.lean`),
`LGT.YangMills.MagneticThree.applyKernel_eq_mulVec` (`Models/YangMills/IncidenceThree.lean`).
See [formulas and algorithms](../notes/su3_glueballs.md).

### `SU(N)`, `N ≥ 3`: mass formula and minimum at rest

Let `d ≥ 2` and let `β ≠ 0` be real and uniform, with `β < 0` if `N = 3`. The least eigenvalue
`E(k)` of `M(k)` has its minimum at `k = 0` and only there, where it equals the mass gap `m`. Also
`E(k) − m` lies between two positive multiples of `(β²/a) Σ_μ (1 − cos k_μ)`, and near `k = 0` the
eigenvalue is simple. The masses `m_L` of the tori converge to `m`, and both satisfy the
second-order formula (`m₃(d)` for `N = 3`, `4aC_F + c_{N,d} β²/a` for `N ≥ 4`) up to `B|β|³/a²` with
one `B`. There is no normalizable eigenvector of energy `m`, see
[the continuous lower edge](#sun-n--3-packets-eigenvalues-and-the-continuous-lower-edge).

Lean: `LGT.YangMills.exists_oriented_mass_at_rest`, `LGT.YangMills.exists_glueball_mass` (`N ≥ 4`)
(`Examples/GlueballMassOriented.lean`), `LGT.HasQuadraticMinimum`
(`Reduction/BlochQuadraticMinimum.lean`),
`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_rest_bounds_of_sign`
(`Models/YangMills/GlueballRestLimit.lean`).

### Analyticity and curvature at a quadratic minimum

Let `M(k)` be a holomorphic matrix whose least eigenvalue `E(k)` for real `k` has a quadratic
minimum at `k = 0` in the sense of the previous entry. Then `E` continues holomorphically near `0`,
it is real analytic along every line through `0`, and every second directional derivative at `0` is
positive, with explicit bounds from both sides.

Lean: `LGT.HasQuadraticMinimum.exists_holomorphic`, `LGT.HasQuadraticMinimum.analyticAt_line`,
`LGT.HasQuadraticMinimum.curvature`, `LGT.HasQuadraticMinimum.curvature_pos`
(`Reduction/BlochCurvature.lean`).

### The density of states at the lower edge

Keep the setting of the mass formula, `N ≥ 3`. Write `ν` for the density of states of the band
(`LGT.blochEnergyMeasure`), the sum over the ordered eigenvalues of `M(k)` of the images of Lebesgue
measure on a period cube of volume `(2π)^d`. Below `E(π,…,π)`, `ν` is absolutely continuous, and
`ν((−∞, m + r²])/r^d` tends to a positive constant, the volume of the ellipsoid of the curvature of
`E`, as `r → 0⁺`. This constant is also obtained from the finite tori:

* from the counts `(2π/L)^d #{j : E_L(j) − E_L(0) ≤ m + r²}`, by `L → ∞` and then `r → 0⁺`;
* from windows that shrink with the volume, `r_L → 0⁺` and `L r_L → ∞`.

At the scale `(2π/L)²` the energies above `m_L` converge to the values `Q(z) = (1/2) ∂_z² E(0)`,
`z ∈ ℤ^d`, including the heat trace and the exact counts below thresholds that avoid these values.
The dispersion on the tori, rescaled, converges to the curvature of `E`, for momenta down to the
first nonzero momentum of the torus.

Lean: `LGT.YangMills.exists_glueball_edge` (`Examples/GlueballEdge.lean`),
`LGT.YangMills.exists_glueball_edge_count` (`Examples/GlueballEdgeCount.lean`),
`LGT.YangMills.exists_glueball_curvature` (`Examples/GlueballCurvature.lean`),
`LGT.YangMills.exists_glueball_scaling_limits` (`Examples/GlueballWindowLimit.lean`). For `SU(3)`:
`LGT.YangMills.exists_glueball_edge_three` (`Examples/GlueballEdgeThree.lean`),
`LGT.YangMills.exists_glueball_edge_count_three` (`Examples/GlueballEdgeCountThree.lean`),
`LGT.YangMills.exists_glueball_curvature_three` (`Examples/GlueballCurvatureThree.lean`),
`LGT.YangMills.exists_glueball_scaling_limits_three`,
`LGT.YangMills.exists_glueball_window_limit_three` (`Examples/GlueballWindowLimitThree.lean`).
Without gauge theory: `LGT.HasQuadraticMinimum.tendsto_blochEnergyMeasure_edge`
(`Reduction/BlochEdgeMeasure.lean`), `LGT.IsLocalEnergyLimit` (`Reduction/BlochWindowLimit.lean`),
`LGT.IsLatticeEnergyLimit.heat`, `LGT.IsLatticeEnergyLimit.count_of_radius`
(`Reduction/LatticeEnergyLimit.lean`).

### `SU(N)`, `N ≥ 3`: the glueball moves, at either sign of the coupling

Here and in the next two entries `d ≥ 2` and `β ≠ 0` is real and uniform, of either sign, also for
`N = 3`. Put `o_N = 1/(4C_F(2N²−1))`, the second-order amplitude for the exchange of two squares
with opposite traversals of their common link. Then

`Re Tr M(k) − Re Tr M(0) = (4(d−1) o_N β²/a + O(|β|³/a²)) Σ_μ (1 − cos k_μ)`,

on every torus (with `ε_L` in place of `M`) and in infinite volume. On the tori there are
eigenstates at rest and at a nonzero momentum whose energies differ by an amount bounded below
uniformly in `L`.

Lean: `LGT.YangMills.exists_glueball_motion`,
`LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_glueball_pair` (`Examples/GlueballMotion.lean`),
`LGT.YangMills.exists_glueball_motion_infinite` (`Examples/GlueballMotionInfinite.lean`),
`LGT.YangMills.parallelExchange`, `LGT.YangMills.oppositeExchange`
(`Models/YangMills/SquareExchange.lean`).

### `SU(N)`, `N ≥ 3`: band width, speeds and level counts

* The spectrum strictly between `0` and `a(4C_F + κ/2)` is a union of `d(d−1)` compact intervals,
  which may overlap. At least one has length at least `4 o_N β²/a = β²/(a C_F (2N²−1))`.
* The ordered eigenvalues of `M(k)` are Lipschitz in `k` with a constant of order `β²/a`, also
  across crossings. For every direction `v` with `max_μ |v_μ| = 1` at least one of them has a
  derivative along `v` larger than `(o_N/d)(β²/a)/π` on a subset of a line of momenta in this
  direction, whose length is bounded below.
* On every torus there is an energy `e₀` of the band at rest such that, with constants `V, v > 0`,
  every window of width `w ≥ 4πV(β²/a)/L` inside `[e₀ + o_N β²/a, e₀ + 3 o_N β²/a]` contains at
  least `v L^d w a/β²` eigenstates with distinct momenta.

Lean: `LGT.YangMills.exists_glueball_intervals` (`Examples/GlueballIntervals.lean`),
`LGT.YangMills.exists_glueball_speeds` (`Examples/GlueballSlopes.lean`),
`LGT.YangMills.exists_glueball_windows` (`Examples/GlueballWindows.lean`).

### `SU(N)`, `N ≥ 3`: the density of states of the whole band

A *flat energy* is an energy that is an eigenvalue of `M(k)` for every `k`. There are finitely many.

* The density of states `ν` is the weak limit of the energies of the tori, each with weight
  `(2π/L)^d`.
* `ν` has the null sets of Lebesgue measure on the band plus atoms at the flat energies. An atom has
  the weight `(2π)^d` times the least multiplicity over all momenta. There is no singular continuous
  part.
* At least one ordered eigenvalue contributes at least a fixed multiple, in units of `β²/a`, of
  Lebesgue measure on an interval of length `2 o_N β²/a`.
* `limsup_{t→∞} |∫ e^{itE} dν(E)| = n_f (2π)^d` with an integer `n_f < d(d−1)`, and the integral
  tends to zero if and only if there is no flat energy. On every finite torus the corresponding
  upper limit is the initial value `d(d−1)(2π)^d`, so the convergence for `L → ∞` is not uniform in
  `t > 0`.

Lean: `LGT.blochEnergyMeasure`,
`LGT.IsOrderedBlochSpectrum.blochEnergyMeasure_absolutelyContinuous`,
`LGT.IsOrderedBlochSpectrum.blochEnergyMeasure_singleton` (`Reduction/BlochAtoms.lean`),
`LGT.flatEnergies` (`Reduction/BlochContinuousPart.lean`),
`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.isEnergyMeasureLimit`
(`Models/YangMills/GlueballMeasureLimit.lean`), `LGT.IsEnergyMeasureLimit.count`
(`Reduction/BlochMeasureLimit.lean`), `LGT.YangMills.exists_glueball_density`
(`Examples/GlueballDensity.lean`), `LGT.YangMills.exists_glueball_measure_class`
(`Examples/GlueballMeasureClass.lean`), `LGT.YangMills.exists_glueball_return`
(`Examples/GlueballReturn.lean`), `LGT.IsOrderedBlochSpectrum.tendsto_charFun_sub_flat`
(`Reduction/BlochReturn.lean`), `LGT.YangMills.exists_glueball_recurrence`
(`Examples/GlueballRecurrence.lean`).

## States of one glueball in infinite volume

The conventions are those of the two previous sections. A *packet* is a normalized vector of the
one-glueball space, and its *energy law* is the probability distribution of its energy. Proofs and
scope are in [one-glueball space and transport](../notes/glueball_completeness.md). Compare
Yarotsky, arXiv:math-ph/0411042, Theorem 4, and Cedzich et al., arXiv:2408.02108, Proposition 2.2.

### The complete one-glueball space

For `SU(N)`, `N ≥ 2`, the projections of the plaquette vectors form a Riesz basis of the spectral
subspace of the isolated band. The joint multiplicity of the translations at almost every momentum
is one for each pair of directions for `SU(2)` and two for `N ≥ 3`. A unitary Fourier transform
turns the Hamiltonian into multiplication by a Hermitian matrix that is similar to `M(k)` for almost
every `k`. For `SU(2)` in `d = 2` this is multiplication by the function `F(k)`.

Lean: `LGT.YangMills.exists_complete_glueball_band_specialUnitary`,
`LGT.YangMills.exists_scalar_glueball_band` (`Examples/GlueballCompleteness.lean`).

### `SU(N)`, `N ≥ 3`: packets, eigenvalues and the continuous lower edge

Let `d ≥ 2` and let `β ≠ 0` be real and uniform.

* For either sign of `β` the energy laws of the packets are exactly the probability measures
  absolutely continuous with respect to `ν`. The eigenvalues of the Hamiltonian in
  `(0, a(4C_F + κ/2))` are exactly the flat energies. The upper limit of `|⟨ψ, e^{−itH}ψ⟩|` for
  `t → ∞` is the weight of the flat energies in the law of `ψ`. The sum of these upper limits over
  the packets of one cell is `n_f < d(d−1)`.
* Let `β < 0` if `N = 3`. In `[m, E(π,…,π))` there is no eigenvalue, every probability density on
  this interval is the energy law of a packet, and `⟨ψ, e^{−itH}ψ⟩ → 0` for every packet `ψ` with
  energies in it.

Not proved: absence of flat energies above `E(π,…,π)`.

Lean: `LGT.YangMills.exists_glueball_packet_laws` (`Examples/GlueballPackets.lean`),
`LGT.OneParticleBand.HasPacketLaws` (`Reduction/PacketLaws.lean`),
`LGT.YangMills.exists_glueball_continuous_edge` (`Examples/GlueballContinuousEdge.lean`),
`LGT.OneParticleBand.HasContinuousEdge` (`Reduction/PacketEdge.lean`).

### Orthogonal time translates and the dimension of an orbit (no gauge theory)

For a strongly continuous unitary group `U`, a vector `x` and `ε > 0`, let `dim(x, T, ε)` be the
least dimension of a subspace within `ε` of `U_t x` for all times `t` in an interval of length `T`.

* `dim(x, T, ε)/T` converges for `T → ∞` for every `x`. The limit does not increase under
  contractions that intertwine the two evolutions.
* If `x` has the energy law `μ`, a finite measure, the limit is `w(μ, ε²)/(2π)`, where `w(μ, η)` is
  the infimum of the lengths of the sets that leave less than `η` of the mass of `μ` outside.
* If `μ` is absolutely continuous off a null set `S`, the limit is zero if and only if `μ(Sᶜ) ≤ ε²`.
  If `S` is finite, one subspace of dimension at most `|S|` then works for all times.
* The translates `U_{2πn/w} x`, `n ∈ ℤ`, are orthonormal if and only if `μ` reduced modulo `w` is
  the normalized Haar measure of the circle. If `U_{nτ} x`, `n ∈ ℤ`, are orthonormal and `μ` is
  carried by a set `s` of finite length, then `τ|s| ≥ 2π`. For `s = [a, a + w]` and `τ = 2π/w` the
  law is uniform, and in this case the limit above is `(1 − ε²) w/(2π)` for `0 < ε < 1`.

Lean: `ManyBody.UnitaryFlow.tendsto_orbitRate`, `ManyBody.UnitaryFlow.orbitRate_le_of_contraction`
(`Net/OrbitSubadditivity.lean`), `ManyBody.UnitaryFlow.tendsto_orbitDimension_of_energyLaw`
(`Net/SpectralOrbitRate.lean`), `ManyBody.UnitaryFlow.energyWidth` (`Net/EnergyWidth.lean`),
`ManyBody.UnitaryFlow.tendsto_orbitDimension_zero_iff_of_restrict`,
`ManyBody.UnitaryFlow.fixed_span_of_tendsto_orbitDimension_zero` (`Net/AtomicOrbit.lean`),
`ManyBody.UnitaryFlow.orthonormal_samples_iff` (`Net/SamplingLaw.lean`),
`ManyBody.UnitaryFlow.time_mul_volume_of_orthonormal_samples`,
`ManyBody.UnitaryFlow.isIntervalPacket_iff_orthonormal_samples` (`Net/SamplingWidth.lean`),
`ManyBody.UnitaryFlow.IsIntervalPacket.tendsto_orbitDimension` (`Net/OrbitRate.lean`).

### `SU(N)`, `N ≥ 3`: glueball packets with orthonormal time translates

Let `d ≥ 2` and let `β ≠ 0` be real and uniform, with `β < 0` if `N = 3`. Every interval
`[s, s + w]` inside `[m, E(π,…,π)]` is the support of a uniform energy law of a packet. Its time
translates at the step `2π/w` are orthonormal, and the limit of the previous entry is
`(1 − ε²) w/(2π)` for `0 < ε < 1`. The length `E(π,…,π) − m` is at least a positive multiple of
`β²/a`.

Lean: `LGT.YangMills.exists_glueball_sampling` (`Examples/GlueballSampling.lean`),
`LGT.OneParticleBand.HasIntervalSamples` (`Reduction/PacketSampling.lean`).

### `SU(N)`, `N ≥ 3`: the orbits of cell packets and of plaquettes

Let `d ≥ 2` and let `β ≠ 0` be real and uniform, of either sign. Let `rate(x, ε)` be the limit of
`dim(x, T, ε)/T`.

* At least `d(d−1) − n_f ≥ 1` of the orthonormal packets of one cell have a positive rate for every
  `ε > 0` with `ε²(n_f + 1) < 1`.
* There is `ε₀ > 0`, independent of the coupling, such that the vector of every oriented plaquette,
  at any site, satisfies `2π rate(x, ε) ≥ (2 − (ε/ε₀)²) o_N β²/a` for all `ε > 0`, in the full
  Hilbert space of the vacuum. In particular the rate is at least `o_N β²/(2πa)` for `ε ≤ ε₀`. Not
  proved: an upper bound that matches.

The proof uses that the time correlations of a single plaquette in the vacuum do not depend on its
site, plane and orientation.

Lean: `LGT.YangMills.exists_glueball_cell_rates` (`Examples/GlueballOrbit.lean`),
`LGT.OneParticleBand.tendsto_orbitDimension_zero_iff` (`Reduction/PacketOrbit.lean`),
`LGT.YangMills.exists_glueball_plaquette_rates`, `LGT.YangMills.exists_glueball_probe_rate`
(`Examples/GlueballProbeRate.lean`), `LGT.YangMills.IsLinkBasis.plaquette_orbit_inner`
(`Models/YangMills/PlaquetteCovariance.lean`), `LGT.TendstoLocally.unitaryFlow`
(`Reduction/LimitDynamics.lean`), `LGT.OneParticleBand.probe_rate_of_common_inner`
(`Reduction/MeanProbe.lean`).

### `SU(2)`, `d = 2`: propagation of a glueball

Let `β ≠ 0` be real and uniform. The energy law of every packet is absolutely continuous, and there
is no eigenvalue in the energy window of the band. The position divided by the time converges in law
to the group velocity, and every strip of sublinear width, moving or not, loses all probability. For
a Wannier state the root mean square speed along an axis is `4√2 β²/(21a) + O(|β|³/a²)`. The speed
of its front is `8β²/(21a) + O(|β|³/a²)`, and beyond the front the probability decays exponentially
in time, for small excess speeds with upper and lower bounds on the rate of the same order `3/2` in
the excess speed. Positions refer to a covariant orthonormal basis of the band.

Lean: `LGT.YangMills.exists_propagating_glueball_band` (`Examples/GlueballPropagation.lean`).

## Mesons of heavy quarks

Setting of this section: `SU(N)`, `N ≥ 2`, with one species of staggered quarks of mass `m_q = ρa`,
`(N+1)/(4N) < ρ < (3/2) C_F`, on the torus with `d ≥ 1` and even `L ≥ 4`, untruncated, on the
gauge-invariant states at half filling, with `|β_p|, |t_e| ≤ θ ≤ x₀ a`. The constants `x₀`, `K`, `κ`
depend on `N`, `d`, `ρ` (and on `B` below) only and are not computed. Put `η = 2m_q + aC_F`. Mesons
as particles at strong coupling are known in the Euclidean formulation (Francisco Neto, Faria da
Veiga and O'Carroll), and leading values from strong-coupling series. The theorems are the bounds,
uniform in the volume. See [particle spectrum](../conjectures/particle_spectrum.md), section 11. Not
proved: light quarks, and the order that lifts the degeneracy of the flat bands.

### The first excited states are one meson for each link

Above a simple ground state there are exactly `d L^d` eigenvalues with `|E − E₀ − η| ≤ K θ²/a`, and
every other energy is at least `E₀ + η + κa`. The band has an orthonormal basis labelled by the
links, in which the matrix of `H` decays exponentially off the diagonal.

The general statement behind it is for `H = Σ_b h_b + Σ_X V_X` as in "All levels above one pattern".
Let `Σ_b h_b` have on a closed invariant subspace, above the pattern, a finite band of states of one
energy `e`, no other energy below `e + gJ` and none of its values near `e`, `J` the common gap of
the `h_b`. Let the `V_X` have no mean in the pattern and no matrix elements between the states of
the band, which are attached to sets of sites whose decay factors are summable. Then the band stays
isolated and moves by `O(s²)`, `s` the relative size of the `V_X`.

Lean: `LGT.YangMills.exists_meson_band` (`Examples/MesonBand.lean`),
`LGT.PatternGap.exists_band_of_first_order_eq_zero` (`Reduction/SilentBand.lean`, no gauge theory).

### To second order, `d − 1` of the `d` meson bands are flat

Let `|t_e| = θ` with any phases and `|β_p| ≤ B θ²/a`, which contains the Kogut–Susskind couplings.
Up to `K θ³/a²` the energies above `E₀` are

* `μ`, for `d − 1` states at each momentum `k`;
* `μ + (θ²/η) Σ_ν (2 + 2 cos k_ν)`, for one state at each momentum

(the momenta of the torus label the energies, also if the couplings are not translation invariant),
with `μ = η + θ²((2N + 4d − 4)/η − 2(N−1)/σ)`, `σ = 2m_q + a(N+1)(N−3)/(2N)`. For `d ≥ 2` the
lightest meson therefore has no definite momentum in this order. All energies of the band lie in
`[E₀ + μ, E₀ + μ + 4dθ²/η]` up to `K θ³/a²`, and they fill this interval up to
`K θ³/a² + 4πdθ²/(ηL)`. The band has a basis labelled by the links that is permuted, up to a phase,
by the translations that leave masses and couplings invariant.

Lean: `LGT.YangMills.exists_meson_flat_band` (`Examples/MesonFlatBand.lean`),
`LGT.YangMills.exists_meson_energies` (`Examples/MesonEnergies.lean`),
`LGT.YangMills.exists_covariant_meson_band` (`Examples/MesonTranslation.lean`).

### The vacuum and the meson energy of the infinite lattice

On `ℤ^d`, `d ≥ 1`, with couplings of size at most `θ ≤ x₀ a` that may depend on the place, the
ground states of all tori of even period converge, without a subsequence and with an exponentially
small error, to one state on the gauge-invariant local operators that conserve the number of quarks.
It is a ground state of the dynamics of the infinite lattice. In its Hilbert space the spectrum of
the energy is contained in

    {0} ∪ [η - Kθ²/a, η + Kθ²/a] ∪ [η + κa, ∞) ,

where `0` is a simple eigenvalue, the second part is not empty, and the three parts are separated.

Not proved: uniqueness among all ground states of the infinite lattice; that the second part
consists of the states of one particle; the splitting of the meson energies in infinite volume;
baryons. The constant `x₀` is far too small to be of practical use: for `SU(3)` and `d = 3` the
proof allows at most `θ/a ≤ 6 · 10^{-130}`.

Lean: `LGT.YangMills.exists_meson_limitState` (`Examples/MesonLimitState.lean`),
`LGT.YangMills.MatterSites.IsQuarkSector.existsUnique_limitState` (`Examples/QuarkLimitState.lean`),
`LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState.spectrum` (`Examples/QuarkBandSpectrum.lean`).

### The constant in the comparison of plaquette forms

On the torus of side `L ≥ 3` in dimension `D ≥ 3`, with any nonempty finite set of internal labels,
let `C` be the best constant that bounds, for all characters of the torus, the phase cost plus the
pairwise variation of a plaquette field by its nearest-plaquette form. Then `(D − 2)/4 ≤ C ≤ D/4`,
and `C/D → 1/4` as `D → ∞`, where `L` and the labels may vary with `D`.

Lean: `LGT.plaquetteComparisonConstants_bounds`, `LGT.tendsto_plaquetteComparisonConstants`
(`Gauge/Lattices/HypercubicComparisonRate.lean`)

Not proved: the exact value of `C` in finite dimension. Note:
[`su3_glueballs.md`](../notes/su3_glueballs.md#the-cost-of-comparing-plaquette-forms)
