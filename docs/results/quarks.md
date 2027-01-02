# Dynamical quarks: vacua, baryon density, string breaking and metastability

This page collects results on Hamiltonian lattice gauge theory with one species of fermions
(*quarks*) in the defining representation. Unless an entry says otherwise, the gauge group is
`SU(N)`, the lattice is the torus `(ℤ/L)^d` with vertex set `V`, and the Hamiltonian is

`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.) + Σ_v m_v n_v + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`, `a > 0`,

with `n_v ∈ {0, …, N}` the number of quarks at `v`, `e = (x, y)`, and `E_e²` the Casimir operator of
the link. Put `C_F = (N² − 1)/(2N)`. Then `σ = a C_F` is the energy of a link with flux in the
defining representation. *Untruncated* means that a link carries all of `L²(SU(N))`; all `SU(N)`
results here are untruncated. All states are gauge invariant, or lie in the sector of the static
charges that are named. *Staggered mass* `±M` means `m_v = M` and `m_v = −M` on the two sublattices,
`M > 0`, so that `L` is even on a torus. The state without quarks then has `N` fermions at every
vertex with mass `−M`. *Half filling* is the fermion number `n₀ = N|V|/2`. In the sections with a
staggered mass of any kind, *number of quarks* at a vertex can also mean the excitations above this
filling, and the entry says so. `E₀` is the lowest energy of the Hamiltonian in question. Time is
`s`, temperature is `T`. Numbers such as `x₀`, `C`, `K` exist, depend only on the quantities that
are named, never on `L` unless said, and are mostly not computed. *Uniform in the volume* means this
independence of `L`. All results are at fixed lattice spacing, and none is a statement about the
continuum limit. Module paths are relative to `LGTLean/`.

## Ground states of open chains at every coupling

### Uniqueness in every sector of fixed fermion number

On an open chain let `H = Σ_e κ_e E_e² + Σ_v m_v n_v + Σ_e (t_e ψ†_e U_e ψ_{e+1} + h.c.)` with any
real `κ_e`, `m_v` and any complex `t_e ≠ 0`, for `SU(N)`, `N ≥ 1`. In every nonzero sector with a
given number of fermions the lowest eigenvalue is simple, and there is a gap above it. The same
holds with static charges at the ends that do not hop, a defining and a conjugate one: the string
between them, with all its breakings, has a unique ground state. In the proof, chains of Young
diagrams give a basis in which the electric energy is diagonal and the hops have nonnegative
elements. For `SU(2)` the ground state also overlaps with every state of the flux basis.

The gap depends on the length and the couplings and is not bounded below, so this is no mass gap.

Lean: `LGT.FermionChain.exists_unique_groundState`,
`LGT.FermionChain.exists_unique_groundState_mul`,
`LGT.FermionChain.exists_unique_groundState_string` (`Examples/SUNChainGroundState.lean`); for
`SU(2)` `LGT.SU2OpenChain.exists_unique_groundState`,
`LGT.SU2OpenChain.exists_unique_groundState_even`,
`LGT.SU2OpenChain.exists_unique_groundState_string` (`Examples/SU2ChainGroundState.lean`).

Source: the basis for `SU(2)` is that of arXiv:1707.06434. Notes:
[`SU(N)`](../conjectures/sun_chain_ground_state.md),
[`SU(2)`](../conjectures/su2_chain_ground_state.md).

### Uniqueness of the vacuum of massless `SU(2)`

For `N = 2`, `m_v = 0`, real `κ_e`, complex `t_e ≠ 0` and an even number of sites, the lowest
eigenvalue among all gauge-invariant states, with any number of fermions, is simple with a gap. The
ground state has half filling. The gap depends on the length and is not bounded below.

Lean: `LGT.SU2OpenChain.exists_unique_vacuum` (`Examples/SU2ChainVacuum.lean`).

Note: [vacuum of the `SU(2)` chain](../conjectures/su2_chain_vacuum.md).

### The theorems on fermion chains behind these results

These statements contain no gauge field. Their subjects are:

- an orthonormal basis of chains of diagrams for the states of a chain of fermions with the colour
  charge of `k` full vertices, and its construction from the algebra of the hops:
  `LGT.ColourChain.exists_chainBasis` (`Reduction/ColourChainBasis.lean`),
  `LGT.StripPaths.exists_family` (`Reduction/StripRepresentation.lean`),
  `LGT.StripPaths.hopMatrix_commutator` (`Reduction/StripHops.lean`), `LGT.exists_isometry`
  (`Net/HopRepresentation.lean`);
- the chain of spin-1/2 fermions without total charge: nonnegative hops in the basis of paths,
  uniqueness in a sector, and uniqueness at half filling among all fermion numbers:
  `LGT.SpinHalfChain.hop_state` (`Reduction/SpinHalfChain.lean`),
  `LGT.SpinHalfChain.exists_unique_groundState` (`Reduction/SpinHalfChainGroundState.lean`),
  `LGT.SpinHalfChain.exists_unique_vacuum` (`Reduction/SpinHalfChainVacuum.lean`);
- uniqueness of the ground state in the span of an orthogonal family whose elements are connected by
  nonpositive matrix elements, up to phases: `LGT.exists_unique_groundState_of_family`
  (`Reduction/PositiveFamily.lean`).

## Fractional filling and gaps at every coupling

`N ≥ 2`. The couplings are invariant under a translation by one step in one direction. There is no
condition on the electric couplings and on the on-site energies. `Q` is the number of fermions, and
`Q/(NL)` the number of baryons in each layer orthogonal to the direction.

### A bound on the gap on a ring

Let the lattice have a periodic direction of length `L`, with `A` links along it in each step and no
plaquette that winds around it, `|t_e| ≤ t₀` on these links, and let `NL` not divide `Q`. Then a
ground state with `Q` fermions and the gap `γ` has `γ ≤ 4π² t₀ A/(NL)`. For massless quarks with a
real amplitude `t` on a ring of even length, every ground state with a gap `γ` above it among all
gauge-invariant states has `γ ≤ 4π² |t|/(NL)`, without a condition on `Q`.

The next level may be a second vacuum, as at strong coupling for `N ≥ 3`.

Lean: `LGT.YangMills.MatterSites.IsRingDirection.gap_le_of_not_dvd`
(`Models/YangMills/FillingGap.lean`), `LGT.YangMills.exists_gap_le_ring`
(`Examples/HalfFillingRing.lean`).

The method is the argument of Lieb, Schultz and Mattis with the center of `SU(N)`; see the
[note](../conjectures/filling_gap.md).

### A unique gapped ground state has an integer number of baryons per layer

On `(ℤ/L)^d`, `d ≥ 1`, let `|β_p|, |t_e| ≤ β₀`. For every `γ > 0` there is `L₀(N, d, β₀, γ)` such
that for `L ≥ L₀` a ground state with the gap `γ` has `NL ∣ Q`. More precisely
`|exp(2πi Q/(NL)) − 1| ≤ C L^d exp(−c L^{1/2})`. A bound of this kind holds on every lattice with a
periodic direction if each plaquette lies in two neighbouring layers and the number of sites of a
term and of terms at a site is bounded; the constants depend on this bound.

The gap is a hypothesis. The theorem does not decide between no gap and several vacua. At half
filling with even `L` and `d ≥ 2` the number per layer is an integer and the theorem says nothing.

Lean: `LGT.YangMills.IsLinkBasis.exists_dvd_of_gap_torus`,
`LGT.YangMills.IsLinkBasis.exists_norm_exp_filling_torus_le` (`Examples/FillingIndexTorus.lean`),
`LGT.YangMills.IsLinkBasis.exists_norm_exp_filling_sub_one_le` (`Examples/FillingIndex.lean`);
without gauge theory `LGT.ChargeEnds.exists_norm_exp_meanCharge_sub_one_le`
(`Reduction/RingFilling.lean`).

Note: [filling index](../conjectures/filling_index.md).

### The number of vacua is a multiple of the denominator of the filling

In the same setting let the states with `Q` fermions contain `q` orthonormal eigenvectors with
energies within `δ` of each other, and let all other states with `Q` fermions lie at least `γ > 2δ`
above the lowest. Then for `L ≥ L₀` the denominator of `Q/(NL)` divides `q`. Here `L₀` depends on
`N`, `d`, `β₀`, `q` and a positive lower bound of `γ − 2δ`. More precisely
`|exp(2πi qQ/(NL)) − 1| ≤ q! q² C L^d exp(−c L^{1/2})`. The vacua need not be distinguished by a
local observable, and the splitting `δ` need not be small.

The gap above the `q` states is a hypothesis. A gap that closes with `L`, or a number of vacua that
grows with `L`, is not excluded.

Lean: `LGT.YangMills.IsLinkBasis.exists_dvd_card_mul_of_gap_torus`,
`LGT.YangMills.IsLinkBasis.exists_norm_exp_card_mul_filling_torus_le`
(`Examples/FillingIndexTorus.lean`),
`LGT.YangMills.IsLinkBasis.exists_norm_exp_card_mul_filling_sub_one_le`
(`Examples/FillingIndex.lean`); without gauge theory
`LGT.ChargeEnds.exists_norm_exp_sum_meanCharge_sub_one_le` (`Reduction/RingVacua.lean`).

## Massless and light quarks at strong coupling, zero temperature

`N ≥ 3`, real hopping amplitudes with `|t_e| = θ`, real plaquette coefficients with `|β_p| ≤ Kθ`,
`K ≥ 1`, `0 < θ ≤ x₀ a`, even `L`. Put `j = θ²/σ`. The *staggered density* is
`ρ_v = ±(2n_v/N − 1) ∈ [−1, 1]`, with the sign `+` on the even vertices. The case `N = 2` is
excluded, because there the second order in the hopping contains the hop of a baryon
(`LGT.GaugeSystem.corner_hopTerm_mul_hopTerm_two`, `Examples/SU2SecondOrder.lean`).

### Two vacua and a gap for massless quarks

Let `d ≥ 1`, `m_v = 0` and `0 < ε < 1`. There are `x₀ > 0` and `L₀`, dependent on `N, d, K, ε` only,
such that for `L ≥ L₀` there are two eigenvectors with energies within `6(d+1) L^d exp(−L^d/2) j` of
each other, and all states orthogonal to them have energies at least `(1−ε) 2dN j` above the lower
one. In their span the mean of `E_e²` is at most `ε` on every link. The span has one orthonormal
basis `φ_A`, `φ_B` that works for all vertices: the mean of `n_v/N` in `φ_A` is at least `1−ε` at
the even vertices and at most `ε` at the odd ones, conversely in `φ_B`, and the matrix elements
between the two are at most `ε`.

The same holds, with the gap `(1−ε) wN j` and the splitting `6(|E| + |V|) exp(−|V|/2) j`, on every
connected lattice with at least `n₀` vertices that is *two-coloured* in the following sense, `x₀`
and `n₀` dependent on `N, K, ε` and on the numbers `k, k', q, w`:

- each link joins two vertices of different colours, and `|E| + |V| = q|V|`;
- a plaquette has four different links, and no two plaquettes have the same links;
- a plaquette or hopping term acts on at most `k` links and vertices, and at most `k'` of these
  terms act on a given one;
- in every filling of the vertices with `0` or `N` fermions other than the two alternating ones, at
  least `w ≥ 1` links have two empty or two full ends. On the torus `w = 2d`.

Lean: `LGT.YangMills.exists_hasTwoVacua_torus`; on two-coloured lattices
`LGT.YangMills.IsQuarkLinkBasis.exists_hasTwoVacua_specialUnitary`
(`Examples/MasslessVacuaTorus.lean`). That the hypotheses of the general theorems hold for `SU(N)`:
`LGT.YangMills.exists_quarkModel_specialUnitary` (`Examples/MasslessVacuaTorus.lean`).

Note: [massless quarks](../conjectures/massless_quarks_gap.md).

### Area law for the entropy

On the `L × L` torus, `L` even and large, in every normalized state of the span of the two vacua the
entropy of the fermions and links of any `a' × b'` rectangle is at most `C(a' + b')`, with `C`
independent of `L`. The same holds for the low states with a small staggered mass `0 < m ≤ x₀θ`,
with `C` independent of `m` too.

Lean: `LGT.YangMills.IsQuarkLinkBasis.exists_areaLaw_massless_squareTorus`
(`Examples/MasslessVacuaSquare.lean`),
`LGT.YangMills.IsQuarkLinkBasis.exists_areaLaw_mass_squareTorus`
(`Examples/MassiveQuarkAreaLaw.lean`).

### Two different states of the infinite lattice

Let `0 < ε < 1/2` and take couplings on `ℤ^d`. There are even sizes `L_k → ∞` such that the
expectation values in `φ_A` and in `φ_B` converge for every element of the C*-algebra generated by
the bounded operators on finitely many links and vertices. The two limits are states in which the
mean of `n_v/N` is at least `1−ε` on one sublattice and at most `ε` on the other.

Not proved: convergence without a subsequence, that the limits are ground states of the dynamics on
`ℤ^d`, and a gap above them.

Lean: `LGT.YangMills.exists_limits_massless_torus` (`Examples/MasslessVacuaInfinite.lean`); the
compactness argument is `LGT.FluxTail.IsTightConfig.exists_tendsto_vectorState`
(`Reduction/ConfigLimitState.lean`).

### One vacuum for a small staggered mass

Add the staggered mass `m n_v` on one sublattice and `m(N − n_v)` on the other, `0 < m ≤ x₀θ`, with
`x₀`, `L₀` independent of `m`, and let `L ≥ L₀`.

- If `12(d+1) exp(−L^d/2) j ≤ ε m N`, there is one ground state, with a gap of at least
  `(1−ε) min(2dN j, m N L^d)`.
- If `m N L^d ≤ (1−ε) 2dN j`, there are two eigenvectors with energies within
  `(1+ε) m N L^d + 6(d+1) L^d exp(−L^d/2) j`, and all other energies are at least `(1−ε) 2dN j`
  above the lowest.

At least one of the two conditions holds. For fixed `m` and a large torus the gap is at least
`(1−ε) 2dN j`, so it does not close with `m`.

On the two-coloured lattices of the first entry the two statements hold with `w` in place of `2d`,
`|V|` in place of `L^d` and `q` in place of `d + 1`.

Lean: `LGT.YangMills.exists_lowStates_torus_mass`; on two-coloured lattices
`LGT.YangMills.IsQuarkLinkBasis.exists_lowStates_specialUnitary_mass`
(`Examples/MassiveVacuumTorus.lean`).

Note: [two patterns with a mass](../conjectures/two_pattern_gap_with_mass.md).

### A first-order transition at zero mass

Let the mass term be `m Σ_v χ_v (n_v − N/2)`, `χ_v = ±1`, `0 < |m| ≤ x₀θ`, `0 < ε < 1`. For fixed
couplings and every large even `L` there is one ground state, with a gap of at least
`(1−ε) 2dN j`. Its staggered density is at least `1−ε` at every vertex for `m > 0` and at most
`−(1−ε)` for `m < 0`. The ground energy satisfies `E(m) ≤ E(0) − (1−ε)|m| N L^d/2 + δ` for every
`δ > 0` and large `L`.

As `ε` does not depend on `m`, limit points of the density for `L → ∞` jump by at least `2(1−ε)` at
`m = 0`. Not proved: the existence of the limit `L → ∞`. The size from which the bounds hold grows
as `m → 0`.

Lean: `LGT.YangMills.exists_firstOrderTransition_torus`; with explicit errors in `L`
`LGT.YangMills.exists_staggeredDensity_torus` (`Examples/StaggeredTransition.lean`).

### The general theorem on a gap above several patterns

This statement contains no gauge theory. Let `H = Σ_b h_b + Σ_X V_X` on finitely many sites, with
functions `h_b ≥ 0` of the configuration with values in `{0} ∪ [J, ∞)`, bounded or not, and
self-adjoint local terms `V_X` that are small relative to the energy in their region and decay with
its size. Assume that the operators in the class of the `V_X` on fewer than `n₀` sites neither
distinguish nor connect the common zeros of the `h_b`, the *patterns*. Let `γ₀` be the gap of
`Σ_b h_b`, `a₁` the strength of the `V_X`, and `η = 3J |sites| exp(−κ₀n₀/2)`. Then `H` is unitarily
equivalent to an operator that is a constant `E` up to `η` on the functions on the patterns and at
least `E + (1 − C a₁)γ₀ − η` on the complement. If `2η < (1 − C a₁)γ₀` and the energies tend to
infinity, there are exactly as many low eigenvectors as patterns, with energies within `2η`.

A second version treats a vacuum `a` and a false vacuum `q`, with constants that do not depend on
the small difference `μ > 0` of their energies per site. It assumes, for a class of sets such as the
connected ones and for a smaller class of *small* sets `X`, and with a fixed `0 < ϑ ≤ 1`:

- the energy of `q` in a set `X` of the class is at least `ϑμ|X|`, and without weights of the `h_b`
  at most `J` if `X` is small; if the energies of a configuration in `X` are not those of `a`, nor,
  for small `X`, those of `q`, they add up to at least `ϑJ`, and differ from those of `q` by at
  least `J` if `X` is small;
- the local operators are constant on `a` and on `q`, do not connect them on small sets with fewer
  than `n₀` sites, and from `q` reach only configurations with a comparable change of the energy;
- a unitary symmetry exchanges `a` and `q` on small sets, changes the energy there by at most `μ|X|`
  and the `V_X` by a fraction `μ/J` of their bounds;
- finitely many configurations have energies of at most `m`, and the functions that vanish on them
  have energies of at least `Δ₀`, with `(1 + C a₁) m + 2η < (1 − C a₁) Δ₀`.

Then there are as many low levels as these configurations, in an interval of the length
`(1 + C a₁) m + 2η`, and all other energies are at least `(1 − C a₁) Δ₀` above its lower end.

Lean: `LGT.PatternGap.exists_gap` (`Reduction/PatternGap.lean`),
`LGT.PatternGap.exists_isGappedGroundSpaceOn` (`Reduction/PatternVacua.lean`),
`LGT.PatternGap.exists_vacuum_isGappedGroundSpaceOn` (`Reduction/VacuumPairStates.lean`).

Note: [gap above two patterns](../conjectures/two_pattern_gap.md).

## Massless quarks at positive temperature

The setting and the notation are those of the previous section. The state is the Gibbs state on the
gauge-invariant states at the temperature `T`. A link is *bad* if its ends are not one empty and one
full vertex.

### Few bad links at low temperature

Let `N ≥ 3`, `d ≥ 1`. For all `ϑ ≥ 0` and `ε > 0` there are `x₀, y₀ > 0` and `L₀` such that for
`θ ≤ x₀ a`, even `L ≥ L₀` and `T ≤ j/y₀` the number `B` of bad links satisfies
`⟨exp(ϑB)⟩ ≤ exp(εL^d)`. An event on which there are at least `m` bad links has a probability of at
most `exp(−ϑm + εL^d)`. With constants for `ε` alone, the mean of `B` is at most `ε d L^d`.

Lean: `LGT.YangMills.IsQuarkLinkBasis.exists_exp_badLink_le_torus`,
`LGT.YangMills.IsLinkBasis.exists_tsum_exp_badLink_le` (`Examples/MasslessWalls.lean`),
`LGT.YangMills.IsQuarkLinkBasis.exists_sum_mean_badLink_le_torus`,
`LGT.YangMills.IsLinkBasis.exists_sum_mean_badLink_le` (`Examples/MasslessThermal.lean`). The second
theorem in each module is for the two-coloured lattices of the first entry on massless quarks,
without the condition on `w`, and for compact groups of matrices of determinant one with `c > 0`
whose link variable has the same first and second moments as for `SU(N)`, `N ≥ 3`, if a charge
conjugation commutes with all terms.

### Long-range order from reflection positivity

Let `N ≥ 3`, `d ≥ 2`, `4 ∣ L`. For every `δ > 0` there are `x₀, y₀ > 0` and `L₀` such that for
`θ ≤ x₀ a`, `L ≥ L₀` and `T ≤ j/y₀`: if the distribution of the numbers of fermions in the Gibbs
state is reflection positive, then `⟨ρ_v ρ_w⟩ ≥ 1 − δ` for all vertices `v`, `w`. Reflection
positivity is a hypothesis here; the next entry proves it for one choice of signs.

The proof uses a theorem on any reflection positive probability distribution of numbers in
`{0, …, N}` on the torus: if at least `(L/2)^d` links are bad with a probability of at most
`r^(2^{d+1} (L/2)^d)` and `16 exp(1) r ≤ 1`, then `⟨ρ_v ρ_w⟩ ≥ 1 − (256 exp(1) d + 4) r`.

Lean: `LGT.YangMills.IsQuarkLinkBasis.exists_staggered_order_of_reflectionPositive`
(`Examples/MasslessStaggeredOrder.lean`), `LGT.IsTorusReflectionPositive.staggered_order`
(`Net/TorusPeierls.lean`), with the chessboard estimate `ReflectionMaximum.chessboard_torus`
(`Net/ChessboardTorus.lean`) and the contour bound `LGT.sum_separated_le`
(`Net/PlaneContours.lean`).

### Long-range order for staggered antiperiodic hopping

Let `N ≥ 3`, `d ≥ 2`, `4 ∣ L`. Take the hopping amplitudes `θ(−1)^(x_1 + ⋯ + x_{μ−1})` in the
direction `μ` with antiperiodic boundary conditions in all directions, and one coefficient `β ≤ 0`,
`|β| ≤ Kθ`, for all plaquettes, which is the sign of the Wilson action. For every `δ > 0` there are
`x₀, y₀ > 0` and `L₀` such that `⟨ρ_v ρ_w⟩ ≥ 1 − δ` for all `v`, `w` if `θ ≤ x₀ a`, `L ≥ L₀` and
`T ≤ j/y₀`. For these signs the numbers of fermions are reflection positive at every temperature and
coupling, for every compact group of unitary matrices of determinant one.

Not covered: other signs and a mass.

Lean: `LGT.YangMills.IsQuarkLinkBasis.exists_staggered_order_of_nonpos`,
`LGT.YangMills.IsGaugeGibbs.isTorusReflectionPositive` (`Examples/TorusReflectionPositivity.lean`);
on a lattice with a reflection `LGT.YangMills.IsGaugeGibbs.nonneg_of_reflection`
(`Examples/ReflectedGibbs.lean`).

Source: the method is reflection positivity with fermions (arXiv:1305.1792). Note:
[order at positive temperature](../conjectures/chiral_order_temperature.md).

### A first-order transition in the mass at positive temperature

In the setting of the previous entry add a staggered mass `m ≠ 0`. For every `ε > 0` there are
`x₀, y₀ > 0`, independent of `m`, such that for `θ ≤ x₀ a`, `T ≤ j/y₀`, fixed `m` and all large `L`
the average of `ρ_v` over the torus is at least `1−ε` for `m > 0` and at most `−(1−ε)` for `m < 0`.
For other signs of the real couplings the same holds if the distribution of the numbers of fermions
at mass zero is reflection positive.

The step from order to a jump is a general theorem. Let `H = u + Σ_i T_i` with `u ≥ 0` and bounded
`T_i`, let `g` be a function with `|g| ≤ G` whose sign is changed by a unitary symmetry of `H`, and
let `T_i` change `g` by exactly `±δ_i`. Then the Gibbs states of `H − h g`, `h > 0`, satisfy
`⟨g⟩_h ≥ ⟨g²⟩_0/G − Σ_i ‖T_i‖ (1 − cos(πδ_i/(4G)))/h − T (log 2)/h`.

Lean: `LGT.YangMills.IsQuarkLinkBasis.exists_thermal_firstOrderTransition_of_nonpos`
(`Examples/TorusReflectionPositivity.lean`),
`LGT.YangMills.IsQuarkLinkBasis.exists_thermal_firstOrderTransition_of_reflectionPositive`,
`LGT.YangMills.le_sum_staggeredDensity_of_order` (`Examples/ThermalStaggeredTransition.lean`),
`LGT.IsThermalFamily.le_configMean_of_field` (`Reduction/ThermalFieldJump.lean`).

### Exponential decay of correlations at higher temperature

For every compact matrix group for which `E_e²` has a least nonzero eigenvalue `c > 0` on a link,
and every `d`, there are `ε₀, y₀ > 0` such that for hopping amplitudes and plaquette coefficients of
absolute value at most `θ` and `θ/ε₀ ≤ T ≤ a/y₀` the correlations of even operators decay
exponentially with the distance, uniformly in the volume, for arbitrary masses. (If the matrices do
not have determinant one, a vertex with a negative mass carries the inverse determinant as a
background charge.) For massless quarks and `SU(N)`, `N ≥ 2`, real couplings of any sign and even
`L`, the staggered density has the mean zero, and `|⟨ρ_v ρ_w⟩| ≤ C exp(−|v − w|)` for `v ≠ w`, with
`C` dependent on `N` only.

The window is not empty if `θ` is small against `a`. Nothing is said for `T` below `θ/ε₀` or above
`a/y₀`.

Lean: `LGT.YangMills.exists_staggered_correlation_le_torus`,
`LGT.YangMills.IsLinkBasis.exists_covariance_le_torus`,
`LGT.YangMills.IsLinkBasis.exists_covariance_le_torus_mass` (`Examples/ThermalDisorderTorus.lean`);
on a lattice with at most four links in a plaquette, with a bounded number of terms at a vertex and
masses `M_v ≥ 0` that vanish in a gauge-invariant state,
`LGT.YangMills.IsLinkBasis.norm_covariance_le` (`Examples/ThermalDisorder.lean`).

Source: the method is standard for finite-dimensional sites without a Gauss law (arXiv:1309.0816).
Note: [disorder at positive temperature](../conjectures/thermal_disorder.md).

### Order and disorder for the same couplings

Let `N ≥ 3`, `d ≥ 2`, `4 ∣ L`, with the staggered antiperiodic amplitudes of modulus `θ` and
`−Kθ ≤ β ≤ 0`. For every `K ≥ 1` and `δ > 0` there are `x₀, y₀, y₁, ε₀ > 0` and `L₀` such that for
`θ ≤ x₀ a` one has `j/y₀ < θ/ε₀ ≤ a/y₁`, the Gibbs state exists at every `T > 0`, and for all
`L ≥ L₀`

- `⟨ρ_v ρ_w⟩ ≥ 1 − δ` for all `v`, `w` if `T ≤ j/y₀`;
- `⟨ρ_v⟩ = 0` and `|⟨ρ_v ρ_w⟩| ≤ C exp(−|v − w|)` for `v ≠ w` if `θ/ε₀ ≤ T ≤ a/y₁`.

So the staggered long-range order is lost at a positive temperature. Nothing is proved between
`j/y₀` and `θ/ε₀`, neither that there is one transition nor its order.

Lean: `LGT.YangMills.IsQuarkLinkBasis.exists_thermal_transition_torus`; for other real couplings,
with reflection positivity as a hypothesis,
`LGT.YangMills.IsQuarkLinkBasis.exists_order_and_disorder_torus` (`Examples/ThermalPhases.lean`).

### No condensate of baryons in one and two dimensions

This holds at every coupling, every `T > 0` and for arbitrary masses, uniformly in `L`. Let
`|t_e| ≤ t₀` and `B†_v = ψ†_{v,1} ⋯ ψ†_{v,N}`. For `v ≠ w`

- `|⟨B†_v B_w⟩| ≤ exp(−N|v−w|/(4(8t₀/T + 1)))` for `d = 1`;
- `|⟨B†_v B_w⟩| ≤ (|v−w| + 1)^(−N/(4(32t₀/T + 1)))` for `d = 2`.

For `SU(2)`, massless quarks, real amplitudes and even `L`, the staggered density and the baryon
operators form a triplet, and for `v ≠ w`

- `|⟨ρ_v ρ_w⟩| ≤ 2 exp(−|v−w|/(16t₀/T + 2))` for `d = 1`;
- `|⟨ρ_v ρ_w⟩| ≤ 2 (|v−w| + 1)^(−1/(64t₀/T + 2))` for `d = 2`.

Nothing is proved at `T = 0`, for `d ≥ 3`, or on the staggered density for `N ≥ 3` in this way.

Lean: `LGT.YangMills.IsLinkBasis.norm_baryon_correlation_le_one`,
`LGT.YangMills.IsLinkBasis.norm_baryon_correlation_le_two` (`Examples/BaryonDecay.lean`),
`LGT.YangMills.IsLinkBasis.norm_mean_le_of_weightedNumber` (`Examples/ChargeDecay.lean`),
`LGT.YangMills.exists_abs_staggered_correlation_le_specialUnitary_two`
(`Examples/TwoColourDensity.lean`).

Source: the method of McBryan–Spencer and Koma–Tasaki (arXiv:cond-mat/9709068) carried over to a
gauge field; the triplet is known in the Euclidean formulation (arXiv:hep-lat/9902034). Note:
[charged order](../conjectures/charged_order_temperature.md).

## Quark matter at strong coupling

Staggered mass `±M`, `|β_p|, |t_e| ≤ θ`, `Δ = min(σ, M)`. The chemical potential is `μ`, `𝒩` is the
number of fermions, and `E(n)` is the lowest energy with `n` fermions. In this section *quarks* are
counted by `𝒩`, so half filling is `n₀ = N|V|/2` and the *filled lattice* has `2n₀`. All entries are
covered by the [note on the onset of quark matter](../conjectures/quark_matter_onset.md).

### The two gapped phases, to first order

Let `N ≥ 2`, `d ≥ 1`, `δ = 160 exp(1) N d θ`, `δ ≤ σ`, `δ < M`. The ground state of `H − μ𝒩` is
unique and gapped for `|μ| ≤ M − δ` and for `μ ≥ M + δ`. The number of quarks in it is exactly `n₀`
for `|μ| < M − δ` and exactly `2n₀` for `μ > M + δ`. Moreover `E(n) ≥ E(n₀) + (M − δ)|n − n₀|` for
every `n`, and `E(2n₀) ≤ E(n₀) + (M + δ)n₀`. In particular `B` baryons above half filling cost at
least `NB(M − δ)`.

Lean: `LGT.YangMills.hasGappedVacuum_chemicalPotential`,
`LGT.YangMills.hasGappedVacuum_chemicalPotential_filled`,
`LGT.YangMills.add_mul_abs_le_quarkEnergy`, `LGT.YangMills.quarkEnergy_filled_le`
(`Examples/BaryonOnset.lean`), `LGT.YangMills.quarkEnergy_half_lt`,
`LGT.YangMills.quarkEnergy_filled_lt`, `LGT.YangMills.mul_le_baryonEnergy_sub`
(`Examples/QuarkMatterDensity.lean`).

Source: earlier rigorous work on the dense side, for massless quarks on a Euclidean lattice:
arXiv:1304.4678, arXiv:1403.0664.

### The position of the onset to second order

Under the conditions of the previous entry let `N ≥ 3`, `|t_e| = τ` for all links, and
`μ₂ = M + 2dτ²/(2M + σ)`. Then `E(2n₀) = E(n₀) + n₀μ₂` and `E(n) ≥ E(n₀) + (n − n₀)μ₂` for every
`n`, both up to `Cθ³|V|`, uniformly in `L`, with `C` dependent on `N`, `d` and `Δ`. So at `μ < μ₂`
the density of added quarks is at most `Cθ³/(μ₂ − μ)` per vertex, and at `μ > μ₂` the missing
density is at most `Cθ³/(μ − μ₂)`.

Lean: `LGT.YangMills.abs_quarkEnergy_filled_sub_le_of_norm_eq`,
`LGT.YangMills.mul_sub_le_quarkEnergy_sub`, `LGT.YangMills.sub_le_of_isMin`,
`LGT.YangMills.sub_le_of_isMin_filled` (`Examples/BaryonOnsetSecondOrder.lean`).

### The density rises in `2d` steps

Let `N ≥ 3`, `d ≥ 1`, `4d ∣ L`, `|t_e| = τ ≤ θ`, `|β_p| ≤ θ` equal in each plane, `θ ≤ x₀Δ`. Put

`W = 2Nτ⁴/(2M + σ)³ + Nτ⁴/(σ(2M + σ)²)`,

the repulsion of two baryons with a common neighbour. There is `μ_c` with `|μ_c − μ₂| ≤ C₀θ⁴/Δ³`
and, with `x_k = μ_c + (2dW/N)k`, the following holds. For `x_{k−1} < μ < x_k`, `k = 0, …, 2d`,
where the lower end is `−(M − δ)` for `k = 0`, with `δ` as in the first entry of this section, and
the upper end is absent for `k = 2d`, the number of quarks is `n₀(1 + k/(2d))` up to `C₀θ⁵|V|/Δ⁴`
divided by the distance of `μ` to the nearer end.

The steps are visible if `θ⁵/Δ⁴` is small compared with `W`. Not proved: uniqueness, a gap or a
crystal at the intermediate densities for `d ≥ 2`, and any staircase for `N = 2`.

Lean: `LGT.YangMills.exists_quark_matter_phases` (`Examples/QuarkMatterPhases.lean`), which also
contains the two gapped phases.

### The vacuum up to the onset, and the mass of a baryon

In the setting of the previous entry let `0 < ε < 1`, and let also `θ⁵/Δ⁴ ≤ x₀W`, with `x₀`, `δ₀`,
`C₀` dependent on `N`, `d` and `ε`. Put `w = C₀θ⁵/Δ⁴`. Among all gauge-invariant states, with any
number of quarks:

- for `M − δ₀Δ ≤ μ ≤ μ_c − w` the ground state is unique, has exactly `n₀` quarks and a gap of at
  least `(1−ε)N(μ_c − μ)`;
- for `x_{2d−1} + w ≤ μ ≤ M + δ₀Δ` it is unique, has exactly `2n₀` quarks and a gap of at least
  `(1−ε)N(μ − x_{2d−1})`;
- `|E(n₀ + NB) − E(n₀) − NBμ_c| ≤ 2NBw` for all `B ≤ |V|/(4d)`, uniformly in `L`.

So a baryon has the mass `Nμ_c` up to `2Nw`. A binding energy of order `w` is not excluded.

Lean: `LGT.YangMills.exists_vacuum_up_to_onset` (`Examples/QuarkMatterVacuum.lean`).

## Crystals and walls of baryons on a ring

`N ≥ 3`, `d = 1`, a ring of even length `L`, staggered mass `±M`, `|t_e| = τ`, hopping amplitudes
invariant under the translation by two sites. `W` is as above, and there is one onset `μ_c`, a
function of `a, M, τ` and the group that does not depend on `L`. Put `h = N(μ − μ_c)`. The
conditions `τ ≤ x₀Δ` and `τ⁵/Δ⁴ ≤ x₀W` are assumed in all entries, with `x₀` dependent on `N` and on
the small numbers in the entry. Notes: [quark matter](../conjectures/quark_matter_onset.md).

### The onset does not depend on the length of the ring

The function `μ_c(a, M, τ)` is defined from the energy of one full vertex in the orders two to four
of the hopping, which is the same in all lattices that contain the neighbourhood of the vertex. It
satisfies `|μ_c − (M + 2τ²/(2M + σ))| ≤ C₀τ⁴/Δ³`.

Lean: `LGT.YangMills.quarkOnset`, `LGT.YangMills.abs_quarkOnset_sub_le`,
`LGT.YangMills.IsQuarkLinkBasis.exists_onset` (`Examples/QuarkMatterOnsetRing.lean`),
`LGT.YangMills.MatterSites.fillingEnergy_oneFilled_sub_map`
(`Examples/FreeVertexEmbedding.lean`).

### A crystal of baryons for `4 ∣ L`

Let `ε'W ≤ h ≤ (2−ε')W`, `τ⁵/Δ⁴ ≤ x₀ε'W`, `6L exp(−L/4) < 1−ε` and `D = min(h, 2W − h)`. Then
`H − μ𝒩` has exactly two eigenvalues, with multiplicity, below `E₀ + (1−ε)D`. Both lie in
`[E₀, E₀ + 6L exp(−L/4) D]`, and every number of quarks other than `3NL/4` costs at least `(1−ε)D`.

The two states carry an alternating order. Their span has an orthonormal basis which on every set
`S` of vertices agrees with the two fillings in which every second vertex of positive mass carries a
baryon, up to `2ε|S| + 24L exp(−L/4)/(1−ε)`, whatever the distances in `S`.

The order is stated for wave functions on configurations, not for the closed operator, and that
theorem gives its own `μ_c` for every `L`. Not proved: anything on the limit states for `L → ∞`.

Lean: `LGT.YangMills.exists_crystal_spectrum` (`Examples/QuarkMatterCrystalSpectrum.lean`),
`LGT.YangMills.IsQuarkLinkBasis.exists_crystal`,
`LGT.YangMills.IsCrystalBasis.norm_inner_product_sub_le` (`Examples/QuarkMatterCrystal.lean`).

### Half a baryon for `L ≡ 2` modulo 4

Let `0 < ε < 1`, `ε' > 0`, `L > 4` and `8L exp(−L/4) ≤ εε'`. The number of quarks in the ground
state of `H − μ𝒩` is

- `3NL/4` if `4 ∣ L` and `ε'W ≤ h ≤ (2−ε')W`; other numbers cost at least `(1−ε) min(h, 2W − h)`;
- `3NL/4 − N/2` if `L ≡ 2` and `ε'W ≤ h ≤ (1−ε')W`; other numbers cost at least
  `(1−ε) min(h, W − h)`;
- `3NL/4 + N/2` if `L ≡ 2` and `(1+ε')W ≤ h ≤ (2−ε')W`; other numbers cost at least
  `(1−ε) min(h − W, 2W − h)`.

For `L ≡ 2` the alternating filling does not close, and there is at least one wall, at one of `L/2`
places.

Lean: `LGT.YangMills.exists_half_baryon` (`Examples/QuarkMatterHalfBaryon.lean`); bounds for all
rings `LGT.YangMills.MatterSites.exists_wall_bounds` (`Examples/FreeVertexWallEnergies.lean`);
without gauge theory `LGT.PatternGap.IsLocallyBalanced.hasSplitting`
(`Reduction/LocalPatterns.lean`).

### A band of `L/2` states, one for each position of the wall

Under the conditions of the previous entry, for `L ≡ 2` modulo 4, `ε < 1/2` and `h` in one of the
last two windows, let `D` be `min(h, W − h)` or `min(h − W, 2W − h)`. Then `H − μ𝒩` has exactly
`L/2` eigenvalues, with multiplicity, below `E₀ + (1−ε)D`, and all of them lie in `[E₀, E₀ + εD]`.
The gap above the band does not depend on `L`. The motion of a wall inside the band is open.

Lean: `LGT.YangMills.exists_wall_spectrum` (`Examples/QuarkMatterWallBand.lean`).

### Local charge of a wall

In the setting of the band, with `0 < ε < 1/2` and `0 < ε' ≤ 1/2`, there is one orthonormal basis
`φ_i` of the band, labelled by the positions of the wall, such that for every set `S` of vertices
and every real function of the quark numbers on `S` bounded by one, the compression to the band
differs in operator norm by at most `ε²|S|/2 + 3ε` from the diagonal matrix of its values in the
ideal fillings, uniformly in `L`. For a normalized state `Σ_i z_i φ_i` the excess baryon number in
the cell `i` is `±|z_i|²/2` up to `3ε²/2 + 3ε`, with the same bound for off-diagonal matrix
elements.

The basis is one of wave functions in the site representation, and it need not diagonalize the
Hamiltonian.

Lean: `LGT.YangMills.exists_resolved_wall` (`Examples/QuarkWall/WallLaw.lean`),
`LGT.YangMills.MatterSites.IsNumberProfile.cell`,
`LGT.YangMills.MatterSites.IsNumberProfile.cell_matrix` (`Examples/QuarkWall/WallDensity.lean`).
Without gauge theory: `LGT.BandComparison.exists_polar` (`Reduction/PolarBand.lean`),
`LGT.PatternGap.IsTransform.exists_diagonal_basis` (`Reduction/LevelFrame.lean`).

Note: [local charge of a wall](../conjectures/quark_matter_onset.md#local-charge-of-a-wall).

### Detecting a wall from few sites

The quark numbers at the two ends of an arc test whether the wall lies on the arc, with an error of
at most `ε²/2 + 3ε/2` for arcs of every length. If this number is below one half, `⌊L/4⌋ + 1` is the
least number of fixed sites that suffices to test each position separately, with an event in the
numbers at two of the sites and an error below one half.

Lean: `LGT.YangMills.MatterSites.IsWallShape.arc_le_ring` (`Examples/QuarkWall/RingArc.lean`),
`LGT.YangMills.MatterSites.IsWallShape.readout_cost_ring` (`Examples/QuarkWall/RingReadout.lean`),
`LGT.YangMills.MatterSites.IsWallShape.readout_iff` (`Examples/QuarkWall/WallReadout.lean`).

### Crossing of the two wall sectors

Let `L ≡ 2` modulo 4, `L > 4`, `0 < ε < 1/32`, `8L exp(−L/4) ≤ ε/2`, and write `h = (1/2 + u)W`,
`0 ≤ u ≤ 1`. The lowest energies of `H − μ𝒩` in the sectors with `3NL/4 − N/2` and `3NL/4 + N/2`
quarks differ by exactly `(u − c)W` with `|c − 1/2| ≤ ε`, so they cross once. All other numbers of
quarks cost at least `(1/4 − ε)W` more. For `|u − 1/2| ≤ 1/8` the `L` levels of the two bands
together are isolated, with a gap of at least `W/32`.

Not proved: the dispersion inside either band of `L/2` levels, and limits of infinite volume.

Lean: `LGT.YangMills.exists_wall_crossing_spectrum` (`Examples/QuarkWall/WallSpectrum.lean`),
`LGT.YangMills.HasWallPair.separation` (`Examples/QuarkWall/WallCrossing.lean`); without gauge
theory `LGT.FluxTail.IsGappedGroundSpaceOn.crossing` (`Reduction/AffineBands.lean`).

## String breaking in the static potential

### The potential is linear and then constant

Let `N ≥ 2`, `d ≥ 1`, staggered mass `±M`, `|β_p|, |t_e| ≤ θ`. Let `E(x, y)` be the lowest energy
with a static quark at `x` and a static antiquark at `y ≠ x`, at the distance `r`. For every `δ > 0`
there is `x₀(N, d, δ) > 0` such that for `θ ≤ x₀ min(σ, M)` and every `L`

`(1−δ) min(σr, 2M) ≤ E(x, y) − E₀ ≤ min(σr, 2M + 2σ + 16Ndθ)`.

So the energy rises with the slope `σ` until about `r = 2M/σ` and then stays near `2M`. With
explicit constants, `δ = 64 exp(1) Ndθ/min(σ, M)` works if `256 exp(1) Ndθ ≤ min(σ, M)`. The lower
bound holds for masses of any signs with `|m_v| ≥ M`. The upper bound `σr` holds at every coupling.

Not proved: the shape near `r = 2M/σ`, an upper bound `2M + C` for masses of one sign, and anything
on the time in which a string breaks.

Lean: `LGT.YangMills.exists_quark_string_breaking`, `LGT.YangMills.staticEnergy_staggered_mem_Icc`,
`LGT.YangMills.staticEnergy_staggered_regimes`, `LGT.YangMills.add_min_mul_le_staticEnergy`
(`Examples/QuarkStringBreaking.lean`), `LGT.YangMills.minMaxValue_pair_le_string`
(`Models/YangMills/StringEnergyMatter.lean`).

Note: [static string breaking](../conjectures/static_string_breaking.md).

## Resonant breaking of a string on an open chain

One flavour of staggered fermions on an open chain. The string has an odd number `k ≥ 3` of links
with the energy `σ` each, and the hopping amplitudes satisfy `0 < θ₀ ≤ |t_e| ≤ θ`. The *bare string*
has flux on these links and no quarks. The *broken string* has a quark at each end and no flux. Here
*quarks* are excitations above the filling of the staggered mass. *Amplitude* is the absolute value
of the overlap with the evolved bare string. The conditions on `θ` and the errors do not depend on
`k`.

### Breaking at resonance, for `SU(N)`

Let `N ≥ 2` and `Nθ ≤ σ/20`, with a static charge in the defining representation next to a full
site. There is a mass `M` with `|2M − kσ| ≤ 40N²θ²/σ` at which the broken string is reached with an
amplitude of at least `1 − 228N²θ²/σ²`, at a time of at most `πk/(θ₁ (θ₁/(5M))^(k−1))`,
`θ₁ = θ₀/√N`.

Away from the resonance the bare string stays for all times: if `0 < ω ≤ σ/4`, `|2M − kσ| ≥ ω` and
`2M ≥ (k − 1/4)σ`, its amplitude is at least `1 − 72N²θ²/(σω)` at every time. Only `|t_e| ≤ θ` is
needed here.

Not covered: smaller masses, and for `N ≥ 3` the other order of the staggered masses, for which
there is no broken string with two quarks.

Lean: `LGT.FermionChain.exists_string_breaking`, `LGT.FermionChain.string_survival_ge`,
`LGT.FermionChain.exists_isSchroedingerCurve` (`Examples/SUNStringBreaking.lean`); without gauge
theory `LGT.StripString.exists_breaking` (`Reduction/StripStringBreaking.lean`).

Note: [`SU(N)` string breaking](../conjectures/sun_string_breaking.md).

### Breaking at resonance, for `SU(2)` and for finite groups

- `SU(2)`, `σ = 3a/4`, `θ ≤ 3a/160`: `|2M − kσ| ≤ 640θ²/(3a)`, amplitude at least `1 − 1622θ²/a²`,
  time at most `πk/(θ₁ (θ₁/(5M))^(k−1))`, `θ₁ = θ₀/√2`. Away from the resonance, for
  `0 < ω ≤ 3a/16`, `|2M − kσ| ≥ ω` and `2M ≥ kσ − 3a/16`, the amplitude of the bare string is at
  least `1 − 384θ²/(aω)` for all times.
- A finite group with one colour of fermions in a nontrivial representation, where every nonzero
  flux has the energy `σ = a`, `θ ≤ a/20`: `|2M − ka| ≤ 40θ²/a`, amplitude at least `1 − 228θ²/a²`,
  time at most `πk/(θ₀ (θ₀/(5M))^(k−1))`. Away from the resonance, for `0 < ω ≤ a/4`,
  `|2M − ka| ≥ ω` and `2M ≥ (k − 1/4)a`, the amplitude of the bare string is at least
  `1 − 72θ²/(aω)` for all times.
- In the second case the breaking also takes a long time: for `M ≥ 240J`, `J = 2 exp(2)(a + 2θ)`,
  the probability of the broken string is at most a constant times `θ²/(aM)` for times exponentially
  long in `M/J`. This needs strings of some thousand links to apply at the resonance.

Lean: `LGT.SU2OpenChain.exists_string_breaking`, `LGT.SU2OpenChain.string_survival_ge`,
`LGT.SU2OpenChain.exists_isSchroedingerCurve` (`Examples/SU2StringBreaking.lean`),
`LGT.FiniteGroupFermion.exists_string_breaking`, `LGT.FiniteGroupFermion.string_survival_ge`,
`LGT.FiniteGroupFermion.overlap_sq_le` (`Examples/StringResonance.lean`). Without gauge theory:
`LGT.StringBreaking.IsModel.exists_breaking` (`Reduction/StringBreaking.lean`),
`LGT.PairChain.exists_breaking` (`Reduction/PairChain.lean`), `LGT.TwoLevel.exists_transition`
(`Reduction/TwoLevelResonance.lean`).

Notes: [`SU(2)`](../conjectures/su2_string_breaking.md),
[finite groups](../conjectures/string_resonance.md).

### Oscillation between the bare and the broken string

For `SU(N)` as above there are a mass `M` with `|2M − kσ| ≤ 40N²θ²/σ` and a frequency `Ω` such that
at every time `s` the probability of the broken string is `sin²(Ωs)` up to `288N²θ²/σ²`, and that of
the bare string is `cos²(Ωs)` up to twice this. The frequency satisfies

`θ₁ (θ₁/(5M))^(k−1)/(2k) ≤ Ω ≤ M (7Nθ/M)^k`,

so the time of the breaking is `(M/θ)^k` up to a factor `C^k` with `C` dependent on `N` and `θ/θ₀`.
For one colour and a finite group the same holds with `σ = a`, the errors `288θ²/a²` and `576θ²/a²`,
and `θ₀ (θ₀/(5M))^(k−1)/(2k) ≤ Ω ≤ M (7θ/M)^k`.

For every mass with `|2M − kσ| ≤ σ/4` the formula of Rabi holds for `SU(N)`, with the same errors:
the probability of the broken string is `Ω²/(Ω² + ω²/4) · sin²(√(Ω² + ω²/4) s)` with a detuning `ω`
that equals `2M − kσ` up to `108N²θ²/σ`.

The constants are not optimal.

Lean: `LGT.FermionChain.exists_string_oscillation`, `LGT.FermionChain.exists_string_rabi`
(`Examples/SUNStringOscillation.lean`), `LGT.FiniteGroupFermion.exists_string_oscillation`
(`Examples/StringOscillation.lean`). Without gauge theory:
`LGT.StringBreaking.IsModel.exists_oscillation`, `LGT.StringBreaking.IsModel.exists_rabi`
(`Reduction/StringOscillation.lean`), `LGT.PairChain.exists_oscillation`
(`Reduction/PairChainOscillation.lean`), `LGT.TwoLevel.splitting_le_of_supersolution`
(`Reduction/TwoLevelSupersolution.lean`).

Note: [oscillation of the string](../conjectures/sun_string_oscillation.md).

## Heavy quarks and a finite gauge group: slow creation of quarks

A finite gauge group with a unitary representation of dimension `N` on the colours and staggered
fermions of mass `M`. Here *quarks* are again excitations above the filling of the staggered mass.
`J` is the strength of the terms at a vertex without the mass, `h` the strength of the hopping at a
vertex, `λ₁` a multiple of `J`, and `M ≥ λ₁`. `J` contains the bound of the electric energy of a
link, so these results say nothing for a compact group without a cutoff.

### Dressed states without quarks

On the torus in every dimension there is a unitary `Y` that commutes with all gauge transformations
and changes local operators on a set `S` by at most `(4πJ/M)|S|` relative to their norm. For every
state `ψ` without quarks, for example with a string of any length between two static charges, the
mean number of quarks at every vertex in the evolved state `Y*ψ` is at most

`N (4πJ/M + 8J|s| exp(−(ln 2)M/λ₁) P(v₀|s|))`

at every time `s`, with a polynomial `P`. The bound does not depend on `L`, on `ψ` or on the length
of the string. The initial state is `Y*ψ`, not `ψ`. That the broken string has a smaller energy is
not a part of the theorem.

Lean: `LGT.FiniteGroupFermion.exists_dressing_quarkNumber`
(`Models/FiniteGroupFermion/QuarkNumber.lean`); for any net of local algebras
`ManyBody.exists_dressing` (`Net/LocalSchriefferWolff/ChargelessStates.lean`).

### A quench from the bare string

On every finite lattice and from every state without quarks, the mean number of quarks per vertex is
at most `96π²N(h/M)² + 16(J/M)(1 + 3J|s|) exp(−(ln 2)M/λ₁)`. If `4πh ≤ M`, the electric and magnetic
energy together change per vertex by at most `(4π + 192π²N)h²/M + 32J(1 + 3J|s|) exp(−(ln 2)M/λ₁)`.

On an open chain where every nonzero flux has the energy `a`, start from a state without quarks and
with flux on every link, such as the bare string for `ℤ₂`. With `|t_e| ≤ t₀` and `M ≥ 240J`,
`J = 2 exp(2)(a + 2t₀N)`, the mean fraction of the links without flux is at most of the order
`t₀²/(aM)` for times exponentially long in `M/J`, uniformly in the length, with explicit constants.

These are averages over the lattice, not bounds for a single link. For groups with several electric
energies a loss of flux could be balanced by links with a higher flux.

Lean: `LGT.FiniteGroupFermion.IsQuenchCoupling.sum_excitationNumber_le`,
`LGT.FiniteGroupFermion.IsQuenchCoupling.norm_gaugeEnergy_sub_le`
(`Models/FiniteGroupFermion/StringQuench.lean`),
`LGT.FiniteGroupFermion.IsQuenchCoupling.sum_noFlux_le`,
`LGT.FiniteGroupFermion.sum_noFlux_chain_le` (`Examples/BareStringQuench.lean`). For any net of
local algebras: `ManyBody.IsHeavySystem.sum_number_le`,
`ManyBody.IsHeavySystem.norm_sum_commuting_sub_le`, `ManyBody.IsHeavySystem.sum_lowered_le`
(`Net/LocalSchriefferWolff/Quench.lean`).

Note: [quench from the bare string](../conjectures/bare_string_quench.md).

## Metastable strings, mesons and vacua for `SU(N)`

The initial states are vectors `Φ` close to the bare states for local observables, not the bare
states themselves: quenches from the bare states are not covered. All theorems are lower bounds on
lifetimes. None states that the state decays later, and the constants are not computed. *Quarks* are
excitations above the filling of the staggered mass `M`.

### A long-lived string on a chain

Let `N ≥ 2`, an open chain, `|t_e| ≤ θ`, `0 < θ ≤ x₀σ`, `M ≥ σ/4`, and static charges in the
defining representation and its conjugate at `x < y`. There is a unit vector `Φ` in the sector of
the charges such that for all times `s ≥ 0` the mean number of quarks at every vertex, and the
probability that a link has left the representation of the bare string, are at most
`K(θ/σ + θs(1 + θs) exp(−2M/(3σ)))`, with constants that depend on `N` only. For every lower bound
`E_*` of the energies of all states, the energy of `Φ` is at least `E_* + (y−x)(σ(1 − Kθ/σ) − 4Nθ)`.

There is also a state with the same static charges, screened by a hole and a fermion, whose energy
is lower than that of `Φ` by at least `(y−x)(σ − K₁θ) − 2M − 2σ − K₁θ`. So a long string is not the
lowest state.

Lean: `LGT.YangMills.exists_metastable_string` (`Examples/MetastableString.lean`),
`LGT.YangMills.exists_isLongLivedString_specialUnitary` (`Examples/StringLifetime.lean`). For
compact groups of matrices of determinant one in which every link with flux has an energy of at
least `σ = ac`, `c > 0`, and any nontrivial irreducible charge
`LGT.YangMills.MatterSites.exists_isLongLivedString` (`Examples/StringLifetime.lean`),
`LGT.YangMills.MatterSites.exists_dressed_string` (`Examples/StringDressing.lean`),
`LGT.YangMills.MatterSites.IsLongLivedString.le_energyForm` (`Examples/StringMetastable.lean`). On
any finite lattice, with plaquettes, `LGT.YangMills.MatterSites.exists_screened_family`
(`Examples/ScreenedCharges.lean`), `LGT.YangMills.MatterSites.le_energyForm_links`
(`Examples/LinkEnergyBound.lean`).

Note: [lifetime on a chain](../conjectures/string_lifetime_chain.md).

### A straight string in every dimension

Let `N ≥ 2`, `d ≥ 1`, the torus `(ℤ/L)^d`, `|t_e|, |β_p| ≤ θ`, `0 < θ ≤ x₀σ`, `M ≥ 0`, and static
charges at `x` and `x + ℓe_ν`, `0 < ℓ < L/2`. Put `X = exp(−c min(M/σ, σ/θ))`. There is a unit
vector `Φ`, close to the bare straight string, such that for all times `s ≥ 0` the mean number of
quarks at every vertex, and the probability that a link has left the representation of the straight
string, are at most `K(θ/σ + θs(1 + vθs)^d X)`. Gauge-invariant even observables on a fixed set
change by at most a constant times `θs(1 + vθs)^d X`. The constants do not depend on `ℓ` and `L`.

For even `L`, a staggered filling and `θ ≤ x₀M` there is a state with the same static charges whose
energy is lower by at least `ℓ(σ − K₁θ) − 2M − 2σ − K₁θ`. Static charges that do not lie on a line
parallel to an axis are not covered.

Lean: `LGT.YangMills.exists_metastable_string_torus` (`Examples/MetastableStringTorus.lean`),
`LGT.YangMills.exists_metastable_string_specialUnitary` (`Examples/StringLifetimeTorus.lean`); for
compact groups of matrices of determinant one with a central element that acts nontrivially in the
representation of least positive energy `LGT.YangMills.exists_isMetastableString`
(`Examples/StringLifetimeTorus.lean`); without gauge theory
`LGT.IsGappedReference.exists_metastable` (`Reduction/GappedReferenceDynamics.lean`).

Note: [lifetime of a string](../conjectures/string_lifetime.md).

### Long mesons on a chain are frozen

Let `N ≥ 2`, an open chain without static charges, `|t_e| ≤ θ`, `0 < θ ≤ x₀σ`, `M ≥ 0`, and a quark
and a hole at the distance `ℓ` with flux between them. Put `X = exp(−c min(M/σ, ℓ, σ/θ))`. There is
a gauge-invariant unit vector `Φ`, close to the bare meson, such that for all times `s ≥ 0` the
probability that a vertex has another number of quarks, or a link another representation, than in
the bare meson is at most `K(θ/σ + θs(1 + vθs)X)`. Gauge-invariant local observables that conserve
the fermion number change by at most a constant times `θs(1 + vθs)X`. The constants do not depend on
`ℓ` and `L`. That the energy of the meson is not a local minimum is a remark that is not in
Lean.

For `d ≥ 2` the statement is false for a straight meson, by an argument on paper that is not in
Lean.

Lean: `LGT.YangMills.exists_frozen_meson_specialUnitary`; for compact groups with irreducible
matrices of determinant one and a nonzero energy of a link in this representation
`LGT.YangMills.MatterSites.exists_isFrozenMeson` (`Examples/FrozenMeson.lean`),
`LGT.YangMills.MatterSites.meson_gap` (`Examples/MesonGap.lean`).

Note: [frozen mesons](../conjectures/frozen_mesons.md).

### The lifetime of the false vacuum

Let `N ≥ 3`, `d ≥ 1`, `L` even, real amplitudes with `|t_e| = θ ≤ x₀a`, real `|β_p| ≤ Kθ`,
`j = θ²/σ`, a staggered mass `0 < m ≤ x₀θ` in place of `M`, and `mN ≤ j < 4mNL^d`. There is a
gauge-invariant unit vector `Φ` whose staggered density has the wrong sign, at most `−(1−ε)` at
every vertex, and whose mean of `E_e²` is at most `ε` on every link. For every even operator `A` on
a set `Y` of links and vertices and all `s ≥ 0`

`|⟨A(s)⟩ − ⟨A⟩| ≤ C(|Y| + 1)² j s (1 + vs)^d exp(−5n) ‖A‖`,
`n = max(j/(4mN), min(L/2, j/(12m))^d/2)`.

So for `L ≥ j/m` the wrong density stays for a time that is exponentially long in `(j/m)^d`, up to a
constant in the exponent, although the energy of `Φ` grows with the volume. `C` depends on
`N, d, K, ε` only, `v` on `N, d, K, θ` only.

Lean: `LGT.YangMills.exists_falseVacuum_lifetime_torus` (`Examples/FalseVacuumLifetime.lean`);
without gauge theory `LGT.PatternGap.exists_falseVacuum` (`Reduction/FalseVacuumTerms.lean`),
`LGT.PatternGap.norm_inner_localDynamics_sub_le` (`Reduction/MetastableDynamics.lean`).

Source: the same power in the exponent is proved in arXiv:2408.05261 for the Ising model and
commuting projectors with finite-dimensional sites. Note:
[two patterns with a mass](../conjectures/two_pattern_gap_with_mass.md).
