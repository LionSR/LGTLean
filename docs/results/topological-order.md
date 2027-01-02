# Topological order

This page covers the topological order of the `ℤ₂` gauge theory and of the toric code in two space
dimensions, its stability in a second field, preparation by circuits, sectors of static charges, the
theory with dynamical charges, all finite abelian gauge groups, the quantum doubles of finite groups
at zero fields, and the excitations in the winding sectors. Phase transitions and deconfinement are
on the page [Phase transitions and deconfinement](phases.md).

**Lattice.** The lattice is the `L × L` torus unless another one is named. `Σ_e`, `Σ_p`, `Σ_v` run
over links, plaquettes and vertices. "Physical" or "gauge-invariant" states satisfy the Gauss law
without charges. Constants such as `C, c, g > 0` do not depend on `L`, and "a uniform gap" is a gap
that does not depend on `L`. The infinite plane is described by the C*-algebra of quasi-local
operators on the links of `ℤ²`; a "gapped state" of the plane is a state that is invariant under the
dynamics and for which the generator of the dynamics in its Hilbert space has `0` as a simple
eigenvalue and no spectrum in `(0, g)`.

**The group `ℤ₂`.** `X_e` flips the link `e`, `Z_e` is its value, `W_p` the product of `Z_e` around
the plaquette `p`, `A_v` the product of `X_e` around the vertex `v`. We write

    H(a, b)       = a Σ_e (1 - X_e) - b Σ_p W_p ,
    H(a, b, J, h) = a Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e .

The first operator acts on the physical states, the second one, the toric code in two fields, on all
states of the links. Many Lean statements use `κ` for `a`, or `β < 0` and `2 * |β|` for `b`.

**The critical value.** `l` is the critical value of the `ℤ₂` gauge theory: for `a, b > 0` there is
topological order for `H(a, b)` if and only if `a < l b/2`. One has `344/625 ≤ l ≤ 4/5`; see
[Phase transitions and deconfinement](phases.md) for the definition by the energy of static charges,
the other phase and the bounds.

**Finite groups.** For a finite group `G`, `q = |G|`, let

    H_G(a, b, J, h) = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e) ,

where `P_e` projects a link on zero flux, `Q_p` a plaquette on trivial holonomy, `R_v` is the
average over the gauge transformations at `v`, and `P'_e` projects on `g_e = 1`. For `G = ℤ₂` this
is the Hamiltonian above with `a, b, J, h` replaced by their halves, up to a constant.

**Status.** All statements with a Lean name are checked by Lean. The proofs on two fields and on
dynamical charges have not been read by a human expert.

## The toric code and the `ℤ₂` gauge theory without a second field

### The toric-code limit

On the torus, for `b ≠ 0`, a state has the energy `-bL²` of `-b Σ_p W_p` exactly when every `W_p`
fixes it. All eigenvalues are of the form `-bL² + 4bj`, `j = 0, 1, 2, …`, and for `L ≥ 2` the value
`j = 1` is attained by a physical state. The gauge average of the configuration without flux is the
toric code state. The physical ground space on the torus has dimension four for every `L ≥ 1`.

Lean: `LGT.Z2.toricCode_ground_iff`, `LGT.Z2.toricCode_eigenvalue`, `LGT.Z2.toricCode_firstExcited`,
`LGT.Z2.configBasis_repr_gaugeSum_one` (`Examples/Z2Square/ToricCode.lean`);
`LGT.Z2.finrank_toricCodeGroundSpace` (`Examples/Z2Square/TorusGroundSpace.lean`).

Source: arXiv:1407.1025, lines 249–283; degeneracy: Kitaev 2003 (not in the sources).

### Topological order of the `ℤ₂` theory below the critical point

For `0 < a < l b/2` and all large `L`, `H(a, b)` has one physical eigenvector in each of the four
sectors of the 't Hooft loops with an energy in `[E₀, E₀ + C L e^{-cL}]`, `E₀` the lowest energy,
and every physical eigenvector with an energy below `E₀ + g` is a combination of these four. In the
dual quantum Ising model with antiperiodic boundary conditions this is one level in each sector with
a gap.

Not proved: anything on `g` near the critical point, or on the levels above it.

Lean: `LGT.Z2.exists_sharp_topologicalOrder` (`Examples/Z2Square/TopologicalOrder.lean`);
`LGT.Ising.exists_low_spectrum` (`Examples/IsingLowSpectrum.lean`).

See [toric_code_critical_point.md](../conjectures/toric_code_critical_point.md).

### The toric code in a field along one axis

For `J > 0` the same four levels and the gap hold for `H(a, b, J, 0)` on the space of all states,
for every `0 < a < l b/2`. More precisely, for every `J > -j(a, b)`, `j(a, b) > 0` an explicit
threshold (so for `J = 0` too), this structure on all states holds if and only if `a < l b/2`.

Lean: `LGT.Z2.exists_toricCodeOrder` (`Examples/Z2Square/ToricCodeField.lean`);
`LGT.Z2.exists_toricCodeOrder_iff`, `LGT.Z2.toricCodeOrder_iff_topologicalOrder`
(`Examples/Z2Square/ToricCriticalPoint.lean`).

Source: for weak local perturbations of the toric code in all directions the stability is a theorem
of arXiv:1001.0344.

### Local indistinguishability of the four ground states

Let `0 < a < l b/2`. For every `n`, products `O` of at most `n` operators `X_e` and at most `n`
operators `W_p` in a ball of radius `L/8` satisfy, for all `L ≥ L₀(n)` and the lowest states `ψ_s`
of the four 't Hooft sectors, normalized,

    ⟨ψ_s, O ψ_{s'}⟩ = 0 for s ≠ s' ,      |⟨ψ_s, O ψ_s⟩ - ⟨ψ_1, O ψ_1⟩| ≤ C_n e^{-cL} ,

with `c > 0` independent of `n` and `L`. The corresponding statement for the quantum Ising model is
that local means do not see antiperiodic boundary conditions. `C_n` grows exponentially with `n`, so
this is a statement on regions of fixed size; for macroscopic squares see the next section.

Lean: `LGT.Z2.exists_localIndistinguishability`
(`Examples/Z2Square/LocalIndistinguishability.lean`); `LGT.Ising.localMean_sub_le`
(`Examples/IsingLocalStates.lean`).

## The toric code in two fields

For `h ≠ 0` neither the Gauss law nor the 't Hooft loops are conserved.

### Four levels and a gap in a rectangle of fields

Let `b, J > 0` and `a₀ < l b/2`. There is `h₀ > 0` such that for all real `|a| ≤ a₀`, `|h| ≤ h₀` and
all large `L`, `H(a, b, J, h)` has four linearly independent eigenvectors with energies within
`C e^{-cL}` of each other, and every eigenvector outside their span has an energy higher by at least
`g > 0`. For fixed `0 < a < l b/2` the constants are the same for all `|h| ≤ h₀`.

Not proved: a value of `h₀`; it may tend to `0` as `a₀ → l b/2` or `J → 0`.

Lean: `LGT.Z2.exists_twoFieldOrder_rectangle` (`Examples/Z2Square/TwoFieldPhases.lean`);
`LGT.Z2.exists_uniformTwoFieldOrder` (`Examples/Z2Square/TwoFieldOrder.lean`).

Source: for weak local perturbations of the toric code in all directions the stability is a theorem
of arXiv:1001.0344. Exposition: [z2_two_fields.md](../conjectures/z2_two_fields.md).

### Duality between the two fields

A unitary operator maps `H(a, b, J, h)` to `H(h, J, b, a)` up to a constant, and local operators to
local operators. Therefore the results of this section also hold around the axis `a = 0`,
`|h| < l J/2`.

Lean: `LGT.Z2.twoFieldHamiltonian_dualEquiv` (`Examples/Z2Square/TwoFieldDuality.lean`).

Source: the duality is known (arXiv:0804.3175).

### One ground state at strong fields

If `√(a² + h²) > 96 e (|b| + |J|)`, then on every torus there is one ground state, and all other
energies are higher by at least `√(a² + h²)`.

Lean: `LGT.Z2.hasUniqueGap_of_lt` (`Examples/Z2Square/TrivialPhase.lean`).

### The ordered region in the plane of the fields

For `b, J > 0`, the set of `(a, h)` with four levels, a uniform gap and the local property of the
next entry for squares of fixed side contains an open neighbourhood of both segments `|a| < l b/2`,
`h = 0` and `a = 0`, `|h| < l J/2`, and no point with `√(a² + h²) > 96 e (b + J)`. Every connected
set of fields that joins this region to the strong fields meets its boundary. The same holds for the
set defined by the levels and the gap alone.

Not proved: anything on the points between the neighbourhood of the axes and the strong fields, in
particular on the self-dual line; that the gap closes or an energy is singular at the boundary.

Lean: `LGT.Z2.exists_twoFieldPhases` (`Examples/Z2Square/TwoFieldPhases.lean`);
`LGT.Z2.exists_twoFieldLocalPhases` (`Examples/Z2Square/LocalOrderPhases.lean`).

See [z2_phase_diagram.md](../conjectures/z2_phase_diagram.md), sections 4 and 5.

### Local indistinguishability on macroscopic squares

Let `0 < a₀ < l b/2` and `J > 0`, and let `h₀` be small enough. For every fixed `α < 1` and all
sufficiently large `L`, every operator `O` on a square of side at most `αL` is scalar between four
orthonormal low states up to an error `4 ‖O‖ e^{-c_α L}` in each matrix entry. The states do not
depend on `α`, and the constants are common to all `|a| ≤ a₀`, `|h| ≤ h₀`. The same holds in the
dual rectangle.

Not proved: a rate that is uniform as `α → 1`.

Lean: `LGT.Z2.exists_macroscopicLocalOrder_axes` (`Examples/Z2Square/MacroscopicOrder.lean`).

### Squares up to the full side, readout and detection

In the same rectangle and for all large `L`, for `0 < η ≤ 1`, `ηL ≥ 8` and every operator `O` of
norm at most one on a square of side `r` with `r + ηL ≤ L`, the compression of `O` to the span of
the four states is scalar up to `A_η exp(-a_η L/(1 + log(1 + L)))`, with one four-state family for
all `η`. At a fixed small error the least number of links of a coherent readout, and the detection
distance, are between order `L` and order `L log L log log L`.

Not proved: a value of `h₀`. The bound on the readout counts links, not gates.

Lean: `LGT.Z2.exists_uniformMacroscopicOrder` (`Examples/Z2Square/CodeSquares.lean`);
`LGT.AbelianFields.HasUniformCodeBounds.distance`,
`LGT.AbelianFields.HasUniformCodeBounds.readout` (`Examples/AbelianFlow/AdaptiveReadout.lean`).

See [macroscopic_order.md](../notes/macroscopic_order.md).

### Lower bound on the depth of circuits that prepare the low states

Let a circuit on the links have depth `D` and gates in squares of side `s`, and apply it to a
product state. In both rectangles of fields, for every `ε > 0` and all large `L`, its squared
overlap with every unit vector in the span of the four states is below `ε` whenever
`D s ≤ L/(16 (1 + |80 log(4/ε)|))`. So the overlap tends to zero if `D s = o(L)`. The bound remains
true with arbitrary finite auxiliary registers at each link and with layers of overlapping commuting
gates; the general form holds for codes of finite abelian groups.

Lean: `LGT.Z2.exists_linear_circuit_bound` (`Examples/Z2Square/CircuitFidelity.lean`);
`LGT.Z2.exists_linearDepth` (`Examples/Z2Square/LinearDepth.lean`); `LGT.Z2.exists_linearDepth_aux`
(`Examples/Z2Square/AuxiliaryFidelity.lean`); `LGT.AbelianFields.HasDressedCode.circuit_depth_aux`
(`Examples/AbelianFlow/AuxiliaryFidelity.lean`).

See [macroscopic_order.md](../notes/macroscopic_order.md).

### Limits of local expectations

Let `0 < a < l b/2`, `J > 0` and `|h| ≤ h₀`. For products of `Z_e` and `X_e` in a square of fixed
side the matrix between four low states converges for `L → ∞`, exponentially fast, to one number
times the identity, the same for all four states and all places. For `0 ≤ h ≤ h₀` the limits are
invariant under translations, and the correlations of products in two distant squares decay
exponentially.

Lean: `LGT.Z2.exists_limitExpectation` (`Examples/Z2Square/VolumeLimit.lean`);
`LGT.Z2.exists_limitMean_clustering` (`Examples/Z2Square/LimitClustering.lean`).

### One gapped state of the infinite plane

Under the same assumptions, for all `|h| ≤ h₀` the limits are the values of one state `ω` of the
infinite plane. It is a gapped state with the gap `g`, its values on products of `Z_e` and `X_e` do
not depend on the place, and it clusters exponentially on such products. The passage from the tori
to the plane is a general theorem: finitely many locally indistinguishable levels with a uniform gap
have one gapped limit state.

Not proved: that `ω` is the only ground state of the plane (others with a single charge are
expected), or that the local vectors are a core of its Hamiltonian.

Lean: `LGT.Z2.exists_planeState` (`Examples/Z2Square/PlaneState.lean`);
`ManyBody.ConvergesLocally.exists_gapped_limitState` (`Net/GappedLimitState.lean`).

### Two estimates used in the proofs

* For every `a ≥ 0` at which the finite criterion for the space-time model holds, and `J > 0`, there
  is `h₀ > 0` such that the influence of the surface of a box on one link decays with the size of
  the box for the fields up to `h₀`.
* In the random-cluster representation a shell around a box that satisfies a local condition
  decouples the inside: the conditional means inside the box are the same for any two outside
  configurations that agree in such a shell. This holds for every finite abelian group.

Lean: `LGT.Z2.exists_hasBoxDecay_of_criterion` (`Examples/Z2Square/TwoFieldOrder.lean`);
`LGT.CubicCells.mean_congr_of_isGood` (`Net/GoodShell.lean`);
`LGT.CubicCells.group_mean_congr_of_isGood` (`Net/GroupShell.lean`).

### Preparing the low states of the toric code in two fields

Let `a` lie in a fixed interval `|a| ≤ a₀` below the critical point and let the second field be at
most a constant `h₀`, or the same with the two fields exchanged. For a squared fidelity `0 < F < 1`
and all `L ≥ L₀(F)`, every normalized superposition of the four low states can be prepared with
square gates of side `s`, for every `s` between an explicit threshold (at most `L/2`) and `L`, in
depth at most `68 L/s` with at most `848 (L/s)²` gates. Every circuit from a product state with this
fidelity has depth at least a constant times `L/s` and more than `L²/(72 s²)` gates.

Lean: `LGT.Z2.exists_optimalCircuits` (`Examples/Z2Square/Preparation.lean`)

Note: [`macroscopic_order.md`](../notes/macroscopic_order.md)

## Static charges in the `ℤ₂` theory

Here `H = H(a, b, J, 0)` on all states of the links; a charge at `v` means `A_v = -1`.

### One static charge can be isolated below the critical point

Let `J > 0`.

* If `0 < a < l b/2`, the energy of two charges above the vacuum is at most `C` for all distances
  and all tori. On the infinite plane there is for every vertex `v` a state `ω_v` with one charge,
  at `v`. It is the limit of lowest states of every sequence of pairs on growing tori whose second
  charge leaves every box. It is a ground state among the states with the same charge, invariant
  under the dynamics, and disjoint from the gapped vacuum `ω`; no density matrix in the Hilbert
  space of `ω` gives it. At distance `m` from `v` it agrees with `ω` up to `C e^{-κm}` on products
  of `Z_e` and `X_e` in a box of fixed size.
* If `a > l b/2`, the energy of a pair at distance `d ≤ r` is at least `σd + 4J`, `σ > 0`, on all
  tori with `L ≥ L₀(r)`.

Disjointness follows from a general criterion: states with different asymptotic values of a sequence
of operators are disjoint.

Not proved: anything at `a = l b/2` or with a second field; that `ω_v` is the unique ground state of
the plane with this charge. For `a > l b/2` a state of the plane with one charge exists as well;
what distinguishes the phases is the energy of the approximating states on the tori.

Lean: `LGT.Z2.exists_isolatedCharge` (`Examples/Z2Square/IsolatedCharge.lean`);
`LGT.Z2.exists_isolatedChargeState` (`Examples/Z2Square/ChargePlane.lean`);
`ManyBody.areDisjoint_of_tendsto` (`Net/DisjointStates.lean`).

Source: for the toric code itself such states are known (arXiv:1012.3857). See
[isolated_charges.md](../conjectures/isolated_charges.md).

### A uniform gap for every distribution of static charges

Let `0 < a < l b/2`. There are `c > 0` and `L₀` such that for all `L ≥ L₀`, all real `J`, all
charges `s_v = ±1` with `Π_v s_v = 1`, also with a positive density, and each of the four classes of
values of the 't Hooft loops around the torus: among the states with `A_v = s_v` in this class, `H`
has a simple lowest level, and all its other levels are at least `c` above it. The four classes span
the states with given charges, and all charges with product one occur in all classes. The lowest
levels of the four classes differ by at most `C e^{-cL}`.

Not proved: anything with a second field or at `a = l b/2`. The gap is the one inside one class.

Lean: `LGT.Z2.exists_chargeClass_gap`, `LGT.Z2.iSup_chargeClass`, `LGT.Z2.exists_linkSigns`
(`Examples/Z2Square/ChargeSectors.lean`); `LGT.Z2.exists_chargeLevels`
(`Examples/Z2Square/ChargeLevels.lean`).

The proof compares the gap of an Ising model with signs to that of the ferromagnet; see
[phases.md](phases.md#a-gap-for-couplings-of-any-signs) and
[static_charge_sectors.md](../conjectures/static_charge_sectors.md).

### States of the plane with infinitely many static charges

Let `0 < a < l b/2`. For every distribution `s : ℤ² → {±1}` there is one state `ω_s` of the infinite
plane, the limit of all sequences of lowest states on growing tori with charges that converge to `s`
at every vertex, whatever their classes.

* `ω_s` is a ground state among the states with these charges, and translations of the operators
  move the charges.
* If `s` and `s'` agree within distance `m` of a point, the means of products of `Z_e` and `X_e`
  within distance `r` of it differ by at most `C (2r+3)⁴ e^{-κ(m-r-1)}`.
* At fixed charges there is a gap, the same for all `s` and `J`: on the closure of the vectors `OΩ`,
  `O` local and commuting with all `A_v`, the generator of the dynamics has `0` as a simple
  eigenvalue and no other spectrum below `g > 0`.

Not proved: a gap on the whole Hilbert space of `ω_s` for `s ≠ 1`, where a local operator can move a
charge; uniqueness among all ground states of the plane.

Lean: `LGT.Z2.exists_chargeStates_plane` (`Examples/Z2Square/ChargePlane.lean`);
`LGT.Z2.exists_chargeState_gap` (`Examples/Z2Square/ChargeGap.lean`).

### No force between distant static charges

Let `0 < a < l b/2`. There is one `ε ≥ 0` such that on all large tori the energy of charges at
`v ≠ w` above the vacuum is `2(2J + ε)` up to `C e^{-c d(v,w)}`, and the energy of a set `A` of at
least two charges is `|A|(2J + ε)` up to `C Σ_{v≠w ∈ A} e^{-c d(v,w)}`.

Not proved: `ε > 0`. The bound for many charges is empty if charges are close to each other.

Lean: `LGT.Z2.exists_pairEnergy`, `LGT.Z2.exists_chargeEnergy`
(`Examples/Z2Square/ChargePairEnergy.lean`).

## The `ℤ₂` gauge theory with dynamical charges

Here `b, J > 0` and

    H = a Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v σ^x_v - h Σ_e σ^z_v Z_e σ^z_w

(`e` the link from `v` to `w`) acts on the gauge-invariant states of links and matter.

### Unitary gauge

On every finite graph the unitary gauge maps all states of the links onto the gauge-invariant states
and carries `H(a, b, J, h)` to the Hamiltonian with matter.

Lean: `LGT.Z2.range_unitaryGauge`, `LGT.Z2.hamiltonian_unitaryGauge`
(`Examples/Z2Square/HiggsModel.lean`).

### Deconfined phase, and one phase for confinement and Higgs

* For every `a₀ < l b/2` there is `h₀ > 0` such that for all `|a| ≤ a₀`, `|h| ≤ h₀` there are for
  all large `L` four levels within `C e^{-cL}` and a uniform gap above them. The same holds for
  `|h| ≤ h₁ < l J/2` and small `|a|`.
* For `√(a² + h²) > 96 e (b + J)` there is on every torus one ground state with a gap of at least
  `√(a² + h²)`, on the whole arc from large `a` (confinement) to large `h` (Higgs).

Not proved: order parameters for `h ≠ 0`; anything in other sectors of static charges, for fermions,
or in three dimensions.

Lean: `LGT.Z2.exists_higgsPhases` (`Examples/Z2Square/HiggsPhases.lean`).

Source: the connection of the two regions is due to Fradkin and Shenker, Phys. Rev. D 19, 3682
(1979) (abstract only), in the Euclidean formulation. See
[z2_phase_diagram.md](../conjectures/z2_phase_diagram.md), section 5.

### Local indistinguishability with matter

In rectangles of this form around both axes, every operator `O` on the matter and links of a square
of side at most `αL` is scalar between four low physical states up to `4 ‖O‖ e^{-c_α L}` in each
entry, for every fixed `α < 1` and all large `L`. For squares of side `r` with `r + 1 + ηL ≤ L` the
error is at most `A_η exp(-a_η L/(1 + log(1 + L)))` times the norm.

Lean: `LGT.Z2.exists_higgsMacroscopicLocalOrder` (`Examples/Z2Square/HiggsMacroscopicOrder.lean`);
`LGT.Z2.exists_higgsMacroscopicOrder` (`Examples/Z2Square/MacroscopicHiggs.lean`).

See [macroscopic_order.md](../notes/macroscopic_order.md).

### Small distances of the two lowest levels between the two regions

On every connected set of fields that joins a point with four levels to a point with
`√(a² + h²) > 96 e (b + J)` there is, for every small `δ > 0` and all large `L`, a point where the
two lowest physical energies have the distance `δ`. If the set is compact, it has a point near which
neither four levels with a gap nor one ground state with a gap holds with uniform constants (stated
for the toric code in two fields).

Not proved: that the gap closes at a fixed point as `L → ∞`, or that an energy is singular.

Lean: `LGT.Z2.exists_higgs_firstGap_eq`, `LGT.Z2.exists_not_uniform`
(`Examples/Z2Square/GapClosing.lean`).

## Finite abelian gauge groups

In this section `G` is a finite abelian group with `q` elements.

### Duality with the Potts model, with all twists

For every torus `M × N`, complex `a, b` and every pair `γ` of characters of `G`, an explicit linear
map intertwines the Potts Hamiltonian with spins in the group of characters and the twist `γ` with
`H_G(a, b) = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`. It is injective on the functions invariant under
the global group, preserves the scalar product up to a constant, and its range is the sector with
electric flux `γ`. Every gauge-invariant state is the sum of its parts in the `q²` orthogonal flux
sectors.

Lean: `LGT.AbelianPotts.duality`, `LGT.AbelianPotts.dot_dualMap`, `LGT.AbelianPotts.sum_sectorPart`,
`LGT.AbelianPotts.dot_eq_zero_of_ne` (`Examples/AbelianPottsDuality.lean`).

Source: the duality is due to F. J. Wegner.

### Topological order of `ℤ_N` at weak coupling, with explicit constants

Let `N ≥ 2` and `H = -Σ_p (W_p + W_p†) - λ Σ_e (X_e + X_e†)` on the gauge-invariant states of the
`M × M'` torus, with `96 e |λ| ≤ Δ_N`, `Δ_N = 2 - 2 cos(2π/N)`. There are `N²` orthonormal
eigenvectors whose energies differ by at most `8 M M' (4|λ| + 2) (M + M') (1 + 5r) e^{-r/2}` for
`1 ≤ r ≤ min(⌊M/2⌋, ⌊M'/2⌋) - 2`, and every eigenvector outside their span has an energy at least
`4Δ_N/3` above one of them. They lie in different sectors of the 't Hooft loops, and operators on a
region away from a row and a column do not distinguish them up to an exponentially small error.

Not covered: couplings up to the critical point; see the next entry for the projection Hamiltonian.

Lean: `LGT.AbelianDuality.exists_topological_degeneracy_torus`,
`LGT.AbelianDuality.exists_degenerate_groundStates_torus`
(`Examples/TorusTopologicalDegeneracy.lean`).

See [torus_degeneracy.md](../conjectures/torus_degeneracy.md). Notes on the topological term of the
entropy: [topological_term_phase.md](../conjectures/topological_term_phase.md) and
[gap_and_confinement.md](../conjectures/gap_and_confinement.md).

### Topological order up to a critical coupling, and not above it

For every nontrivial `G` there is a number `λ > 0` such that for all `a, b > 0`:

* If `a < λb`, then for large `L` the operator `H_G(a, b)` on the physical states has exactly `q²`
  lowest energies, one in each sector of the electric flux, within `C e^{-cL}`, and a uniform gap
  above them. An operator on a set `R` of links in the bulk of the torus, with matrix elements of
  modulus at most one, does not connect different levels, and its means in them differ by at most
  `q^{3|R|} e^{-cL}`.
* If `a > λb`, there is no topological order for all large `L`; already the energies are not of this
  form.

For `ℤ₂` the critical coupling is that of the `ℤ₂` theory, where there is no order either.

Not proved: a value of `λ`; anything at `a = λb` for `q > 2`; for `a > λb` and `q > 2` the number of
the lowest levels, a gap or a string tension, except for groups of large order
([phases.md](phases.md#phase-diagram-for-abelian-groups-of-large-order)). The set `R` has at most a
small multiple of `L` links.

Lean: `LGT.AbelianPotts.exists_criticalCoupling` (`Examples/AbelianTopologicalOrder.lean`);
`LGT.AbelianPotts.exists_criticalCoupling_iff`, `LGT.AbelianPotts.exists_criticalRatio`,
`LGT.AbelianPotts.decays_of_hasLevels` (`Examples/AbelianOrderEnds.lean`);
`LGT.Z2.exists_abelian_topologicalOrder_iff` (`Examples/Z2Square/AbelianComparison.lean`).

See [abelian_groups_topological_order.md](../conjectures/abelian_groups_topological_order.md). The
method for the sharpness is that of arXiv:1705.03104.

### The critical coupling in terms of the dual random clusters

The random clusters of the dual Potts model decay exponentially for `a < λb`. For `a > λb` they do
not decay, and with a wired boundary the probability of a connection to any distance is at least
`κ (a - λb)`, with `κ > 0` the same for all `a` in a bounded interval above `λb`. Conversely, `q²`
levels with exponentially close energies and a uniform gap at some `a` imply decay at all smaller
couplings.

Lean: `LGT.AbelianPotts.exists_criticalCoupling` (`Examples/AbelianTopologicalOrder.lean`);
`LGT.AbelianPotts.decays_of_hasLevels` (`Examples/AbelianOrderEnds.lean`).

### One gapped state of the infinite plane

For `0 < a < λb` and `J > 0`, in all `q²` levels of the tori the means of every quasi-local operator
converge to those of one gapped state of the plane, with the Hamiltonian
`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v)`; the matrix elements between different levels
converge to zero.

Not proved: that there are no other ground states of the plane, or that this state is pure.

Lean: `LGT.AbelianPotts.exists_planeState` (`Examples/AbelianPlane/PlaneState.lean`).

### Static charges are free below the critical coupling

For every nontrivial `G` and `0 < a < λb`, two static charges `ρ`, `ρ⁻¹` cost at most a constant,
for all distances and all large tori.

Lean: `LGT.AbelianPotts.exists_boundedPotential` (`Examples/StaticChargePotential.lean`).

See [large_group_quantum_transition.md](../conjectures/large_group_quantum_transition.md), section
4.2.

### Stability in a second field

Let `G` be nontrivial, `b, J > 0` and `0 < a' < λb`. There is `h₀ > 0` such that for all
`0 < a ≤ a'`, `0 ≤ h ≤ h₀` and all large `L` the operator `H_G(a, b, J, h)` on all states of the
links has `q²` orthonormal eigenvectors with energies within `C e^{-cL}` of one number and all
others higher by at least `g > 0`. An operator on a set `R` of links in a square of side `L/8`, with
matrix elements of modulus at most one, is scalar between these eigenvectors up to
`q^{2|R|} e^{-cL}` in each entry. All the levels converge to one state of the infinite plane with
the gap `g`. The same statements hold near the other axis, for `0 < h ≤ h' < λJ` and `0 ≤ a ≤ a₀`,
since the Fourier transform on the links is unitary and exchanges `(G, a, b)` with `(Ĝ, h, J)`, `Ĝ`
the group of characters. For `G = ℤ₂` the statement on the levels is equivalent to the one for the
toric code in two fields.

Not proved: the case `h < 0`; a value of `h₀`, which may go to zero with `J → 0` or `a' → λb`; a
rate for the limit, or uniqueness of the ground state of the plane. The bound on local operators is
empty for more than a small multiple of `L` links; see the next entry.

Lean: `LGT.AbelianFields.exists_twoFieldOrder` (`Examples/AbelianLocalOrder.lean`);
`LGT.AbelianFields.exists_twoFieldOrder_axes`, `LGT.AbelianFields.fourier_twoFieldOperator`
(`Examples/AbelianTwoFieldDuality.lean`); `LGT.AbelianFields.exists_twoFieldPlaneState`
(`Examples/AbelianTwoFieldPlane.lean`); `LGT.AbelianFields.exists_twoFieldPlaneState_axes`
(`Examples/AbelianTwoFieldPlaneDual.lean`); `LGT.Z2.hasFourLevels_iff`
(`Examples/Z2Square/TwoFieldComparison.lean`).

Source: for perturbations that are small compared with `b` and `J`, arXiv:1001.0344; for `ℤ₂` the
symmetry of the phase diagram is known, arXiv:0804.3175. See
[abelian_groups_topological_order.md](../conjectures/abelian_groups_topological_order.md), sections
5.1 to 5.4.

### Macroscopic local order for abelian groups

In the setting of the previous entry, for `0 ≤ a ≤ a'` and `0 ≤ h ≤ h₀`, the bounds of "Squares up
to the full side, readout and detection" and the lower bound on the depth of preparation hold for
the span of the `q²` low eigenvectors, with constants uniform in both fields and in `L`. The scalar
error for an operator of norm one on a square of side `r` with `r + ηL ≤ L` is
`A_η exp(-a_η L/(1 + log(1 + L)))`, without a factor that grows with the number of links.

Lean: `LGT.AbelianFields.exists_twoFieldCodes` (`Examples/AbelianFlow/TwoFields.lean`);
`LGT.AbelianFields.HasUniformCodeBounds` (`Examples/AbelianFlow/Rectangles.lean`).

See [macroscopic_order.md](../notes/macroscopic_order.md).

### One ground state at strong fields, and paths between the two regions

Let `G` be nontrivial, `b, J > 0`, `a, h ≥ 0` and `δ = √((a - h)² + 4ah/q)`. If
`160 e max(b, J) ≤ δ ≠ 0`, every torus has one ground state, with a gap of at least `(4/5) δ`; this
holds for every finite group. The region contains the strong electric field (confinement) and the
strong second field (Higgs), and any two of its points are joined by a path in it on which the gap
stays at least as large as at one of its ends. On every connected set of fields `(a, h)` that
contains a point with `q²` low levels and a point of this region, every small `δ' > 0` is the
distance of the two lowest energies at some point, for all large `L`; if the set is compact, it has
a point near which neither structure holds with uniform constants.

Not proved: that the gap closes at a fixed point as `L → ∞`, a singular energy, or the number of
transitions.

Lean: `LGT.AbelianFields.exists_two_phases` (`Examples/AbelianGapClosing.lean`);
`LGT.GroupElement.IsStrong.hasOneLevel` (`Examples/StrongFieldTorus.lean`).

Source: the connection of the two outer regions is due to Fradkin and Shenker in the Euclidean
formulation. See
[abelian_groups_topological_order.md](../conjectures/abelian_groups_topological_order.md), section
5.5.

### Both sides of the critical points on the two axes, for groups of large order

There is `q₀` such that for every finite abelian group with `q ≥ q₀`, all `b, J > 0` and the
critical ratio `λ`: near the axis `h = 0` there is topological order for `a < λb`, and for
`λb < a' ≤ a''` there are `h₀, g > 0` such that for `a' ≤ a ≤ a''` and `0 ≤ h ≤ h₀` every large
torus has one ground state with a gap of at least `g`. The same holds near the axis `a = 0` with
`λJ`. On the two axes without the origin, exactly the points `(λb, 0)` and `(0, λJ)` have no
neighbourhood on which one of the two structures holds with uniform constants.

Not proved: an explicit `q₀`; groups of small order, for which the decay of the chains of bad cells
above `λb` is not known; that the gap closes at the critical points as `L → ∞`; anything away from
the axes.

Lean: `LGT.AbelianFields.exists_axes_diagram` (`Examples/AbelianAxesDiagram.lean`).

See [abelian_groups_topological_order.md](../conjectures/abelian_groups_topological_order.md), section
5.6.

## Quantum doubles of finite groups at zero fields

In this section `H` counts violated checks, `H_G(0, b, J, 0)` with `b = J = 1` unless other weights
are named, on all states of the links of the `L × L` torus. `G` is a finite group with `q` elements,
abelian or not, and the double code is the ground space of `H`.

### Exact spectrum for abelian groups

For abelian `G` and arbitrary real weights `b_p`, `J_v` of the plaquette and vertex terms, and
complex `t`,

    Tr e^{tH} = F_t(b) F_t(J) ,   F_t(b) = Π_p (1 + (q-1) e^{t b_p}) + (q-1) Π_p (1 - e^{t b_p}) .

For uniform weights the products are powers, so the spectrum depends on `q` and `L` only. At
rational weights the number of eigenvalues up to a cutoff is computed with at most `2(L² + 1)`
comparisons, and the multiplicity of one level with two such computations, also when levels
coincide.

The count is for all states of the links, before the Gauss law, and comparisons of large integers
are counted as one step.

Lean: `LGT.AbelianFields.FourierTree.trace_exp_weighted`,
`LGT.AbelianFields.FourierTree.trace_exp_zeroField` (`Examples/AbelianFlow/PartitionFunction.lean`);
`LGT.AbelianFields.FourierTree.cumulative_rat`, `LGT.AbelianFields.FourierTree.levelCount_rat`
(`Examples/AbelianFlow/CountCertificate.lean`),
`LGT.AbelianFields.FourierTree.multiplicity` (`Examples/AbelianFlow/Multiplicity.lean`),
`LGT.AbelianFields.FourierTree.counted_level` (`Examples/AbelianFlow/CountCertificate.lean`)

See [abelian_spectrum.md](../notes/abelian_spectrum.md).

### Distance and overlap with product states

Let `q > 1`. Say that the double code detects an operator `O` up to `ε` if the compression of `O` to
the code is within `ε` of a multiple of the identity in the operator norm. For every `0 ≤ ε < 1` the
distance, that is, the least number of links that carry an operator of norm at most one that the
code does not detect up to `ε`, is exactly `L`. The largest squared overlap of a unit
vector of the code with a product state is exactly `q^{1-L²}`.

Lean: `LGT.QuantumDouble.Cross.distance` (`Models/PureGauge/Double/Cross/Distance.lean`);
`LGT.QuantumDouble.best_product` (`Models/PureGauge/Double/Entanglement.lean`).

See [double_circuits.md](../notes/double_circuits.md).

### Maximally mixed regions

For every nontrivial finite group, a set of links has maximally mixed reduced density in every
ground state if and only if it contains no cycle of the lattice and no cycle of the dual lattice.

Lean: `LGT.SquareTorus.uniform_iff_twoForests` (`Models/PureGauge/Double/UniformCriterion.lean`)

Note: [`double_circuits.md`](../notes/double_circuits.md)

### Least depth and least number of gates for preparation

Let `q > 1`, and take as target any nonzero subspace of the double code.

* Depth. Let `L ≥ 4`, pair gates of range `t ≥ 2` and squared fidelity `1/2 ≤ F ≤ 1`. The least
  depth `d` of a nonadaptive channel from a separable input and the least depth `u` of a unitary
  circuit on the links satisfy `S ≤ 9d`, `d ≤ u ≤ 6S + 2` with `S = ⌊log₂ min(L, t)⌋ + ⌈L/t⌉`.
* Number of gates. Let `L > 1`, pair gates of any range, at most `k ≥ 1` group symbols per wire
  after each layer, a separable input, and `1/q < F ≤ 1`. The least number `w` of operations, with
  adaptive choices and also with postselection, satisfies `w ≥ 2L² - 1`, with equality for `k ≥ 2L`;
  in general the excess over this minimum is of order `(L/min(k, 2L))²`, after rounding up to at
  least one operation.

The bound on the depth concerns nonadaptive channels only.

Lean: `LGT.QuantumDouble.Cross.optimum_depth` (`Models/PureGauge/Double/Cross/DepthScale.lean`);
`LGT.QuantumDouble.optimum_scale` (`Models/PureGauge/Double/WorkScale.lean`).

See [double_circuits.md](../notes/double_circuits.md).

### Energy reachable by circuits of small depth

Let `q > 1`, and let a nonadaptive circuit of depth `d` and gate diameter `t` act on a separable
input. The weight of the output in the code is at most `(2/3)^m` with `m = ⌊L/(8td + 5)⌋²`, and the
mean energy is at least `m/3`. For `d ≥ 2` and `1/2 ≤ F ≤ 1`, both the least energy `k` with weight
at least `F` at energies up to `k`, for channels, and the least certain bound `u` on the energy, for
unitary circuits, are of order `(L/(td))²`:

    L² < 9 (k + 1) (8td + 5)² ,      k ≤ u ,      u (td)² < (9L + td)² .

The upper bounds come from a circuit on the links whose output has an explicitly known distribution
of the energy.

Lean: `LGT.QuantumDouble.Annular.energy` (`Models/PureGauge/Double/Annulus/Energy.lean`);
`LGT.QuantumDouble.Forest.guarantees` (`Models/PureGauge/Double/Forest/Guarantees.lean`);
`LGT.QuantumDouble.Forest.inverse_square` (`Models/PureGauge/Double/Forest/Scaling.lean`),
`LGT.QuantumDouble.Annular.area` (`Models/PureGauge/Double/Annulus/Area.lean`)

See [double_energy.md](../notes/double_energy.md).

### Storing the winding observations of one torus in another

Let `G` (storage) and `H` (input) be finite abelian groups. An isometry that preserves the
prescribed winding observations, defined by commutation, exists if and only if `H` is a direct
summand of `G`. It is enough that for each elementary divisor of `H` a nonzero matrix passes two
tests; the matrices need not agree. `n` copies of `G` store `m` copies of `H` if and only if `m`
times the multiplicity of each elementary divisor in `H` is at most `n` times that in `G`. Cyclic
layers of order `p^k` store layers of order `p'^{k'}` only if the orders agree; for example, no
number of layers of order `4` replaces one of order `2`, or conversely.

At one prime `p` let `b_i`, `0 ≤ i < n`, be the multiplicity of `p^{i+1}` in `H` minus that in `G`.
Count a positive `b_i` twice, add for each `m` the largest of `0` and the sums of the initial
segments of `b_m, b_{m+1}, …`. This total shortfall is the maximum of `Σ_i x_i b_i` over the `x` for
which there are `z_i ≥ 0` with `z_0 = 0`, `z_{i+1} ≤ z_i + 1` and `z_{i+1} ≤ x_i ≤ 2 z_{i+1}`. Only
its vanishing is related to storage here; a positive value is an arithmetic quantity.

Not proved: statements with extra memory or with a nonzero error. The realization by strips on a
lattice requires a separate argument.

Lean: `LGT.Ribbons.stores_iff_summand` (`Realization/Ribbons/Storage.lean`);
`LGT.Ribbons.stores_iff_passes`, `LGT.Ribbons.stores_copies_iff`,
`LGT.Ribbons.stores_homogeneous_iff` (`Realization/Ribbons/Copies.lean`); `LGT.Ribbons.Prices.dual`
(`Realization/Ribbons/Prices.lean`).

## Excitations at trivial charges and windings

The energies in this section are those of `H(a, b)` in the sector of the physical states without
electric winding, on the `L × L` torus; `chargeClass L 1 1` in Lean.

### The first spacing is polynomial in `1/L` at all couplings

There is a universal `c > 0` such that for `L ≥ 2`, `a ≥ 0` and `b > 0` the lowest state is simple
and the first excitation has an energy of at least `c b/L³⁸` above it. This spacing is the optimal
constant in the even variational inequality of the dual Ising model. For `a ≥ l b/2` the spacing
with one reversed plaquette, at any position, is at least `c(a, b)/L³⁸` too.

Lean: `LGT.Z2.exists_uniform_first`, `LGT.Z2.first_iff_even`
(`Examples/IsingBoundary/PhysicalFirst.lean`); `LGT.Z2.exists_sharp_untwisted_gaps`
(`Examples/IsingBoundary/PhysicalGap.lean`).

The bounds follow from the gaps of the quantum Ising model in
[phases.md](phases.md#spectral-gaps-of-the-quantum-ising-model).

### Projection on the ground state by imaginary time

With the constant `c` of a bound of the same form, `a ≥ 0`, `b > 0` and `u ≥ 0`: evolving the
constant spin vector of the dual model by exact imaginary time `T ≥ (L² + u) L³⁸/(c b)` and lifting
it to the links gives a state in this sector whose normalized squared overlap with the lowest state
is at least `1/(1 + e^{-2u})`. This concerns the exact imaginary-time evolution, not a circuit.

Lean: `LGT.Z2.polynomial_untwisted_projection` (`Examples/IsingBoundary/LinkProjection.lean`).

### Closing of the gap at the critical point, under a hypothesis on the magnetization

Let `a = l b/2`, and assume `LGT.Ising.Boundary.VanishingAtOnset b`: the residual magnetization of
the quantum Ising model exists as an iterated limit and vanishes at its onset. Then the first
spacing tends to zero as `L → ∞`, and for every `g > 0` the number of excited levels, with
multiplicity, at most `g` above the lowest one tends to infinity along all sizes.

The hypothesis is an external input and is not proved here. No rate is given.

Lean: `LGT.Z2.exists_sharp_untwisted_closing` (`Examples/IsingBoundary/PhysicalClosing.lean`);
`LGT.Z2.exists_sharp_untwisted_tower` (`Examples/IsingBoundary/CriticalTower.lean`);
`LGT.Ising.Boundary.VanishingAtOnset` (`Examples/IsingBoundary/Residual.lean`).

Source of the hypothesis: arXiv:1405.6946v2, Theorem 1.1 and (3), and arXiv:0901.0328v2, (6.1).

### A conditional count of excitations from products of even tests

If a product family of even tests with values `±1` has Gram entries in the ground state bounded by a
product of kernels, and two-time correlations bounded below by a power, then the number of levels
below a given energy is bounded below by an explicit exponential in the number of factors. Both
bounds are hypotheses.

Lean: `LGT.Z2.hasSectorTower_of_products` (`Examples/IsingBoundary/PhysicalProduct.lean`).

## Excitations in winding sectors

### Excitations at distinct momenta from a twist

Let a finite spin system have a symmetric Hamiltonian that commutes with the flip of all spins, with
a simple ground state `ψ`, invariant under the flip, such that for every function `f` of the spins
the energy form of `fψ` above the minimum is at most `b Σ |ψ(x) ψ(x')| |f(x') − f(x)|²`, `b ≥ 0`,
the sum over the configurations `x` and their single flips `x'`. Let `H` and `ψ` be invariant under
two translations, of which the first equals the flip of all spins after one period, and let a family
of local observables be odd under the flip. If each Fourier mode `p` of the family admits `K(p)`
powers of its phase (short arcs, and bounds on the mean squared change under single flips), then
there are at least `‖K‖₂/14` eigenstates, even under the flip, at distinct pairs of momenta, with
energies strictly above the minimum and at most `u` above it. A single bound on the order in one
window gives at least `M/14` of them. The combinatorial input is that the first `K(p)` multiples of
distinct frequencies contain at least `‖K‖₂/14` distinct vectors. Without the resolution of both
momenta there are counts of orthonormal even excitations, at least `M/4 - 1` or `M/28 - 1`.

The theorems assume the indicated twist, symmetries, flip estimates and order. Energies at distinct
momenta may coincide.

Lean: `LGT.Winding.IsFlipHamiltonian.exists_angular_spectrum` (`Net/Winding/AngularSpectrum.lean`);
`LGT.Winding.IsFlipHamiltonian.exists_square_spectrum`,
`LGT.Winding.IsFlipHamiltonian.exists_window_spectrum` (`Net/Winding/SquareSpectrum.lean`);
`LGT.Winding.sqrt_sum_sq_le_biUnion` (`Net/Winding/Multiples.lean`);
`LGT.Winding.exists_tower_plane`, `LGT.Winding.exists_tower_many` (`Net/Winding/PlaneTower.lean`).

### Physical momenta of a winding electric string

The duality of the `ℤ₂` theory with the Ising model carries the characters of the translations, with
the signs at the boundary included, to those of the link translations. Consider `H(a, b)`, `a ≥ 0`,
`b > 0`, in a sector with nontrivial electric winding. Suppose that in the signed ground state of
this sector the mean of the dual spins on a square of side `n ≤ L` has a second moment of at least
`d > 0`. Then for `M ≤ R`, `0 < 64R² ≤ dn²`, at least `M/14` pairs of physical momenta occur
strictly above the minimum of the sector and at most `(32b/d)(M²/L² + 64/R²)` above it. A version
counts levels instead of momenta.

Lean: `LGT.Z2.translate_torusDualityMap` (`Examples/Z2Square/Winding/Translation.lean`);
`LGT.Z2.hasSectorMomenta_of_square`, `LGT.Z2.hasSectorTower_of_square_plane`
(`Examples/Z2Square/Winding/PlaneGauge.lean`).

See [magnetic_strings.md](../notes/magnetic_strings.md).

### A progression of momenta with energies `k²/L³`

In a sector with nontrivial winding, `b > 0`, let `f` be an odd test with `|f| ≤ 1` that depends on
a square of side `r` and changes by at most `c/r²` under a single flip. Suppose that in the ground
state of the sector the mean number of sites where a flip changes `f` is at most `C r²/L`, and that
the mean of `f` over translations in a square of side `n ≥ εL`, `r + n ≤ L`, has a second moment of
at least `d`, `0 < d ≤ 1`. Then there is a progression of distinct physical momenta whose `k`-th
member has an excitation strictly above the minimum of the sector and at most

    65536 b C c² k² / (d³ ε² L³)

above it, for `1 ≤ k ≤ dεL/16`. The bounds on `f` are hypotheses on the ground state of the same
sector.

Lean: `LGT.Z2.hasSectorProgression_inverse_cubic` (`Examples/Z2Square/Winding/LocalTest.lean`).

### Winding excitations at fixed strong coupling

Let `a > 32b > 0` and `d = 1/2 - 16b/a`. Once `d√L ≥ 512`, every sector with nontrivial electric
winding has at least `d√L/2^14` distinct pairs of physical momenta with an excitation strictly above
the minimum of the sector and at most `2^33 b/(d³L)` above it. No order is assumed, and `L` may be
even or odd. The proof compares the means of the spins of neighbouring blocks in the signed ground
state by an infrared bound. More generally the same estimate follows from a second moment of at
least `d + (16/D + bD/(2a))/n` on one square of side `n`, if `512n² ≤ dL`, `d√L ≥ 512` and `D ≥ 1`
is an integer.

Not proved: an optimal condition on the couplings, lower bounds on the excitation energies, or a
dispersion relation.

Lean: `LGT.Z2.hasSectorMomenta_strong`, `LGT.Z2.eventually_hasSectorMomenta_inverse_linear`,
`LGT.Z2.hasSectorMomenta_of_fixed_square` (`Examples/Z2Square/Winding/OrderedTower.lean`);
`LGT.Ising.signed_average_sub_sq_le` (`Examples/Winding/Infrared.lean`).
