# Phase transitions and deconfinement

This page covers confinement and deconfinement of static charges at positive and at zero
temperature, the phase transition of the `ℤ₂` gauge theory in two space dimensions, the transitions
of gauge theories with a finite group of large order, and the inequalities and spectral estimates
for Ising and Potts models on which these results rest. Topological order, the toric code, static
charge sectors and winding excitations are on the page [Topological order](topological-order.md).

**Lattice and states.** The lattice is the torus `(ℤ/L)^d` unless another one is named; `d` is the
number of space dimensions. `Σ_e`, `Σ_p`, `Σ_v` run over links, plaquettes and vertices. "Physical"
or "gauge-invariant" states satisfy the Gauss law without charges. "Untruncated" means that the link
space of a compact group carries all representations. "Uniform in `L`" means that the constants do
not depend on `L`. `|x - y|` is the distance on the torus. All results are at fixed lattice spacing;
nothing on this page concerns the continuum limit.

**Couplings.** For a compact group of unitary `N × N` matrices the Kogut–Susskind Hamiltonian is
`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, where `c₀ > 0` is the gap of the electric energy `E²` of
one link and `β ≤ 0` is the physical sign of the magnetic term. For the group `ℤ₂` we write

    H(a, b) = a Σ_e (1 - X_e) - b Σ_p W_p ,

which is the Kogut–Susskind Hamiltonian with `b = 2|β|`; many Lean statements use `β < 0` and
`2 * |β|` in place of `b`. For a finite group `G` the projection Hamiltonian is

    H_G(a, b) = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) ,

where `P_e` projects a link on zero electric flux and `Q_p` projects on trivial holonomy of the
plaquette `p`. For `G = ℤ₂` one has `H_G(2a, 2b) = H(a, b)` up to a constant.

**Static charges.** At temperature `T`, `Z` is the partition function on the physical states and
`Z_{xy}` the one with a static charge at `x` and the conjugate one at `y`, in the defining
representation, or for a finite group in a representation of dimension `N`. The free energy of the
pair is `F(x, y) = -T log (Z_{xy}/Z)`. `E₀` and `E_{xy}` are the lowest energies without and with
the charges. In Lean they are sums over the energies of the gauge-invariant states (theorems with
`gaugeInvariant` in the name, and those on `SU(N)` with a small magnetic term and on finite groups),
or integrals over the gauge group of the traces `Tr (e^{-H/T} Γ(g))` (`loopPartition`,
`staticPartition`). Charges are "linearly confined" if `Z_{xy} ≤ C e^{-σ|x-y|} Z`, or at zero
temperature if `E_{xy} - E₀` grows at least linearly in `|x - y|`.

**Status.** All statements with a Lean name are checked by Lean. The proofs for finite groups of
large order have not been read by a human expert.

## Static charges at positive temperature: compact groups

### Transition of the electric Hamiltonian of `SU(N)`

Let `N ≥ 2`, `d ≥ 2`, `a > 0` and `H = a Σ_e E_e²`, untruncated. The Gibbs state exists at every
`T > 0`, and there are `s₀, C > 0` that depend only on `N`, `d` and the chosen basis.

* Low temperature: if `C e^{-a c₀/T} ≤ 1`, then `|Z_{xy}| ≤ 4 N² (C e^{-a c₀/T})^{|x-y|} Z` for
  every `L`, so `F` grows at least like `(a c₀ - T log C) |x - y|`.
* High temperature: if `T ≥ a/s₀`, then `Z_{xy} ≥ (N²/2) Z` for all `x`, `y` and all `L ≥ L₀(T)`
  with `4 ∣ L`.

Not proved: anything between the two temperatures, in particular that there is one transition, or
its order.

Lean: `LGT.YangMills.exists_electric_transition` (`Examples/ElectricTransition.lean`);
`LGT.YangMills.exists_electric_confinement_gaugeInvariant`,
`LGT.YangMills.exists_electric_deconfinement_gaugeInvariant`
(`Examples/ElectricDeconfinementTrace.lean`).

Source: earlier work by C. Borgs, Commun. Math. Phys. 116, 309 (1988), announces for continuous time
a confined phase at strong coupling and low temperature for every compact group and deconfined
phases for discrete groups (abstract only). See section 5 of
[deconfinement_temperature.md](../conjectures/deconfinement_temperature.md).

### Confinement and deconfinement of `SU(N)` with a small magnetic term

Let `N ≥ 2`, `a > 0`, `|β| ≤ x₀ a`, untruncated links. There are constants `σ > 0`, `c ≥ 0` and
`y₀ > 0` such that for every `L ≥ 2` and all `x ≠ y`

    F(x, y) ≥ a (σ |x - y| - c)   for every 0 < T ≤ a/y₀ ,      E_{xy} - E₀ ≥ a (σ |x - y| - c) .

The string tension `σ a` depends neither on `T` nor on `L`, and this part holds for both signs of
`β`. If `d ≥ 2` and `β ≤ 0`, there is `s₀ < y₀` such that for `T ≥ a/s₀` and `L ≥ L₀(T)`, `4 ∣ L`,
one has `Z_{xy} ≥ (N²/2) Z` for all `x ≠ y`.

Not proved: anything between the two ranges of temperature, or on the number and the order of the
transitions.

Lean: `LGT.YangMills.exists_magnetic_transition`, `LGT.YangMills.exists_magnetic_string_tension`
(`Examples/MagneticTransition.lean`).

Source: see [deconfinement_temperature.md](../conjectures/deconfinement_temperature.md), section 5;
C. Borgs, Commun. Math. Phys. 116, 309 (1988) (abstract only), as in the previous entry.

### Confinement at low temperature for a compact matrix group with a nontrivial centre

Let `G` be a compact group of unitary `N × N` matrices that contains `ω 1` for some `ω ≠ 1`, with a
gap of `E²`. On every finite lattice with a bounded number of links and of plaquettes at a vertex,
and with plaquettes of at most four steps, let
`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)` with couplings `β_p` of any phases. There are constants
`C, ε₀, y₀` such that if some time `t > 0` satisfies `t a_e ≥ y₀` and `t |β_p| ≤ ε₀` for all links
and plaquettes, then `|Z_{xy}| ≤ (C e^{-|x-y|})^{m+1} Z` at every temperature `T ≤ 1/((m+1) t)`.

Lean: `LGT.YangMills.exists_norm_staticPartition_pow_le` (`Examples/MagneticStringTension.lean`).

### Deconfinement of `SU(N)` at high temperature for every magnetic coupling

Let `d ≥ 2`, `a > 0`, `β ≤ 0` of any size, untruncated links. For every `0 < ε < 1` there is
`T₀(a, β)` such that at every `T ≥ T₀`, for `L ≥ L₀(T)` with `4 ∣ L` and for all pairs of vertices,
`Z_{xy} ≥ N² (1 - ε) Z`, that is `F(x, y) ≤ -T log (N² (1 - ε))`.

Not proved: anything at low temperature when `|β|/a` is not small.

Lean: `LGT.YangMills.exists_deconfinement_temperature`, `LGT.YangMills.exists_staticFreeEnergy_le`
(`Examples/MagneticDeconfinement.lean`);
`LGT.YangMills.exists_magnetic_deconfinement_gaugeInvariant`
(`Examples/MagneticDeconfinementTrace.lean`).

### No deconfinement for `U(N)` in two space dimensions

Let `N ≥ 1`, `a > 0` and `H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` on `(ℤ/L)²`, untruncated, with
magnetic couplings of any size and phase. At every `T > 0`, for every `L` and all `x ≠ y`, with
`r = |x - y|`,

    F(x, y) ≥ (3a / (128 N)) log (r + 1) - T log N² .

The general inequality behind this holds on every finite lattice for gauge groups that contain all
phases: `|Z_{xy}|/Z` is bounded by `N²` times the exponential of `θ_x - θ_y` plus a Dirichlet form
of `θ`, for every real function `θ` of the vertices. In one dimension it gives
`|Z_{xy}| ≤ N² e^{-3ar/(32NT)} Z`. By the previous entry the free energy for `SU(N)` is bounded at
high temperature on these tori if `L` is large and `4 ∣ L`, so the phases in the centre make the
difference.

Not proved: linear growth at low temperature in two dimensions; anything for `d ≥ 3`. There is no
dynamical matter; quarks in the defining representation would screen the charges.

Lean: `LGT.YangMills.exists_unitary_no_deconfinement`,
`LGT.YangMills.IsPureThermal.le_staticFreeEnergy_two`,
`LGT.YangMills.IsPureThermal.norm_staticPartition_le_one` (`Examples/UnitaryLogarithm.lean`);
`LGT.YangMills.IsPureThermal.norm_staticPartition_le_of_phases` (`Examples/PhaseConfinement.lean`).

### Compact QED in at least three dimensions: critical coupling and Coulomb phase

Let `d ≥ 3`, `G = U(1)`, `E² = m²/2`, `a > 0` and `β ≤ 0` of any size, untruncated. On every finite
lattice `Z_{xy}/Z` decreases with `a/T` and increases with `|β|/T`. There are `s₁ > 0`, `M` and a
nondecreasing function `ρ` with `s₁ ≤ ρ(y) ≤ M (1 + y)` such that

* for `a > T ρ(|β|/T)` static charges are linearly confined, uniformly in `L`, and for
  `a < T ρ(|β|/T)` they are not;
* for `a ≤ T s₁` one has `Z_{xy} ≥ Z/2` for all `x ≠ y` and every even `L`, for every `β ≤ 0`;
* for `β = 0` and even `L`, `Z_{xy} ≥ (1 - 32 d² (e^{a/T} - 1)) Z`.

The proof uses Ginibre's inequality on compact commutative groups in which every element is a
square, and an infrared bound for reflection positive phase kernels.

Not proved: a bounded free energy for `T s₁ < a < T ρ(|β|/T)`; for fixed `a` and `β ≠ 0` one
critical temperature does not follow.

Lean: `LGT.YangMills.exists_circle_criticalCoupling` (`Examples/CircleCriticalCoupling.lean`);
`LGT.YangMills.IsPureThermal.circle_static_mul_le` (`Examples/CircleMonotone.lean`);
`LGT.YangMills.circle_deconfinement` (`Examples/CircleDeconfinement.lean`); `LGT.ginibre_inequality`
(`Net/Ginibre.lean`); `LGT.IsPhaseKernel.infrared_bound` (`Net/PhaseInfraredBound.lean`).

Source: a regime without confinement in three or more dimensions, by infrared bounds, is announced
in the abstract of Borgs and Seiler, Commun. Math. Phys. 91, 329 (1983). See
[deconfinement_temperature.md](../conjectures/deconfinement_temperature.md).

### Traces with a gauge transformation

For the pure theory of a compact matrix group in a faithful representation on any finite lattice,
untruncated, let `H = H_E + Σ_p (β_p tr U_p + h.c.)` with couplings of any phases, `H_E` the
electric energy, and `M = Σ_p 2 |β_p| N`. For every gauge transformation `Γ(g)` and every `T > 0`,

    Tr (e^{-H/T} Γ(g)) ≥ 0 ,
    e^{-M/T} Tr (e^{-H_E/T} Γ(g)) ≤ Tr (e^{-H/T} Γ(g)) ≤ e^{M/T} Tr (e^{-H_E/T} Γ(g)) .

The constant `M` grows with the volume.

Lean: `LGT.YangMills.IsPureThermal.loopPartition_nonneg`,
`LGT.YangMills.IsPureThermal.re_loopPartition_mem_Icc` (`Models/YangMills/PositiveWaves.lean`).

## Static charges at positive temperature: finite groups

### Transition for a finite gauge group without the magnetic term

Let `G` be finite, abelian or not, with link space `ℂ[G]`, and `H = a Σ_e h_e` with
`h = Σ_g w(g) (1 - Θ_g)`, where `Θ_g` is the translation of the link variable by `g` and `w ≥ 0` is
a class function with `w(g⁻¹) = w(g)` whose support generates `G`. The static charge is in a unitary
representation of dimension `N` in which the central elements act by numbers, not all equal to one.
For `d ≥ 2` there are `γ, C, s₀ > 0` and `L₀` such that

* if `C e^{-aγ/T} ≤ 1`, then `Z_{xy} ≤ 4 N² (C e^{-aγ/T})^{|x-y|} Z` for every `L`;
* if `T ≥ a/s₀`, then `Z_{xy} ≥ (N²/2) Z` for all `x ≠ y`, `L ≥ L₀`, `4 ∣ L`.

Instances are `ℤ_N`, `N ≥ 2`, and the quaternion group. The first part holds for every electric
energy with a gap `γ` above the constants. It is the only part that covers the energies `k²` on
`ℤ_N`, `N ≥ 4`, which are not of the form above.

Not proved: anything between the two temperatures.

Lean: `LGT.GroupElement.exists_transition`, `LGT.GroupElement.exists_confinement`
(`Examples/FiniteGroupTransition.lean`); `LGT.GroupElement.exists_transition_zmod`,
`LGT.GroupElement.exists_transition_quaternion` (`Examples/FiniteGroupInstances.lean`).

Source: C. Borgs, Commun. Math. Phys. 116, 309 (1988) (abstract only); see
[deconfinement_temperature.md](../conjectures/deconfinement_temperature.md), section 5.

### Transition for a finite gauge group with the magnetic term

In the setting of the previous entry add `β Σ_p (tr U_p + h.c.)`.

* If `|β| ≤ x₀ a`, `β` of either sign, then for every `L ≥ 2` and `x ≠ y` one has
  `F(x, y) ≥ a (σ |x-y| - c)` for every `0 < T ≤ a/y₀`, and `E_{xy} - E₀ ≥ a (σ |x-y| - c)`, with
  `σ > 0` independent of `T` and `L`.
* If moreover `β ≤ 0`, `d ≥ 2` and `T ≥ a/s₀`, then `Z_{xy} ≥ (N²/2) Z` for `L ≥ L₀`, `4 ∣ L`.
* If the representation is irreducible, `β ≤ 0` has any size and `d ≥ 2`, then for every `ε > 0`
  there is `s₀ > 0` with `Z_{xy} ≥ N² (1 - ε) Z` for all `x ≠ y`, `L ≥ L₀`, `4 ∣ L`, as soon as
  `T ≥ a/s₀` and `T ≥ |β|/s₀`.

Lean: `LGT.GroupElement.exists_magnetic_transition`, `LGT.GroupElement.hasMagneticStringTension`
(`Examples/FiniteGroupMagneticTransition.lean`);
`LGT.GroupElement.exists_magnetic_deconfinement_of_isIrreducible`
(`Examples/FiniteGroupMagnetic.lean`).

### One sharp deconfinement temperature for `ℤ₂`

For `H = a Σ_e (1 - X_e)` with the Gauss law on `(ℤ/L)^d`, `d ≥ 2`, there is one temperature
`T_c ∈ (0, ∞)`, a multiple of `a` that depends on `d` only, such that at every `T < T_c` static
charges are linearly confined, uniformly in `L`, and at every `T > T_c` there is `c > 0` with
`Z_{xy} ≥ c Z` for every fixed displacement `y - x` and all large `L`.

Not proved: anything at `T_c`; above `T_c` the bound is not uniform for distances of the order of
`L`. There is no magnetic term.

Lean: `LGT.GroupElement.exists_sharp_transition` (`Examples/IsingSharpness.lean`);
`LGT.GroupElement.exists_criticalTemperature` (`Examples/IsingGauge.lean`).

Source: `Z_{xy}/Z` is a correlation of the Ising model, whose sharpness is a known theorem
(arXiv:1502.03050v3, Theorem `thm:Ising`); the proof here uses finite graphs only. See
[deconfinement_temperature.md](../conjectures/deconfinement_temperature.md).

### Critical coupling of the `ℤ₂` theory with the magnetic term

Let `H = a Σ_e (1 - X_e) + β Σ_p (tr U_p + h.c.)` with `a > 0` and `β ≤ 0` of any size, `d ≥ 2`. On
every finite lattice `Z_{xy}/Z` decreases with `a/T` and increases with `|β|/T`. There is a
nondecreasing function `ρ > 0` with `ρ(y) ≤ M (1 + y)` such that static charges are linearly
confined, uniformly in `L`, for `a > T ρ(|β|/T)`, and not for `a < T ρ(|β|/T)`. For `a < T ρ(0)` and
every `β ≤ 0` their free energy is bounded at every fixed displacement for large `L`, with one bound
for all displacements.

Not proved: a bounded free energy for `T ρ(0) ≤ a < T ρ(|β|/T)`; for fixed `a` and `β ≠ 0` one
critical temperature does not follow.

Lean: `LGT.GroupElement.exists_criticalCoupling`, `LGT.GroupElement.sum_exp_pair_mul_le`
(`Examples/IsingGaugeMagnetic.lean`).

### First-order transition for finite abelian groups of large order

Let `H = a Σ_e (1 - P_e)` with the Gauss law on `(ℤ/L)^d`, `d ≥ 2`, and let the static charge be in
a unitary representation of dimension `N` in which the elements act by numbers, not all of them by
one. For every `0 < δ ≤ 1` there are `q₀` and `C` such that for every finite abelian `G` with
`|G| ≥ q₀` and all `L ≥ L₀(G)` with `4 ∣ L` there is a temperature `T_L = a/s₀`,
`|s₀ - (1 - 1/d) log |G|| ≤ 5`, with

* for `T ≥ T_L (1 + C/L^d)`: mean energy per link at least `(1 - δ) a`, and `Z_{xy} ≥ (1 - δ) N² Z`
  for all `x ≠ y`;
* for `T ≤ T_L (1 - C/L^d)`: mean energy per link at most `δ a`, and `Z_{xy} ≤ δ N² Z` for all
  `x ≠ y`.

The average over the gauge transformations is the Potts model with `|G|` colours.

Not proved: that `T_L` converges; a realistic value of `q₀`; anything with a magnetic term or
another electric energy.

Lean: `LGT.GroupElement.exists_first_order_transition` (`Examples/AbelianFirstOrder.lean`).

Source: the first-order transition of the Potts model for many colours is known: Kotecký and
Shlosman, Commun. Math. Phys. 83, 493 (1982) (abstract only). See
[deconfinement_temperature.md](../conjectures/deconfinement_temperature.md).

## Spatial Wilson loops in thermal states

### Area law at small `|β|/T`, also where static charges are free

Let the gauge group be a compact group of unitary `N × N` matrices that contains `ζ 1` with `ζ` a
primitive root of unity of order `m`, `ζ ≠ 1` (for example `SU(N)`, `N ≥ 2`), untruncated, or a
finite group with a central element that acts by `ζ`. For every `0 < q ≤ 1` there is `ε₀ > 0` such
that on every finite lattice with a bounded number of plaquettes at a link and of links in a
plaquette, for every `a/T > 0` and `|β|/T ≤ ε₀`,

    |⟨W_C⟩_T| ≤ N 2^{|C|} q^{A(C)} ,

where `A(C)` is the least number of plaquettes with boundary `C` modulo `m`; for an `R × S`
rectangle on the torus with `R, S ≤ L` and `2RS ≤ L²` it is at least `RS`. For `SU(N)`, `N ≥ 2`, and
for a finite group with an irreducible representation that is not trivial on the centre, this holds
for `d ≥ 2`, `β ≤ 0`, high temperature and large `L` with `4 ∣ L` together with
`Z_{xy} ≥ N² (1 - ε) Z` at all distances. The area law of the spatial loops is therefore no
criterion for confinement at positive temperature.

Lean: `LGT.YangMills.exists_norm_thermal_wilsonLoop_le` (`Examples/SpatialAreaLaw.lean`);
`LGT.YangMills.exists_spatial_areaLaw`, `LGT.YangMills.exists_deconfinement_and_areaLaw`
(`Examples/SpatialAreaLawTorus.lean`); `LGT.GroupElement.exists_norm_thermal_wilsonLoop_le`
(`Examples/ThermalWilsonLoops.lean`); `LGT.GroupElement.exists_deconfinement_and_areaLaw`
(`Examples/ThermalWilsonLoopsTorus.lean`).

Source: C. Borgs, Nucl. Phys. B 261, 455 (1985), treats spatial loops at high temperature, and
Commun. Math. Phys. 116, 309 (1988) announces their area law in the deconfined phase of discrete
groups (abstracts only). See [wilson_loop_area_law.md](../conjectures/wilson_loop_area_law.md).

### Area law at every temperature for small `|β|/a`

For the compact groups of the previous entry with a gap of `E²`, the same bound holds at every
temperature `T > 0` if `|β| ≤ x₀ a`, with `x₀` independent of `T`.

Not proved: the case of large `|β|/a` at low temperature; for finite groups with `β ≠ 0` only the
previous entry applies.

Lean: `LGT.YangMills.exists_norm_thermal_wilsonLoop_le_of_ratio`,
`LGT.YangMills.exists_spatial_areaLaw_of_ratio` (`Examples/SpatialAreaLawAllTemperatures.lean`).

## The `ℤ₂` gauge theory in two dimensions at zero temperature

### Spectrum without the magnetic term

On the physical states the eigenvalues of `H(a, 0) = a Σ_e (1 - X_e)` on a finite graph are exactly
the numbers `2a|c|`, `|c|` the number of links of a closed flux configuration `c`. For `a ≠ 0` the
strong-coupling vacuum `|+⟩^{⊗E}` spans the kernel. On the `L × L` torus with `L ≥ 4` the gap is
`8a`, attained by the Wilson loop of one plaquette.

Lean: `LGT.Z2.exists_physical_eigenvector_iff`, `LGT.Z2.electricHamiltonian_eq_zero_iff`,
`LGT.Z2.strongCoupling_gap`, `LGT.Z2.strongCoupling_plaquette`
(`Examples/Z2Square/StrongCoupling.lean`).

Source: arXiv:1503.02312, lines 1075–1157.

### Gap at strong coupling with the magnetic term

For `a > 0` and `|b| ≤ (2/5) a` the physical ground state of `H(a, b)` is unique and every other
physical energy is at least `8 (a - |b|)` higher, on every `L × L` torus with `L ≥ 4` and on every
open rectangle. On the open hypercubic lattice in `d` dimensions the same holds with `|b|` replaced
by `(d - 1)|b|`. The general theorem is a gap, uniform in the number of sites, for independent
gapped sites with a small diagonal term.

Lean: `LGT.Z2.hasGroundStateGap_torus`, `LGT.Z2.hasGroundStateGap_rectangle`,
`LGT.Z2.hasGroundStateGap_hypercubicOpen` (`Examples/Z2Square/StrongCouplingGap.lean`);
`ManyBody.hasGroundStateGap_productHamiltonian` (`Reduction/ProductGroundGap.lean`).

Source: method of Kirkwood and Thomas; cf. arXiv:math-ph/0412040.

### A gap in both phases, with an area law and a perimeter law

On the open `m × n` rectangle, with constants independent of `m` and `n`:

* if `a > 0` and `a ≥ 3600 |b|`, the physical ground state of `H(a, b)` is unique with a gap at
  least `a`, and `|⟨W_γ⟩| ≤ 2 e^{|γ|/4} 2^{-|A|}` for every closed path `γ` around the set `A` of
  plaquettes;
* if `b > 0` and `b ≥ 3600 |a|`, it is unique with a gap at least `b`, and `|⟨W_γ⟩| ≥ e^{-(9/2)|γ|}`
  for every closed path `γ`.

So a gap does not decide between the two laws. Not proved: anything on the torus, for `ℤ_N` with
`N > 2`, or for couplings of the same order.

Lean: `LGT.Z2.gap_and_wilsonLoops` (`Examples/Z2Square/WilsonLoops.lean`).

Source: the phenomenon is well known (Wegner's duality). See
[z2_perimeter_law.md](../conjectures/z2_perimeter_law.md).

### One sharp transition for the energy of static charges

On `(ℤ/L)²` there is one number `l ∈ (0, ∞)` such that for all `a, b > 0`

* if `a < l b/2`, then `E_{xy} - E₀ ≤ C` for all `L`, `x`, `y`;
* if `a > l b/2`, there is `σ > 0` such that for every `r` one has `E_{xy} - E₀ ≥ σ |x-y|` for all
  charges at distance at most `r` and all `L ≥ L₀(r)`.

A bound of the second kind that is uniform in `L`, `E_{xy} - E₀ ≥ σ |x-y| - C`, holds above a second
threshold `l'` in place of `l`, and not below it; for `a ≤ b/128` the energy is bounded. That
`l' = l` is not part of these theorems.

Throughout this page and the page on topological order, `l` denotes the number of this entry. It is
determined by the statement, and by each of the equivalent statements in the next entries.

Not proved: anything at `a = l b/2`, and the value of `l` (see the bounds below).

Lean: `LGT.GroupElement.exists_sharp_zeroTemperature_transition` (`Examples/IsingGaugeLinear.lean`);
`LGT.GroupElement.exists_zeroTemperature_threshold` (`Examples/IsingGaugeZeroTemperature.lean`).

Source: for the classical theory in three dimensions the corresponding theorem is in
arXiv:2509.02850; for the dual quantum Ising model the sharpness is in arXiv:0901.0328. See
[z2_quantum_transition.md](../conjectures/z2_quantum_transition.md).

### The two phases of the `ℤ₂` theory

For `H(a, b)`, `a, b > 0`, on the physical states of the `L × L` torus:

* `a < l b/2`: topological order (four exponentially close levels with a uniform gap above them),
  the energy of two static charges is bounded, and one plaquette with reversed sign costs at least
  `g > 0`, with the same `g` for all large `L`.
* `a > l b/2`: no topological order; every state with an electric flux around the torus has an
  energy of at least `E₀ + σL`, `σ > 0`, for all large even `L`; static charges are linearly
  confined in the sense of the previous entry.
* `a ≥ l b/2`, the critical point included: with one reversed plaquette the lowest energy is at most
  `E₀ + m` for every `m > 0` with `m² ⌊L/2⌋ > 64 b (2a + 1)`.

Topological order holds if and only if `a < l b/2`, so not at the critical point.

Not proved: a gap inside the sector without flux for all `a > l b/2`; the flux energy for odd `L`.
The energy of a reversed plaquette is that of one magnetic excitation, not the gap above the four
levels.

Lean: `LGT.Z2.exists_sharp_phases` (`Examples/Z2Square/PhaseDiagram.lean`);
`LGT.Z2.exists_topologicalOrder_iff` (`Examples/Z2Square/CriticalPoint.lean`);
`LGT.Ising.exists_sharp_oddGap` (`Examples/IsingOddLevel.lean`); `LGT.Ising.exists_torus_order`
(`Examples/IsingTorusOrder.lean`); `LGT.Ising.flux_tension_of_lt`
(`Examples/IsingFluxTension.lean`).

See [z2_phase_diagram.md](../conjectures/z2_phase_diagram.md).

### Explicit bounds on the critical value

`344/625 ≤ l ≤ 4/5`. In terms of the couplings:

* `625 a < 172 b` implies topological order;
* `2b ≤ 5a` excludes topological order, and `2b < 5a` implies the flux tension and the linear
  confinement of the previous entry.

The upper bound uses an infrared bound for the ground state of the transverse-field Ising model. A
weaker upper bound uses a comparison of two copies of the Ising model and an edge mode of an open
chain; see [f12_ising_commutator.tex](../paper-gaps/f12_ising_commutator.tex).

Not proved: the exact value of `l`.

Lean: `LGT.Z2.hasTopologicalOrder_of_walk`, `LGT.Z2.walk_le_criticalRatio`
(`Examples/Z2Square/WalkLowerBound.lean`); `LGT.Z2.exists_topologicalOrder_iff_infrared`,
`LGT.Z2.criticalRatio_le_four_fifths`, `LGT.Z2.not_hasTopologicalOrder_of_infrared`,
`LGT.Z2.tension_and_confinement_of_infrared` (`Examples/Z2Square/InfraredUpperBound.lean`);
`LGT.Ising.infrared_ground` (`Examples/IsingInfrared.lean`); `LGT.Ising.TwoCopies.response_le`,
`LGT.Ising.TwoCopies.sector_le` (`Net/IsingTwoCopies.lean`); `LGT.Ising.EdgeMode.gap_le`
(`Net/IsingEdgeMode.lean`).

### Energy of one reversed plaquette

Let `D_L(a, b)` be the difference between the lowest physical energies with one plaquette sign
reversed and with none (`frustrationCost L a b` in Lean).

* If `b > 0` and `2b ≤ 5a`, then `D_L(a, b) ≤ 6000 b/L²` for even `L ≥ 50000`.
* If `0 < b ≤ a`, then for every `L ≥ 1`

    2a (b/(5ea))^{L²} ≤ D_L(a, b) ≤ 2a (b/a)^{L²} ,

so `log (2a/D_L(a, b)) / (L² log (a/b)) → 1` as `a/b → ∞`, uniformly in `L`.

Lean: `LGT.Z2.frustrationCost_mul_sq_le` (`Examples/Z2Square/InfraredUpperBound.lean`);
`LGT.Z2.frustrationCost_area`, `LGT.Z2.log_frustrationCost`, `LGT.Z2.tendsto_log_frustrationCost`
(`Examples/Z2Square/FrustrationCost.lean`); `LGT.FlipCost.cost_uniform` (`Net/FlipCost.lean`).

### Plaquette signs at fixed charges and windings

Replace `W_p` by `r_p W_p` with signs `r_p = ±1`, and fix static charges `s_v = ±1` with
`Π_v s_v = 1` and the two winding numbers `w`. All eigenvalues and their geometric multiplicities
depend on `r` only through `Π_p r_p`; this follows from a duality with an Ising model with signed
bonds. The energy cost `D` of a pattern with `Π_p r_p = -1` against one with `Π_p r_p = 1` satisfies
`D_L(a, b) ≤ D ≤ 2b` for `a ≥ 0`, `b > 0`, with `D = D_L(a, b)` for trivial charges and windings.

Lean: `LGT.Z2.finrank_plaquetteHamiltonian_eq` (`Examples/Z2Square/PlaquetteSigns.lean`);
`LGT.Z2.signedEigenspaceEquiv`, `LGT.Z2.hasClassEigenvalue_iff`
(`Examples/Z2Square/SignedDuality.lean`); `LGT.Z2.exists_class_frustration`,
`LGT.Z2.exists_trivial_class_frustration` (`Examples/Z2Square/ChargeFrustration.lean`).

## Finite gauge groups of large order in two dimensions

In this section `q = |G|`, and `H_G(a, b)` acts on the physical states of the `L × L` torus. The
electric term is the projection on zero flux, not a Casimir operator. A "corner" is a coupling at
which the limit of the lowest energy per plaquette or per vertex is not differentiable; the
transitions are of first order in this sense.

### Ground-state energy and crossover for every finite group

For every finite group, abelian or not, every `L ≥ 2` and `a, b ≥ 0`,

    L² (min(2a, b) - √(2ab/q)) ≤ E₀ ≤ L² min(2a, b) .

In every physical ground state the number of excited links per vertex is at least
`2 - 2b/(√q (b - 2a))` for `2a < b` and at most `2b/(√q (2a - b))` for `2a > b`, and that of the
excited plaquettes is at most `2a/(√q (b - 2a))`, respectively at least `1 - 2a/(√q (2a - b))`,
uniformly in `L`. These bounds alone do not exclude a continuous slope at finite `q`, and they are
empty for small `q`.

Lean: `LGT.GroupElement.exists_groundEnergy_large_group`, `LGT.GroupElement.excited_of_lt`,
`LGT.GroupElement.excited_of_gt` (`Examples/LargeGroupCrossover.lean`).

See [large_group_quantum_transition.md](../conjectures/large_group_quantum_transition.md).

### The ground-state energy in every space dimension

For every finite group, `d, L ≥ 2` and nonnegative couplings, on the torus `(ℤ/L)^d`,

    (1 - 1/√q) m L^d ≤ E₀ ≤ m L^d ,      m = min(d a, d(d - 1)b/2) ,

on the physical states. With matter in the unitary gauge, as in the entry on three regimes below,
the same holds with `m = min(d a + d h, d(d - 1)b/2 + d h, d a + J)`. At distance `s` from the
equality of the two terms of the first `m`, the density per vertex of the links with flux on one
side, and of the plaquettes with nontrivial holonomy on the other, is at most `m/(√q s)`.

Not proved: a corner at a fixed group for `d ≥ 3`; the bounds allow a continuous change in a window
of relative width `1/√q`.

Lean: `LGT.GroupElement.exists_groundEnergy_dimensions`,
`LGT.GroupElement.exists_groundEnergy_two_fields_dimensions`,
`LGT.GroupElement.crossover_dimensions` (`Examples/LargeGroupDimensions.lean`).

### A corner of the ground-state energy for every group of large order

There are `q₀` and `C` such that for every finite group with `q ≥ q₀`, abelian or not, with
`ε = C q^{-1/1792} ≤ 1/4`, and for every `a > 0`: `E₀(L)/L²` converges for every `b ≥ 0` to a
concave function `e(b)`, and there is a coupling `b_c`, `|b_c - 2a| ≤ 4a/√q`, such that all slopes
of `e` before `b_c` are at least `1 - ε` and all slopes after it at most `ε`. For `δ > 0` and large
`L` the mean fraction of excited plaquettes is at least `1 - ε - δ` in every physical ground state
if `b < b_c`, and at most `ε + δ` if `b > b_c`.

Not proved for nonabelian groups: a gap, the number of low levels, a string tension or the potential
of static charges on either side. `q₀` is not computed in Lean and is very large.

Lean: `LGT.GroupElement.exists_corner_large_group` (`Examples/LargeGroupTransition.lean`).

See [large_group_quantum_transition.md](../conjectures/large_group_quantum_transition.md). The
methods (reflection positivity, chessboard estimate, contours) are standard.

### Two ground states of the infinite plane at the corner

For the groups of the previous entry, the dynamics of the infinite plane at `b = b_c` has two ground
states `ω₁`, `ω₂`, both gauge invariant and translation invariant, with `ω₁(1 - Q_p) ≥ 1 - ε` and
`ω₂(1 - Q_p) ≤ ε` for every plaquette `p`.

Not proved: that there are no other ground states, or that these two are pure.

Lean: `LGT.GroupPlane.exists_two_groundStates` (`Examples/LargeGroupPlaneStates.lean`).

### A low neutral excitation near the corner

There is `q₀` such that for every finite group with `q ≥ q₀`, every `a > 0` and every `L > 32` there
is a coupling `b` with `|b - b_c| < 32 b_c/L` at which a physical eigenstate, in the same sector of
the central symmetry as a ground state, has an energy strictly above `E₀` by less than
`√(2048 a b_c/L)`. For abelian groups both states lie in the sector without electric flux. The
coupling may depend on `L`.

Lean: `LGT.GroupElement.exists_lowExcitation_large_group` (`Examples/LargeGroupGap.lean`);
`LGT.AbelianPotts.exists_trivialSector_pair_near_end` (`Examples/LargeAbelianGap.lean`).

See [finite_group_critical_window.md](../notes/finite_group_critical_window.md).

### Energy of violations of the Gauss law

For every finite group, `L ≥ 2`, `a > 0` and `b ≥ 0`, every eigenstate of `H_G(a, b)` on all states
of the links with an energy below `E₀ + c(q, a, b)` satisfies the Gauss law. Here `c(q, a, b) > 0`
is explicit and does not depend on `L`, and no penalty term is added. If a term `J Σ_v (1 - R_v)` is
added, `R_v` the average over the gauge transformations at `v`, each vertex with zero gauge average
costs at least an explicit positive constant plus `J`, provided that this sum is not negative.

Lean: `LGT.GroupElement.IsGroundState.physical_of_lt_chargeCost` (`Examples/GroupChargeGap.lean`);
`LGT.GroupElement.IsGroundState.charged_vertices_le` (`Examples/GroupChargeEnergy.lean`).

### Phase diagram for abelian groups of large order

There is `q₀` such that every finite abelian group with `q ≥ q₀` has a number `λ > 0`,
`|2λ - 1| ≤ 4/√q`, with the following properties for all `a, b > 0`. Distances are the larger one of
the two coordinate distances.

* `a < λb`: topological order with `q²` levels, flux around the torus costs at most `C e^{-cL}`, two
  static charges cost at most a constant at all distances on all large tori, and after adding
  `J Σ_v (1 - R_v)`, `J > 0`, all `q²` levels converge to one gapped state of the infinite plane.
* `a > λb`: one lowest physical level on all large tori with a uniform gap above it; energies with
  electric flux around the torus are at least `E₀ + σL`, `σ > 0`; two static charges `ρ ≠ 1`, `ρ⁻¹`
  at distance `r` cost at least `σ' r - C`, `σ' > 0`; with the same added term the ground states
  converge to one gapped state of the plane; there is no topological order.
* For every `a` the limit `e(b)` of the energy per plaquette has its corner at `b_c = a/λ`.

For every finite abelian group, all `a, b > 0` and every torus two static charges at distance `r`
cost at most `2ar`.

Not proved: that `σ` and `σ'` agree, that the potential divided by the distance has a limit, a rate
for the convergence on the plane, or uniqueness of the ground state of the plane.

Lean: `LGT.AbelianPotts.exists_phase_diagram` (`Examples/LargeAbelianPhaseDiagram.lean`);
`LGT.AbelianPotts.exists_corner_eq_end` (`Examples/LargeAbelianOrder.lean`);
`LGT.AbelianPotts.exists_corner_eq_critical` (`Examples/LargeAbelianPhases.lean`);
`LGT.AbelianPotts.exists_charged_energy_le` (`Examples/AbelianStaticCharges.lean`).

Source: for classical Potts lattice gauge theory a first-order transition for many colours is known
(R. Kotecký, S. B. Shlosman); two papers are, by their titles, close to the string tension in the
classical models (R. Kotecký, L. Laanait, A. Messager, J. Ruiz, J. Stat. Phys. 58, 199 (1990); L.
Laanait, A. Messager, J. Ruiz, Commun. Math. Phys. 126, 103 (1989); both not read), and a sharp
change from area to perimeter law is in arXiv:2308.07534, for more than two colours up to a
conjecture. See
[large_group_quantum_transition.md](../conjectures/large_group_quantum_transition.md), sections 4.1
and 4.2.

### Dual clusters on both sides and at the transition

In the setting of the previous entry consider the random clusters of the dual Potts model. At every
`a > λb` the chains of cells that are not open decay exponentially with a free boundary. At `a = λb`
the open clusters decay exponentially in every box with a free boundary, and the chains of cells
that are not open decay exponentially in every box with a wired boundary, for small time steps. For
every nontrivial finite abelian group and in every dimension `d ≥ 2` of the dual model, the decay of
the chains of cells that are not open implies an energy of a twist proportional to the length of the
torus, and exactly `q` nearly equal lowest levels of the Potts model with a gap above them.

Not proved: that the two cluster phases at `a = λb` correspond to the two ground states of the
plane.

Lean: `LGT.AbelianPotts.exists_badDecays` (`Examples/LargeAbelianBadChains.lean`);
`LGT.AbelianPotts.exists_two_phases` (`Examples/LargeAbelianTwoPhases.lean`);
`LGT.SpaceTime.BadDecays.exists_tension` (`Net/TwistTension.lean`);
`LGT.SpaceTime.BadDecays.rejoinedAgree` (`Net/RejoinedDecay.lean`);
`LGT.SpaceTime.RejoinedAgree.exists_levels` (`Net/OrderedPottsLevels.lean`).

### Spectrum at the transition on even tori

There is `q₀` such that for every finite abelian group with `q ≥ q₀` and every `a > 0`, at
`b_c = a/λ` and on every sufficiently large even torus `M × M`, exactly `q² + 1` physical levels,
two in the sector without electric flux and one in each other flux sector, lie within
`(g/4) e^{-M/4096}` of `M² e(b_c)`. All other physical eigenvalues are at least `M² e(b_c) + g`,
with `g = a/(16384 log q)`.

Not proved: odd `M`, equality of the two levels without flux, nonabelian groups, other electric
terms, a value of `q₀`.

Lean: `LGT.AbelianPotts.exists_critical_spectrum`, `LGT.AbelianPotts.HasCriticalBand`
(`Examples/CriticalSpectrum.lean`).

See [critical_spectrum.md](../notes/critical_spectrum.md).

### Criteria behind the spectrum at the transition

If, at the three inverse temperatures `L, 2L, 3L`, the traces with nontrivial twists agree up to a
small error and have the value of two phases, then each flux sector has the levels of the previous
entry. For groups of large order, and with `H` rescaled to `a = 8 log q`, both conditions hold at
the transition on all large even tori. The values of the
traces follow from two values at couplings away from the transition, the convergence of the
pressure, and local estimates inside each phase.

Lean: `LGT.AbelianPotts.exists_critical_levels_of_two_traces`,
`LGT.AbelianPotts.eventually_twistsAgree_three` (`Examples/CriticalLevels.lean`);
`LGT.AbelianPotts.eventually_threeTraces` (`Examples/CriticalThermalTraces.lean`);
`LGT.AbelianPotts.eventually_twoTraces_of_boundaries`, `LGT.AbelianPotts.BoundaryData`
(`Examples/CriticalBoundaries.lean`).

See [finite_group_critical_window.md](../notes/finite_group_critical_window.md) and
[critical_phase_normalization.md](../notes/critical_phase_normalization.md).

### Thermal crossover of spatial twists

For abelian groups of large order, at inverse temperature `L`, the side of the torus, and
`a = 4k log q` with `k = 1, 2, 3`, consider on even tori the ratio of the trace with a fixed
nontrivial spatial twist to that without it, as a function of `b`. The distance between two fixed
quantiles of this ratio is of order `1/L³`, and the quantiles lie within `O(1/L)` of `b_c`. One
number for each phase describes the phase derivatives for all nontrivial twists on all even tori of
side between `2ℓ` and `4ℓ`, up to an exponentially small error.

Not proved: odd `L`; the leading shift of the quantiles.

Lean: `LGT.AbelianPotts.exists_critical_crossover` (`Examples/LargeAbelianCrossover.lean`);
`LGT.AbelianPotts.CriticalMeans.trace` (`Examples/CriticalPhaseMeans.lean`).

See [critical_twist_crossover.md](../notes/critical_twist_crossover.md).

### Three regimes with matter

Add matter in the unitary gauge: on all states of the links let

    H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e) ,

where `R_v` is the average over the gauge transformations at `v` and `P'_e` projects on `g_e = 1`.
This is the theory with a matter field with values in `G`. For every finite group, `L ≥ 2` and
nonnegative couplings,

    (1 - 1/√q) m L² ≤ E₀ ≤ m L² ,      m = min(2a + 2h, b + 2h, 2a + J) .

The three terms correspond to topological order, confinement and the Higgs regime, which meet at
`a = b/2`, `h = J/2`. In each regime, away from its borders, the lowest states have nearly no
excitations of two of the four kinds. The names of the regimes refer to these densities. Between
confinement and the Higgs regime the bounds are empty if `a` and `h` are of the order `√q b` or
`√q J`.

Lean: `LGT.GroupElement.exists_groundEnergy_two_fields`, `LGT.GroupElement.IsLowest.three_regimes`
(`Examples/LargeGroupTwoFields.lean`); `LGT.MatterCells.lowest_eq` (`Examples/UnitaryGauge.lean`).

See [large_group_two_fields.md](../conjectures/large_group_two_fields.md).

### First-order transition between confinement and the Higgs regime

For every `0 < ε ≤ 1/4` there is `q₀` such that for every finite group with `q ≥ q₀`, abelian or
not, and all `a, b, J > 0` with `b < 2a` and `max(a, J) ≤ q^{1/200} min(a, b, J)`, the energy per
vertex converges to a function `e(h)`, `h ≥ 0`, with one corner `h_c`,
`|h_c - (2a + J - b)/2| ≤ (2a + J)/√q`: all slopes before it are at least `2(1 - ε)`, all after it
at most `2ε`. Let `0 < s ≤ b, J, 2a - b` and `r = (2a + J)/(√q s)`. For every `δ > 0`, in every
ground state of a large torus the densities of the plaquettes with nontrivial holonomy and of the
links with `g_e ≠ 1` are at least `1 - ε - r - δ` for `h < h_c`, and at most `ε + r + δ` for
`h > h_c`.

There is also one corner in `h` for either order of `2a` and `b`, near `(2a + J - min(2a, b))/2`,
and one corner in `b` near `b* = min(2a, 2a + J - 2h)` if `b* > 0` and
`max(a, J) ≤ q^{1/200} min(a, J, b*)`.

Not proved: anything on the energy of charges. For the number of low levels see the entry after the
next. `q₀` depends on `ε` and is not computed.

Lean: `LGT.GroupElement.exists_confinement_higgs_rpow`, `LGT.GroupElement.exists_corner_field`,
`LGT.GroupElement.exists_corner_plaquette` (`Examples/LargeGroupHiggsLine.lean`).

Source: the picture, with this line of first order and its end for finite `q`, is known since 1980
from expansions in `1/q` (J. B. Kogut, Phys. Rev. D 21, 2316; P. Ginsparg, Y. Y. Goldschmidt, J.-B.
Zuber, Nucl. Phys. B 170, 409).

### Coexistence of a confined and a Higgs state

If in the previous entry also `max(a, J) ≤ q^{1/200} (2a - b)`, the dynamics of the infinite plane at `h_c`
has two translation-invariant ground states: in one each plaquette has nontrivial holonomy and each
link has `g_e ≠ 1` with probability at least `1 - ε`, in the other with probability at most `ε`.

Not proved: that the two states are pure, or that there are no others.

Lean: `LGT.GroupPlane.exists_confinement_higgs_states` (`Examples/LargeGroupHiggsStates.lean`).

### At most two low levels at every field

For every `K ≥ 1` there is `q₀` such that for every finite group with at least `q₀` elements,
abelian or not, all couplings `a, b, J ≥ s > 0` with `a, J ≤ K s` and `2a - b ≥ s/K`, every `h ≥ 0`
and every torus of even size, a space of states with energies below `E₀ + s/(2¹⁸ K)` has dimension
at most two. Near the corner `h_c` one level is not enough: for every `g > 0` there are `h`
arbitrarily near `h_c` and arbitrarily large tori without a gap `g` above one ground state.

Not proved: that there is only one low level at a given `h ≠ h_c` on large tori; odd sizes. `q₀` is
not computed; the numbers of this proof need more than `10^9000` elements.

Lean: `LGT.GroupElement.exists_two_levels`, `LGT.GroupElement.exists_two_levels_and_no_gap`
(`Examples/TwoFieldLevels.lean`).

See [large_group_two_fields.md](../conjectures/large_group_two_fields.md), section 9.

### The line of first-order transitions ends

In the setting of the two previous entries let `m = max(b, J)`, `δ = √((a - h)² + 4ah/q)`,
`C = 160 e`, `K > 2C` and `0 < ε ≤ 1/4`. Let `q ≥ q₀(K, ε)` and `m ≤ K min(b, J)`. On the segment
from `(Km, Km/2)` to `(Km, 2Km)` in the plane of `(a, h)` the energy has one corner, with a jump of
the slope of almost 2. The ends of the segment are also joined by a path in the region `Cm < δ`. In
this region every torus has one ground state, with a gap of at least `128 e m`, and the energy per
vertex is differentiable in every direction. For `a > C √q m` there is no corner in `h`. So
confinement and the Higgs regime are not separated for large fields, as a liquid and its vapour are
not beyond the critical point.

The gap in this region holds for every finite group, and so does the general statement: where the
gap is at least `g > 0` on all large tori along an open segment of couplings, the limit of the lowest
energy per vertex is differentiable along it.

Not proved: where the line ends, or the kind of the transition at its end. Smaller corners at other
points of the segment are not excluded. `q₀` is not computed; the numbers of this proof need groups
of more than `10^22000` elements.

Lean: `LGT.GroupElement.exists_line_ends`, `LGT.GroupElement.hasGap_of_mem_strongRegion`
(`Examples/LargeGroupLineEnds.lean`);
`LGT.GroupElement.exists_line_length` (`Examples/LargeGroupLineLength.lean`);
`LGT.GroupElement.exists_hasDerivAt_energy` (`Examples/GapDifferentiable.lean`).

Source: the picture is that of the references given for the first-order transition. See
[large_group_two_fields.md](../conjectures/large_group_two_fields.md), section 7.

### No local observable jumps on a path around the end

In the setting of the previous entry, with `480 e` in place of `160 e`: in the region `Cm < δ` the
expectation of every local operator in the ground states of the tori converges, for every finite
group. For an operator `A` on `n` links the limits at two points `p, p'` of the region differ by at
most `4 · 2^{n/2} e^{n/4} ‖A‖ |p' - p|/m`, and the densities of the plaquettes with nontrivial
holonomy and of the links with `g_e ≠ 1` are Lipschitz continuous uniformly in `L`. On the straight
segment between the same ends, for `q ≥ q₀`, both densities drop from at least `1 - ε` to at most
`ε` at one point.

Not proved: analyticity; anything on Wilson loops that grow with the system or on static charges;
that the plane has no other ground state.

Lean: `LGT.GroupElement.exists_smooth_path_around_jump` (`Examples/LargeGroupSmoothPath.lean`);
`LGT.GroupElement.IsStrongUpTo.exists_isPlaneMean`,
`LGT.GroupElement.IsStrongUpTo.norm_planeMean_sub_le` (`Examples/StrongFieldPlane.lean`).

## Ising and Potts models: correlation inequalities

Here `⟨·⟩` is the mean of a ferromagnetic Ising model on a finite graph with bond parameters
`0 ≤ t_e ≤ 1` (`t_e < 1` where a derivative or a ratio requires it), and a truncated correlation is
`⟨fg⟩ - ⟨f⟩⟨g⟩`.

### Griffiths, Simon–Lieb and the differential inequality

* Griffiths' second inequality `⟨f⟩⟨g⟩ ≤ ⟨fg⟩` for positive combinations of spin products, and
  monotonicity of the means in the couplings, for interactions of any number of spins.
* The Simon–Lieb inequality: for `x ∈ S`, `z ∉ S`, `⟨σ_x σ_z⟩ ≤ Σ t_e ⟨σ_x σ_u⟩_S ⟨σ_v σ_z⟩`, the
  sum over the links `e` from `u ∈ S` to `v ∉ S`.
* The differential inequality `s θ' ≥ p (1 - θ)` of Duminil-Copin and Tassion for the random-cluster
  model with couplings proportional to `s`, where `θ` is the probability that a vertex is joined to
  a set `B`, if for every set of vertices that contains the vertex and does not meet `B` the sum of
  the weighted correlations to the links that leave it is at least `p`.
* On the torus: if the correlations at `t₀` do not decay exponentially, uniformly in the size, then
  at every `t > t₀` they are bounded below at every fixed displacement on all large tori.

Lean: `LGT.Ising.sum_mul_sum_coupledWeight_le`, `LGT.Ising.coupledMean_mono`,
`LGT.Ising.sum_mul_sum_le`, `LGT.Ising.mean_mono` (`Net/IsingCorrelations.lean`);
`LGT.Ising.simon_lieb` (`Net/IsingSimonLieb.lean`); `LGT.Ising.exists_hasDerivAt_joinedWith`
(`Net/IsingRandomCluster.lean`); `LGT.Ising.exists_order_of_not_decays`
(`Examples/IsingSharpness.lean`).

### Influences and truncated correlations are largest without fields

For every finite graph with `0 ≤ t_e < 1` and arbitrary finite site fields, the influence of one
spin on another is at most the influence without fields. The truncated correlation of two spins is
nonnegative and at most `⟨σ_x σ_y⟩` without fields. The varied field is finite and written as the
coupling to one more spin.

Not proved: the statement of the source in total variation for sets of spins (Corollary `C:mixing`).

Lean: `LGT.Ising.influence_le`, `LGT.Ising.covariance_le` (`Net/InfluenceInequality.lean`).

Source: J. Ding, J. Song and R. Sun, arXiv:2107.09243, Theorem `T:inf`, Corollary `C:corr`.

### Mixing for all domains and all fields

Let the couplings of the quantum Ising model in two dimensions satisfy the finite criterion
(`LGT.GroupElement.HasFiniteCriterion`): for infinitely many time steps the correlations from a
point to the boundary of a finite set in a fixed box have sum at most `1/2`. Then there is `κ > 0`
such that, for infinitely many of the space-time approximations, on every space-time torus above a
fixed size, with every set of couplings below
those of the model (so for every subdomain) and every field, the influence of one spin on another is
at most `4 e^{-κ (distance + time)}` and their truncated correlation at most
`2 e^{-κ (distance + time)}`.

Lean: `LGT.Ising.exists_mixing` (`Examples/IsingMixing.lean`).

### Covariance of bounded local tests in a field

Let `f` and `g` have absolute value at most one and depend only on the spins in `P` and `Q`. For
`0 ≤ t_e < 1` and arbitrary finite site fields, the absolute value of their covariance is at most
the sum of the truncated correlations `⟨σ_x σ_y⟩ - ⟨σ_x⟩⟨σ_y⟩` over `x ∈ P`, `y ∈ Q`, and at most
the sum of the `⟨σ_x σ_y⟩` without fields. If all fields favour plus, the covariance of two spin
products is nonnegative and satisfies the same bound. Two neighbouring spins show that the
coefficient one is optimal; this corrects arXiv:1808.00439v2, Lemma 1.2.

Lean: `LGT.Ising.fieldCovariance.abs_le_sum`, `LGT.Ising.fieldCovariance.abs_le_sum_zero_field`
(`Net/AssociatedSpins.lean`); `LGT.Ising.fieldCovariance.spin_bounds`
(`Net/FerromagneticFields.lean`); `LGT.Ising.fieldCovariance.singleton_violation`
(`Net/TwoSpinCorrelation.lean`).

Source: [dgr18_singletons.tex](../paper-gaps/dgr18_singletons.tex).

### Variance bound on a set of terminals

Let `n` spins of a finite ferromagnet without field be marked as terminals, let `h(U)` be the mean
of the product of the spins in a set `U` of terminals, and let `π(U)` be proportional to `h(U)²`.
The variance under `π` of every test with values in a Hilbert space is at most `6n` times the sum,
over all sets `U` and ordered pairs of terminals, of the squared change of the test when the pair is
toggled, weighted with the smaller of the two probabilities. The constant does not depend on the
number of other spins. A version with a fixed additional source holds, and the covariance of two
spin products is at most a sum of products of two correlations.

Not covered: nonzero external fields and frustrated couplings.

Lean: `LGT.Ising.Boundary.terminal_spin_variance`, `LGT.Ising.Boundary.terminal_spin_poincare`
(`Examples/IsingBoundary/Terminals.lean`); `LGT.Ising.Boundary.mean_chi_covariance_le`
(`Examples/IsingBoundary/Crossing.lean`).

### Influence of distant spins and of signs

For a finite ferromagnetic Ising model, if two nonnegative weights depend only on the spins in `P`,
the means of a test `|f| ≤ 1` of the spins in `A` in the two weighted models differ by at most
`4 Σ_{x ∈ A} ⟨σ_x⟩⁺_P`, the means with plus spins on `P`. For couplings of any signs, a change of
the signs of the fields changes the mean of a local test of oscillation at most one by at most the
sum of the magnetizations of the ferromagnet over its support.

Lean: `LGT.Ising.abs_weightedMean_sub_le` (`Net/BoundaryInfluence.lean`);
`LGT.Ising.abs_signedMean_sub_le_magnetization` (`Net/SignedInfluence.lean`).

Source: the bound on the influence of the boundary for couplings of any signs is C. M. Newman's
(1994).

### Sharpness for the quantum Potts model and the inequality for decision trees

In every space dimension `d ≥ 1` the random clusters of the quantum Potts model with any number of
colours decay exponentially below one coupling `t_c`. Above it they have long-range order with a
wired boundary, with a probability of at least `c(t) (t - t_c)`, `c(t) > 0`. Both statements are
uniform in the number of time steps, for infinitely many numbers below and for all large ones above.
The proof uses the inequality that bounds the variance of an increasing function with values in
`[0, 1]`, for a monotone weight, by the sum over all elements of the probability that a decision
tree asks for the element times its covariance with the function.

Lean: `LGT.SpaceTime.exists_criticalPoint` (`Net/SpaceTimeCritical.lean`);
`LGT.DecisionTree.variance_le` (`Net/DecisionTree.lean`).

Source: the method is that of arXiv:1705.03104.

## Spectral gaps of the quantum Ising model

On the periodic `L × L` square let `H_I = a Σ_{⟨x,y⟩} (1 - σ_x σ_y) + b Σ_x (1 - F_x)`, where `F_x`
flips the spin `x`. This model is dual to `H(a, b)`. Its states split by parity under the flip of
all spins. "Even gap" and "odd gap" mean the gap above the lowest state within that parity.

### A gap for couplings of any signs

On every finite graph let `H_J = Σ_e K_e (1 - J_e σ_x σ_y) + b Σ_x (1 - F_x)` with `K_e ≥ 0`,
`J_e = ±1` and `b > 0`. Its lowest level is simple. Its gap is at least the gap of the ferromagnet,
all `J_e = 1`, and at least the distance from the lowest level of the ferromagnet to its lowest odd
level. Consequently, if the couplings on the torus satisfy the finite criterion for the ferromagnet,
there is `c > 0` with a gap of at least `c` for all large `L` and all signs.

Not covered: a longitudinal field, or a transverse field that varies with the vertex.

Lean: `LGT.Ising.graphMatrix_top`, `LGT.Ising.graphMatrix_gap`, `LGT.Ising.graphMatrix_gap_of_gap`,
`LGT.Ising.exists_uniform_signed_gap` (`Examples/SignedIsingGap.lean`).

Source: the comparison of the gaps is stated, also with longitudinal fields, in the abstract of X.
Cao and W. Xiao, doi:10.20944/preprints202612.1660.v1, December 2026, whose text we could not read.
See [static_charge_sectors.md](../conjectures/static_charge_sectors.md).

### Explicit lower bounds on both parity gaps

Let `a, b > 0` and `p = a/(a + 4b)`. For every `L` both parity gaps are at least
`a p^{1+2⌊L/2⌋}/(24 L⁶)`. Normalize the Fourier coefficients of the ground state by the one at the
empty set. If the coefficient of the pair of spins at distance `2r` on one axis is at least `c/r⁵`
for `1 ≤ r`, `4r + 1 ≤ L`, with `0 ≤ c ≤ 1`, then both gaps are at least `a p⁵ c²/(24 L¹⁶)`. The
second bound assumes this lower bound on the coefficients.

Lean: `LGT.Ising.Boundary.both_gaps_explicit`, `LGT.Ising.Boundary.both_gaps_of_face`
(`Examples/IsingBoundary/OddGap.lean`).

### An even gap that is polynomial in `1/L` at all couplings

There is a universal `c > 0` such that the even gap is at least `c b/L³⁸` for all `a ≥ 0`, `b > 0`
and `L ≥ 1`. For `a ≥ l b/2`, at and above the transition of the gauge theory, both parity gaps are
at least `c(a, b)/L³⁸`.

Not proved: an optimal exponent, or a gap of order one at the critical point.

Lean: `LGT.Ising.Boundary.uniform_even` (`Examples/IsingBoundary/Homogeneity.lean`);
`LGT.Ising.Boundary.exists_sharp_internal_gaps` (`Examples/IsingBoundary/CriticalGap.lean`).

### A thermal criterion for a constant even gap

Let `a ≥ 0`, `b > 0` and `C, c > 0`. For every `0 < g < c` and all large `L`, if the mean excitation
energy at inverse temperature `L` is at most `C L² e^{-cL}`, then the even gap is at least `g`. The
bound on the mean excitation energy is a hypothesis.

Lean: `LGT.Ising.eventually_evenGap_of_thermal` (`Examples/IsingBoundary/ThermalGap.lean`).

### Residual order begins at the transition

Say that there is residual order at `(a, b)` if, at all small positive longitudinal fields,
arbitrarily large odd squares have a mean spin density in the ground state above one positive
constant. The infimum of the `a ≥ 0` with residual order is `l b/2`, the coupling where topological
order ends. Residual order holds for every `a > l b/2` and for no `a < l b/2`.

Not proved: whether it holds at `a = l b/2`.

Lean: `LGT.Ising.Boundary.exists_sharp_residual` (`Examples/IsingBoundary/Onset.lean`).
