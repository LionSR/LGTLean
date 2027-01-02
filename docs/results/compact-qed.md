# Compact QED, integer heights and two-dimensional Wilson measures

This page collects results on `U(1)` lattice gauge theory in the Hamiltonian formulation, on the
integer-valued Gaussian models that are dual to it, and on classical resampling dynamics for
Euclidean lattice gauge measures in two dimensions. The Hamiltonian of compact QED is

`H = (g²/2) Σ_e E_e² − (1/g²) Σ_p cos θ_p`, `g ≠ 0`,

where the electric flux `E_e` of a link `e` has the eigenvalues `l_e ∈ ℤ` and `cos θ_p` shifts the
fluxes around the plaquette `p` by `±1`. *Untruncated* means that all integer fluxes are allowed.
The *sector of the charge* `q : V → ℤ` is spanned by the fluxes with divergence `q`. The *neutral
sector* is `q = 0`. `E₀` is the lowest energy of `H` and `E₀(q)` the lowest energy in the sector
`q`. The *static potential* of `q` is `E₀(q) − E₀`. *Min–max levels* are the variational
eigenvalues, in increasing order and with multiplicity, computed with finitely supported wave
functions. *Uniform in the volume* means that the constants do not depend on the size of the
lattice. The lattice spacing is fixed throughout, and nothing here is a statement about the
continuum limit. Module paths are relative to `LGTLean/`.

## Strong coupling in finite volume

### The gap of the electric Hamiltonian

Without the magnetic term and without charges, the eigenvalues are `(g²/2) Σ_e l_e²` for
divergence-free integer fluxes `l`, on every finite lattice. The state without flux is the only
ground state. On the `L × L` torus with `L ≥ 4` the least nonzero eigenvalue is `2g²`, the energy of
one plaquette of flux.

Lean: `LGT.StrongCouplingU1.exists_eigenvector_iff`, `LGT.StrongCouplingU1.electric_eq_zero_iff`,
`LGT.StrongCouplingU1.isLeast_strongCoupling_gap` (`Examples/StrongCouplingU1Gap.lean`).

Source: arXiv:1503.02312, lines 1075–1132.

### The vacuum energy to second order, with an error bound

Let the magnetic term have coefficients `β_p` for the loops and `β_p*` for their reverses. Assume
that the fluxes of the loops and of their reverses are distinct and nonzero, and that
`20 Σ_p |β_p| ≤ g²`. Then the untruncated Hamiltonian has a ground state, unique up to a factor,
with the energy `−Σ_p 4|β_p|²/(g² Σ_e l_p(e)²)` up to `500 (Σ_p |β_p|)³/g⁴`, where `l_p` is the flux
of the loop `p`. Every other eigenvalue is at least `g²/2 − (13/4) Σ_p |β_p|`. On the periodic
`L × L` lattice, `L ≥ 2`, with one coefficient `β`, the energy is `−L²|β|²/g²` up to
`500 (L²|β|)³/g⁴`. The condition on `β` becomes stronger as the volume grows.

Lean: `LGT.PureFlux.exists_vacuum_u1`, `LGT.PureFlux.exists_vacuum_squareTorus`
(`Models/PureFlux/StrongCoupling.lean`).

Source: arXiv:1503.02312, lines 1077–1104 (no error bound there).

### Mass gap and linear confinement, uniform in the volume

Let `L ≥ 4`, `D ≥ 1`, `g⁴ ≥ 40 exp(1) (D−1)` and `δ = g²/2 − 4 exp(1) (D−1)/g²`. Then
`δ ≥ (4/5) g²/2`. On the torus `(ℤ/L)^D`, for every `L`:

- the gap in the neutral sector is at least `4δ`;
- static charges `±q ≠ 0` at `x ≠ y` have an energy of at least `E₀ + δ · dist(x, y)`.

With the cutoff `|l_e| ≤ M` the ground state is unique and the bounds hold for every `M`. Without a
cutoff they are bounds on the min–max levels. For the gauge group `ℤ_N`, `N ≥ 2`, with the electric
energy `−λ cos(2πl/N)` of a link and the magnetic term `−β Σ_p cos θ_p`, the same holds with
`δ = λ(1 − cos(2π/N)) − 4 exp(1) |β| (D−1)` if `λ > 0` and `λ(1 − cos(2π/N)) ≥ 20 exp(1) |β| (D−1)`.
On a general finite lattice whose plaquettes have at most `k` links, with at most `n` plaquettes at
a link and `4 exp(1) n (k+1) ≤ g⁴`, the ground state with a cutoff is unique and has no charges, and
every link that the Gauss law forces to carry flux costs at least `g²/2 − 2 exp(1) n/g²`.

Lean: `LGT.StrongCoupling.hypercubic_untruncated` (`Examples/StrongCouplingUntruncated.lean`);
`LGT.StrongCoupling.hypercubic_hamiltonianKS`, `LGT.StrongCoupling.hypercubic_hamiltonianZN`,
`LGT.StrongCoupling.exists_isConfiningVacuum_hamiltonianKS`
(`Models/PureFlux/StrongCouplingConfinement.lean`).

Source: extends arXiv:1503.02312, lines 1075–1157 (zeroth order in the magnetic term).

### Two-sided bounds on the string tension

Charges `q` at `x` and `−q` at `y` that are joined by a path of `n` links, none followed twice, cost
at most `(g²/2) q² n`, at every coupling and on every finite lattice, without a cutoff. At strong
coupling, under the condition of the previous entry on a general lattice with at most `m` plaquettes
at a link, the potential of charges `q ≠ 0` at the distance `n` is at least
`(g²/2 − 2 exp(1) m/g²) n`. So for unit charges the energy per link lies in
`[g²/2 − 2 exp(1) m/g², g²/2]`. On `(ℤ/L)^D` with `L ≥ 4` and `g⁴ ≥ 40 exp(1) (D−1)`, `m = 2(D−1)`.

Lean: `LGT.StrongCoupling.minMaxValue_pairCharge_le`, `LGT.StrongCoupling.string_tension_bounds`,
`LGT.StrongCoupling.hypercubic_string_tension` (`Examples/StringTensionUpper.lean`).

Source: extends arXiv:1503.02312, lines 1149–1157.

## The infinite lattice

### Existence and uniqueness of the infinite-volume limit at strong coupling

Let `d ≥ 2` and `g⁴ > 48 exp(1) (d−1)`, without a cutoff. The ground states of all finite sets of
plaquettes of `ℤ^d` converge on the local observables along the directed set of these sets, without
passing to a subsequence and whatever their shape. The limit `ω`

- is invariant under translations and satisfies the Gauss law without static charges;
- is a ground state of the infinite-volume dynamics with the gap `g²/2 − 4 exp(1) (d−1)/g²`;
- has exponentially decaying correlations.

Not proved: uniqueness among ground states with other boundary conditions, and any of this at weaker
coupling.

Lean: `LGT.CompactQED.existsUnique_isInfiniteVolumeLimit_hypercubic`,
`LGT.CompactQED.IsInfiniteVolumeLimit.isGroundState_hypercubic`,
`LGT.CompactQED.IsInfiniteVolumeLimit.translate`,
`LGT.CompactQED.IsInfiniteVolumeLimit.norm_mul_sub_le_hypercubic`
(`Examples/CompactQEDHypercubicLimit.lean`).

Source: for the Euclidean theory by the cluster expansion of Osterwalder and Seiler.

### Exponentially small finite-size effects

Under the same conditions there are `μ > 0` and `C`, dependent on `d` and `g` only, with the
following property. Let a finite set of plaquettes contain all plaquettes with a base point in the
box `|x_κ| ≤ L`, let `ψ` be its ground state, and let `A` be a bounded observable on links with base
points in the box `|x_κ| ≤ R`. Then `|ω(A) − ⟨ψ, A ψ⟩| ≤ C ‖A‖ exp(μR − μL/2)`.

Lean: `LGT.CompactQED.exists_norm_sub_vectorState_le_hypercubic`
(`Examples/CompactQEDHypercubicLimit.lean`).

### Energy density of infinite-volume limits at every coupling

For every `g ≠ 0`, every limit of ground states of finite sets of plaquettes that exhaust `ℤ^d` has
an energy per site equal to the ground state energy density of the cubes.

Lean: `LGT.CompactQED.tendsto_cubeLocalEnergy` (`Examples/CompactQEDEnergyPerSite.lean`).

## Static charges on a finite graph, at every coupling

The results of this section are for the untruncated Hamiltonian with any `g ≠ 0`, unless a condition
on `g` is stated. Charges are divergences of integer fluxes.

### Spectra depend only on the charge modulo integer Laplacians

Adding the integer gradient of `φ : V → ℤ` to a flux shifts all min–max levels of its charge sector
by one constant, the change of the classical electric energy. Every charge sector is related in this
way to the sector of a flux with values in `{0, 1}`. So finitely many sectors determine the spectra
of all sectors up to constants, and all sectors have a gap of at least `Δ` above one ground state if
and only if the sectors of the binary fluxes do.

Not proved: a positive lower bound on the gap across all classes. Their number can grow with the
volume.

Lean: `LGT.CompactQED.minMaxValue_add_gradient` (`Examples/CompactQEDIntegralGradient.lean`),
`LGT.CompactQED.exists_binary_spectrum`, `LGT.CompactQED.all_gaps_iff_binary`
(`Examples/CompactQEDChargeClasses.lean`), `LGT.Lattice.exists_binary_flux`
(`Gauge/BinaryFlux.lean`).

Source: deductions for the Hamiltonian of arXiv:1503.02312, line 726, using graph results of
arXiv:1701.01051, §4 and arXiv:2007.03507, (5.12).

### The static potential less the Coulomb energy

The excess of the static potential over the classical Coulomb energy depends only on the charge
class. It lies between `0` and `g²/8` times the number of links that join vertices of different
parity of some `φ : V → ℤ`. If a binary flux `z` and a potential `φ` satisfy `|2z − ∇φ| ≤ 1` on
every link and `div ∇φ = 2 div z`, the excess for the charge `div z` equals this bound up to `1/g²`
for each plaquette.

Lean: `LGT.CompactQED.exists_binary_correction`, `LGT.CompactQED.exists_cut_bound`,
`LGT.CompactQED.coulombCorrection_half` (`Examples/CompactQEDCoulombCorrection.lean`),
`LGT.Lattice.min_square_eq_max_fluxDual` (`Gauge/QuadraticFlux.lean`).

Source: as in the previous entry.

### A uniform gap with an arbitrarily large flux on one link

On the open `2m × 2m` square at `g = 5` there are charges of magnitude one at every vertex whose
sector has a gap greater than 48 above one ground state, while a central link has the flux `m` with
a probability of at least 0.99. Moving one unit of charge across this link lowers the ground state
energy by at least `25(2m − 1)/2`. In the same way, every link has the classical flux of the charge
pattern with a probability of at least 0.99.

Not proved: a bound on the joint probability, and any statement on screening by mobile matter.

Lean: `LGT.CompactQED.exists_gapped_large_flux`, `LGT.CompactQED.exists_gapped_slab`
(`Examples/CompactQEDSlabGap.lean`), `LGT.CompactQED.release_single_link`
(`Examples/CompactQEDIntegralGradient.lean`).

### Even multiplicity of all levels

Let an integer potential `Φ` have the Laplacian `2q`. Reflection about `∇Φ/2` maps the sector `q` to
itself. If it fixes no class of fluxes under plaquette moves, all eigenvalues of the self-adjoint
Hamiltonian in the sector `q` have even multiplicity. On an `M × N` torus the condition holds if and
only if the flux of `∇Φ` through one of the two seams is odd.

Multiplicities can exceed two. Other mechanisms of degeneracy are not excluded, and no gap above the
ground space is asserted.

Lean: `LGT.CompactQED.hasPairedSpectrum_of_no_fixed` (`Examples/CompactQEDPairing.lean`),
`LGT.CompactQED.no_fixed_iff_seam` (`Examples/CompactQEDTorusPairing.lean`),
`LGT.RectangularTorus.fixed_iff_even` (`Examples/TorusPlaquetteComponents.lean`).

Source: deductions for arXiv:1503.02312, lines 726 and 749–752.

### Which charge classes on a torus have this pairing, and what they cost

A potential with even Laplacian and an odd seam flux exists on the `M × N` torus if and only if `M`
or `N` is even. Then exactly `2^(2 gcd(M, N) − 2)` classes of charges modulo integer Laplacians have
the pairing, and each is represented by a charge with values of magnitude at most 2. The static
potential in such a sector is at least `g² MN/8`, and its excess over the Coulomb energy lies
between `g² MN/8 − MN/g²` and `g² MN/8`. For even `M` and odd `N`, charges of magnitude one that
alternate by columns give an example.

Lean: `LGT.CompactQED.paired_charge_classes`, `LGT.CompactQED.paired_torus`,
`LGT.CompactQED.alternating_columns` (`Examples/CompactQEDTorusPairing.lean`);
`LGT.RectangularTorus.exists_odd_winding_iff` (`Gauge/Lattices/RectangularTorusOddWinding.lean`),
`LGT.RectangularTorus.existsUnique_charge` (`Gauge/Lattices/RectangularTorusCharge.lean`).

Source: the total binary harmonic count before subdivision by winding appears in arXiv:2210.03727,
Appendix B.

### Column charges on a torus

Let `q(x, y) = u(x) − u(x−1)` on the `M × N` torus for an integer field `u` on the columns. All
min–max levels in the sector `q` depend only on `Σ u` and `Σ u²`. Let `W(r)` be the lowest energy of
the neutral states with horizontal flux `−r`, measured from `E₀`. For `u` with values in `{0, 1}`
and `s = Σ u`, the static potential is

`V(s) = min_{0 ≤ r ≤ N} (W(r) + g² (N/2 − r) s)`.

For odd `N` this function of a real variable `s` has a cusp at `s = M/2`:
`V(s) + (g²/2) |s − M/2| ≤ V(M/2)`. For odd `N` and any integer field with `2 Σ u = M`, all levels
have even multiplicity. Only integer `s` are physical, so the cusp concerns the concave
interpolation. No cusp in the thermodynamic limit is asserted.

Lean: `LGT.CompactQED.minMaxBounds_columns_eq` (`Examples/CompactQEDColumns.lean`),
`LGT.CompactQED.columnPotential_binary` (`Examples/CompactQEDWallPotential.lean`),
`LGT.CompactQED.wallPotential_cusp`, `LGT.CompactQED.hasPairedSpectrum_columns`
(`Examples/CompactQEDWallCusp.lean`).

### Excitation energies in column sectors

Suppose `W(r) ≥ σ|r|` for all `r` and `g² |Σ u| ≤ σ`. Then the excitation energies above `E₀(q)` in
the sector of the column charge `q` agree with those of the neutral sector, in order and with
multiplicity, strictly below `σ − g² |Σ u|`. For `g⁴ > 48 exp(1)` the hypothesis holds with
`σ = Mδ`, `δ = g²/2 − 4 exp(1)/g²`. If moreover `g² |Σ u| < Mδ`, the self-adjoint Hamiltonian in the
sector `q` has a gap of at least `min(δ, Mδ − g² |Σ u|)`.

Lean: `LGT.CompactQED.minMaxValue_column_low` (`Examples/CompactQEDColumnSpectrum.lean`),
`LGT.CompactQED.windingCost_strong`, `LGT.CompactQED.isGappedOperator_columns`
(`Examples/CompactQEDWindingTension.lean`).

## Integer-valued Gaussian heights

A positive definite real matrix `A` (the *precision*) gives the weight `exp(−π xᵀA x)` to an integer
vector `x`. In three dimensions the heights live on an arbitrary rectangular box, are zero outside,
and have the weight `exp(−β · energy)` with the energy of the lattice Dirichlet Laplacian. None of
these results gives a spectral gap of a Hamiltonian or a bound on Wilson loops.

### Covariance bound from fifth powers of the Green function

If `|A⁻¹_ij| ≤ C` for all `i, j` and `Σ_j |A⁻¹_ij|⁵ ≤ S` for all `i`, then
`𝔼[(v·x)²] ≤ 16384 (2π)³ exp(8πC) S Σ_i v_i²` for every real `v`.

Lean: `ManyBody.IntegerGaussian.moment_le_of_fifth` (`Net/IntegerGaussian/FifthPower.lean`).

### Uniform susceptibility in three dimensions

For every `β > 0` there is an explicit `C(β)` with `𝔼[(v·x)²] ≤ C(β) Σ_i v_i²` on every box,
whatever its side lengths. In particular the second moment of the total height is at most `C(β)`
times the volume.

Lean: `ManyBody.IntegerGaussian.Box.uniform_susceptibility`,
`ManyBody.IntegerGaussian.Box.total_height` (`Net/IntegerGaussian/Susceptibility.lean`).

### The optimal constant

Fixing heights to zero, or restricting to a part of the sites, does not increase any pair
correlation, for every precision with nonpositive off-diagonal entries. In three-dimensional boxes
the two-point functions have a summable infinite-volume limit `G_β`. The rows of the finite-volume
covariance converge to it in `ℓ¹`, uniformly as the distance to the boundary tends to infinity. The
sum of `G_β` over all separations is the least constant `C` with `𝔼[(v·x)²] ≤ C Σ_i v_i²` on all
boxes.

Not proved: any rate of convergence or exponential decay.

Lean: `ManyBody.IntegerGaussian.covariance_submatrix_le` (`Net/IntegerGaussian/Restrictions.lean`),
`ManyBody.IntegerGaussian.pinned_covariance_le` (`Net/IntegerGaussian/Pinning.lean`),
`ManyBody.IntegerGaussian.Box.summable_correlation` (`Net/IntegerGaussian/IncreasingBoxes.lean`),
`ManyBody.IntegerGaussian.Box.exists_interior`,
`ManyBody.IntegerGaussian.Box.isLeast_susceptibility` (`Net/IntegerGaussian/Interior.lean`).

### Ratios of displaced Gaussian sums

Let `w(k) ≥ 0`, `w(0) > 0`, be the Fourier coefficients of a finite positive measure on the torus.
The ratio `Σ_k exp(−π (k−f)ᵀA(k−f)) w(k) / Σ_k exp(−π kᵀA k) w(k)` is at most the Hellinger affinity
of two wrapped Gaussian laws with covariance determined by `A⁻¹`, displaced by `2f` modulo one. The
bound does not contain `w`.

Lean: `ManyBody.IntegerGaussian.sheet_affinity` (`Net/IntegerGaussian/Sheet.lean`).

### Inequalities of Regev and Stephens-Davidowitz on subgroups

Let `M` be an additive subgroup of `ℤ^ι`, `A` positive definite and
`f_M(x) = Σ_{k ∈ M} exp(−π (k−x)ᵀA(k−x)) / Σ_{k ∈ M} exp(−π kᵀA k)`. Then:

- `f_M(x)² f_M(y)² ≤ f_M(x+y) f_M(x−y)`;
- `f_M ≤ f_{M'}` for `M ≤ M'`, and `f_M` does not increase when `A` increases as a quadratic form;
- two additive restrictions are positively correlated, in particular the events that two sets of
  heights vanish, without an assumption on the signs of the entries of `A`;
- the variance of every linear function is least at zero displacement;
- at zero displacement `𝔼[(u·k)²(v·k)²] ≥ 𝔼[(u·k)²] 𝔼[(v·k)²] + 2 𝔼[(u·k)(v·k)]²`.

The derivative of `f_M` in a scale parameter is computed, and the prefactor printed in the source is
shown to fail on `2ℤ`; see the [note](../paper-gaps/rsd15_covariance_derivative.tex).

Lean: in `Net/IntegerGaussian/`, `ManyBody.IntegerGaussian.subgroupRatio_mul_sq_le`,
`ManyBody.IntegerGaussian.subgroupRatio_mono`, `ManyBody.IntegerGaussian.subgroupRatio_antitone`,
`ManyBody.IntegerGaussian.subgroupMass_correlation`,
`ManyBody.IntegerGaussian.pinnedWeight_correlation`,
`ManyBody.IntegerGaussian.offsetMean_sq_le_variance`,
`ManyBody.IntegerGaussian.offsetMean_sq_mul_sq_ge`,
`ManyBody.IntegerGaussian.hasDerivAt_subgroupRatio_scale`,
`ManyBody.IntegerGaussian.not_hasDerivAt_printed_scale`.

Source: arXiv:1502.04796v3, Theorem 2.1, (4a)–(4e), Corollary 3.2 and Proposition 4.2.

## Villain Wilson integrals on finite complexes

### Spanning sheets and monotonicity

Let `D` be the integer boundary matrix of a finite complex, from faces to links, and let `W_A(J)` be
the normalized Villain `U(1)` Wilson integral of an integer current `J` on the links, where
`exp(−π kᵀA k)` is the weight of an integer face field `k` after Poisson summation. For `J = Dz` it
is the ratio `f_M(z)` of the previous entry for the group `M` of closed integer sheets. It is
positive if and only if `J` is the boundary of an integer sheet. Moreover
`W_A(J)² W_A(K)² ≤ W_A(J+K) W_A(J−K)`, `W_A(J)^(n²) ≤ W_A(nJ)`, and `W_A(J)` does not increase when
`A` increases as a quadratic form.

Lean: `LGT.Villain.wilson_boundary`, `LGT.Villain.wilson_pos_iff` (`Gauge/VillainWilson.lean`),
`LGT.Villain.wilson_mul_sq_le`, `LGT.Villain.wilson_pow_sq_le`, `LGT.Villain.wilson_antitone`,
`LGT.Villain.wilson_inv_mono` (`Gauge/VillainComparison.lean`).

Source: arXiv:2107.04021v2, lines 406–434.

### The spin-wave bound and its case of equality

Every boundary `J` has a unique real filling `d` of least energy `dᵀA d`, and
`W_A(J) ≤ exp(−π dᵀA d)`, with equality if and only if `d` is integral. If `A = (2πβ)⁻¹`, every link
lies in at most `r` faces and every face has at most `s` links, counted with the absolute values of
the entries of `D`, then `W_A(J) ≤ exp(−Σ_e J_e²/(2βrs))`.

Not proved: an area law, an optimal Green function constant, a thermodynamic limit, or a relation to
the Hamiltonian in continuous time.

Lean: `LGT.Villain.exists_isSpinWave_boundary`, `LGT.Villain.IsSpinWave.unique`,
`LGT.Villain.IsSpinWave.wilson_le`, `LGT.Villain.IsSpinWave.wilson_eq_iff`
(`Gauge/VillainProjection.lean`), `LGT.Villain.wilson_le_sq`, `LGT.Villain.wilson_le_perimeter`
(`Gauge/VillainPerimeter.lean`).

## Relaxation of two-dimensional Wilson measures

Here `w` is a positive continuous class function on a compact second countable Hausdorff group `G`,
with `w ≤ R · min w`, and the Gibbs measure on the link variables has a density proportional to
`Π_p w(U_p)`. The *heat bath* resamples every link at rate one from its conditional law given the
other links. Its gap is that of the generator on `L²` of the Gibbs measure. *Entropy tensorization*
with constant `C` means that the relative entropy of a positive continuous density is at most `C`
times the sum of its mean conditional entropies for single links. These are classical reversible
dynamics. They differ from the Kogut–Susskind Hamiltonian beyond first order in `β`.

### Poincaré inequality and entropy tensorization, uniform in the volume

For every `G` and `w` as above, the inverse gap of the heat bath is at most `32 R²` on every
rectangle, for every boundary condition, and at most `64 R³` on every torus with sides `≥ 2`. On the
torus the generator on complex `L²` has a simple eigenvalue `0`, and the rest of its spectrum lies
above `1/(64 R³)`. Entropy tensorizes with the constant `17920 R² (1 + log R)²` on rectangles and
`33280 R³ (1 + log R)²` on tori. An entropy inequality for Haar measure on one link transfers to the
torus with the constant `33280 R⁵ (1 + log R)²`; the one-link inequality is a hypothesis.

Lean: `LGT.PlanarChart.poincare_region`, `LGT.PlanarChart.tensorizes_region`
(`Gauge/PlanarHeatBathGap.lean`), `LGT.PlaquetteBounds.poincare_torus`,
`LGT.PlaquetteBounds.isGappedOperator_torus`, `LGT.PlaquetteBounds.tensorizes_torus`,
`LGT.PlaquetteBounds.entropyOf_torus_of_singleSite` (`Gauge/TorusHeatBathGap.lean`).

See [`mass_gap.md`](../mass_gap.md), section 2.1, for comparisons with arXiv:2610.35286v1, Pei
(2026), and arXiv:2107.01628v3.

### `U(1)` Wilson measure: the heat-bath gap at low temperature

For the weight `exp(β Re U_p)` on the `M × N` torus with `M, N ≥ 2` and every `β ≥ 0`, the heat-bath
gap is at least `exp(−2β)/(10⁸ (1+β))`, and entropy tensorizes with the constant
`2 · 10¹⁰ (1+β)² exp(2β)`. For `β ≥ 52` and `MN ≥ 12` the gap is at most
`30720 (π exp(1))² (1+β)² exp(max(1, 2π²β/(MN)) − 2β)`. Hence `log(rate)/β → −2` when `β → ∞` and
`MN → ∞`, at any relative speed and for any ratio of the sides. This holds for the gap, for the
optimal rate of entropy tensorization and for the modified log-Sobolev rate.

Lean: `LGT.CircleHeatBath.gap_lower`, `LGT.CircleHeatBath.tensorizes`,
`LGT.CircleHeatBath.tendsto_log_gap_of_area`, `LGT.CircleHeatBath.tendsto_log_entropyRate`
(`Examples/CircleHeatBathMixing.lean`), `LGT.CircleHeatBath.gap_upper`
(`Examples/CircleHeatBathTwist.lean`). An approximation that is uniform over all tori, for the
heat-bath and the angular rates: `LGT.CircleHeatBath.uniform_activation`
(`Examples/CircleActivation.lean`).

### `U(1)` Wilson measure: the angular gradient form

Let the Dirichlet form be the sum over the links of the mean squared angular derivatives. For all
`β ≥ 0` and `M, N ≥ 2` its gap is at least `exp(−2β)/(2π² · 10⁸ (1+β))`. For `β ≥ 52`, `MN ≥ 12` it
has an upper bound of the same form as for the heat bath, with a constant that is not computed, and
`log(gap)/β → −2` in the same joint limits. The test functions may be all functions with continuous
angular derivatives or only the gauge-invariant ones.

Not proved: the construction of the Langevin process or of the domain of its generator.

Lean: `LGT.CircleHeatBath.gradient_poincare`, `LGT.CircleHeatBath.gradient_gap_upper`,
`LGT.CircleHeatBath.tendsto_log_gradient_gap` (`Examples/CircleLangevin.lean`).

### Log-Sobolev inequality for von Mises laws

The laws on the circle with a density proportional to `exp(Re(a z))`, `a ∈ ℂ`, satisfy a logarithmic
Sobolev inequality for the angular derivative with the constant `125760`, which does not depend on
`a`.

Lean: `LGT.AngleModel.VonMises.entropy_circle` (`Net/VonMises.lean`).

### Two activation energies for the Villain measure

For the periodic two-dimensional `U(1)` measure with the Villain weight `Σ_k exp(−β(t − 2πk)²/2)` of
the plaquette angle `t`, let `β → ∞` and the number of plaquettes tend to infinity at any relative
speed. Then `log(rate)/β` tends to `−π²/4` for the heat-bath gap and the two entropy rates, and to
`−π²/2` for the gap and the log-Sobolev rate of the angular gradient form.

Lean: `LGT.Villain.tendsto_log_growing_torus_rates` (`Examples/VillainActivation.lean`).

Not proved, here and in the next two entries: prefactors of Eyring–Kramers type. Details are in the
[note on activation energies](../notes/activation.md).

### Activation energies for general single-well costs

Let the weight of a phase be `exp(−β a)`, up to a factor whose logarithm is `o(β)`, where the cost
`a ≥ 0` is continuous on the circle, its sublevel sets are connected, `a(1) = 0`, and its first
angular derivative at `1` vanishes. Neither reflection symmetry nor convexity is assumed. Consider
connected graphs with phases at the vertices, whose number tends to infinity and whose maximal
degree `d` satisfies `log(1+d) = o(β)`, or periodic two-dimensional `U(1)` tori. As `β → ∞`,
`log(rate)/β` tends to

- `−max_t min_{uv=t} (a(u) + a(v))` for the heat-bath gap and the two entropy rates;
- `−max a` for the angular gap and the angular log-Sobolev rate.

For an even convex cost `f` of the angle with `f(0) = f'(0) = 0` the limits are `−2f(π/2)` and
`−f(π)`.

Not proved: an exact formula at fixed size for general single wells.

Lean: `LGT.AngleModel.SingleWell.tendsto_log_growing_rates`,
`LGT.AngleModel.SingleWell.tendsto_log_growing_torus_rates`,
`LGT.AngleModel.ConvexPhase.tendsto_log_growing_rates` (`Examples/PhaseActivation.lean`). The lift
of the phases used in the proof: `LGT.AngleModel.cutAngle_add_of_sublevels`
(`Net/AngularSupports.lean`).

### Fixed graphs, and costs with several wells

On a fixed connected graph with `n ≥ 4` vertices, arbitrary background phases and an even convex
cost of the angle, `log(rate)/β` tends to `−D_2` for the heat-bath rates and to `−D_1` for the
angular rates, with the explicit barriers `D_m` of the [note](../notes/activation.md). On
periodic two-dimensional `U(1)` tori with the number of plaquettes tending to infinity, let the
one-plaquette costs converge uniformly to a continuous cost `a` that has uniform first-order upper
tangents, with any number of wells. Then the angular gap and log-Sobolev rates have the exponent
`min a − max a`.

Not proved: a formula for the heat-bath rates with several wells.

Lean: `LGT.Lattice.tendsto_log_phase_rates_of_scales` (`Gauge/PhaseDepth.lean`),
`LGT.AngleModel.UpperTangents.tendsto_log_torus_oscillation` (`Examples/PhaseActivation.lean`).
