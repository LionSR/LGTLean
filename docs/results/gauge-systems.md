# Gauge systems, links and exact reductions

This page covers the basic objects of Hamiltonian lattice gauge theory, the concrete link spaces,
and the exact reductions that eliminate the gauge field or the matter. A *gauge system* consists of
a finite directed lattice with vertices `V` and links `E`, a gauge group `G` with a matrix
representation `D`, and operators on the links and vertices that transform under independent copies
of `G` at the vertices. Under `k : V → G` a configuration changes by
`g_e ↦ k(src e) g_e k(dst e)⁻¹`. `W_p` is the trace of the holonomy around the plaquette `p`, and
`U_e` is the link variable. A Kogut–Susskind Hamiltonian is a sum of electric terms on links,
magnetic terms on plaquettes, mass terms on vertices and hopping terms along links or paths.
*Untruncated* means that a link carries every flux or every irreducible representation; operators
then act on finitely supported wave functions unless `L²` is mentioned. An identity
`H ∘ W = W ∘ H_eff` says that the map `W` carries the eigenvectors of the reduced Hamiltonian
`H_eff` to eigenvectors of `H`, when `W` is injective. *Min–max values* are the variational
eigenvalues of a Hamiltonian on finitely supported wave functions. All lattices on this page are
finite. Module paths are relative to `LGTLean/`.

## Gauge invariance

### Gauge systems on tensor products

Any choice of matter spaces on the vertices and link spaces on the links, each with its gauge
action, defines a gauge system on the tensor product of all of them.

Lean: `LGT.GaugeSystem.tensor` (`Gauge/TensorSystem.lean`)

### Gauge invariance of the Kogut–Susskind Hamiltonian

For every gauge group and every lattice, each gauge transformation commutes with the Kogut–Susskind
Hamiltonian.

Lean: `LGT.GaugeSystem.KogutSusskind.commute_gauge_hamiltonian` (`Gauge/KogutSusskind.lean`)

Source: arXiv:1409.3085, line 367

### Covariance of Wilson lines

Under a gauge transformation `k`, the Wilson line `W` of a path from `x` to `y` becomes
`D(k(x))⁻¹ W D(k(y))`. Wilson loops and hopping terms along paths are gauge invariant.

Lean: `LGT.GaugeSystem.conj_gauge_wilsonLine`, `LGT.GaugeSystem.conj_gauge_wilsonLoop`,
`LGT.GaugeSystem.conj_gauge_hopping` (`Gauge/WilsonLine.lean`)

Source: arXiv:1409.3085, lines 360–367, 397

## The group-element basis

### The gauge link of an arbitrary group

On the finitely supported functions on `G`, the translations `|h⟩ ↦ |g h⟩` and `|h⟩ ↦ |h g⁻¹⟩` and
the diagonal link variable with entries `D(h)` form a gauge link. For a finite group, the electric
operator of a class function commutes with all translations.

Lean: `LGT.GroupElement.gaugeLink`, `LGT.GroupElement.electric_mem_invariants`
(`Realization/GroupElement.lean`)

Source: arXiv:1409.3085, lines 105–110, `gUh`, `electricp`

### Gauge-invariant states are functions on gauge orbits

In the pure gauge theory a gauge transformation `k` moves the basis state of `g` to that of
`g_e ↦ k(src e) g_e k(dst e)⁻¹`. A state is gauge invariant if and only if its wave function is
constant on gauge orbits.

Lean: `LGT.GroupElement.gauge_tensorBasis`, `LGT.GroupElement.gauge_invariant_iff`
(`Realization/GroupElementGauge.lean`)

Source: arXiv:1409.3085, lines 362–370

### Wilson loops are diagonal

A Wilson loop multiplies a product basis state by the character of the holonomy.

Lean: `LGT.GroupElement.wilsonLoop_tensorBasis` (`Realization/GroupElementWilson.lean`)

Source: arXiv:1409.3085, `HB`, `discmag`

### Pure gauge theory on a ring

Two configurations on a ring are gauge equivalent if and only if their holonomies are conjugate. The
gauge-invariant states are the class functions of the holonomy.

Lean: `LGT.Ring.exists_gaugeAct_eq_iff`, `LGT.Ring.gauge_invariant_iff`
(`Models/PureGauge/Ring.lean`)

Source: arXiv:1409.3085, lines 397, 593–601

### Examples: `ℤ₂` and `D₃`

For `ℤ₂` on the `L × L` torus the plaquette operator multiplies a configuration of signs by the
product of the four signs around the plaquette. The two-dimensional representation of the dihedral
group `D₃` is irreducible, and its character, which gives the eigenvalues of the Wilson loops, is
`2` at the identity, `−1` at the rotations by `±2π/3` and `0` at the reflections.

Lean: `LGT.Z2.plaquette_tensorBasis` (`Examples/Z2Square.lean`), `LGT.D3.commute_rep_iff`,
`LGT.D3.trace_rep` (`Examples/D3.lean`)

Source: arXiv:1409.3085, lines 645–678; see [`docs/examples.md`](../examples.md)

## The flux basis of an abelian group

### Integer flux and flux modulo `M`

The untruncated `U(1)` link has basis states labelled by a flux in `ℤ`, and the link variable raises
the flux by one. The link with flux in `ℤ/M` is the link of `ℤ_M` gauge theory; it needs a character
whose `M`-th power is trivial.

Lean: `LGT.AbelianFlux.integerLink`, `LGT.AbelianFlux.zmodLink` (`Realization/AbelianFlux.lean`)

Source: arXiv:1409.3085, line 375 (`R = −L` for an Abelian group)

### Truncated flux links

The restriction of an abelian link to a set of fluxes is still a gauge link, with the same
transformation laws, so the truncated theories are gauge invariant. If raising the flux leads out of
the set from some flux in it, the truncated link variable is not invertible.

Lean: `LGT.AbelianFlux.cutoffLink`, `LGT.AbelianFlux.not_isInvertible_cutoffLink`
(`Realization/CutoffFlux.lean`)

Source: arXiv:1409.3085, lines 569–573

## The representation basis

### Peter–Weyl basis of a link

For every compact group `G` the functions `√(dim j) D^j_{mn}` form a Hilbert basis of `L²(G)`. The
Fourier transform from the Hilbert sum of the representation blocks to `L²(G)` is unitary. The left
and right translations of the representation basis correspond to the left and right regular
representations on `L²(G)`.

Lean: `LGT.CompactGroup.IrrepFamily.peterWeylBasis`, `LGT.CompactGroup.IrrepFamily.fourier`,
`LGT.CompactGroup.IrrepFamily.linkL2_leftHom`, `LGT.CompactGroup.IrrepFamily.linkL2_rightHom`
(`Realization/CompactFourier.lean`)

Source: arXiv:1409.3085, `Fourier`, lines 93–110

### Spin networks are a Hilbert basis of the gauge-invariant functions

For every compact group and finite lattice, the spin networks form a Hilbert basis of the closed
subspace of gauge-invariant functions in `L²(G^E)`. The basis is indexed by the labellings of the
links by irreducible representations together with an orthonormal basis of intertwiners at every
vertex. The gauge-invariant functions in `L²(G^E)` are the closure of the gauge-invariant finitely
supported wave functions of the representation basis.

Lean: `LGT.CompactGroup.IrrepFamily.spinNetworkHilbertBasis`,
`LGT.CompactGroup.IrrepFamily.exists_hilbertBasis_spinNetwork`
(`Realization/CompactSpinNetwork.lean`),
`LGT.CompactGroup.IrrepFamily.topologicalClosure_map_physical` (`Realization/CompactLatticeL2.lean`)

Source: arXiv:gr-qc/9411007, Lemma `lem2.5` and lines 311–320; arXiv:1409.3085, lines 76–110 and
356–370 (bases and gauge action)

### The `SU(2)` link truncated at spin `1/2`

The link space with the spins `0` and `1/2` carries a gauge link in which
`Tr(U†U) = 2 − (3/2) P_{1/2}`, with `P_{1/2}` the projection onto spin `1/2`. This link is not
invertible.

Lean: `LGT.SU2Half.su2Link`, `LGT.SU2Half.trace_Urev_mul_U`, `LGT.SU2Half.not_isInvertible_su2Link`
(`Realization/SU2Half.lean`)

Source: arXiv:1409.3085, lines 680–748

### The untruncated `SU(2)` link

Let `D` be a representation of `G` by `2 × 2` matrices of determinant one. On the sum of the blocks
of all spins the normalized link variable satisfies `Uᵀ ε U = U ε Uᵀ = ε`, and the reverse link
variable `U'` is its inverse, `U U' = U' U = 1`.

Lean: `LGT.SU2Irreps.sum_eps_U_mul_U`, `LGT.SU2Irreps.sum_eps_U_mul_U'`,
`LGT.SU2Irreps.normCoupling_isInvertible` (`Realization/SU2Normalization.lean`)

Source: arXiv:1409.3085, Propositions 3 and 4, lines 458–493

### Gauge invariance of `SU(2)` theory with fermions

On any finite lattice the untruncated `SU(2)` Kogut–Susskind Hamiltonian with fermions is gauge
invariant, and so is its truncation at every spin cutoff.

Lean: `LGT.SU2Lattice.Untruncated.commute_gauge_hamiltonian`,
`LGT.SU2Lattice.Untruncated.commute_gauge_truncatedHamiltonian`
(`Models/SU2Lattice/Untruncated.lean`)

Source: arXiv:1409.3085, Propositions 3 and 4, lines 458–493; arXiv:1503.02312, lines 2199–2251

### Clebsch–Gordan form of the `SU(2)` link variable

The Fischer inner product on the link space is invariant under left and right translations when `D`
is unitary. In the corresponding orthonormal bases the block of the normalized link variable from
spin `J` to spin `K` has as entries products of two Clebsch–Gordan coefficients, given by Racah's
formula, times `√(dim J/dim K)`.

Lean: `LGT.SU2Irreps.linkInnerHom_leftHom`, `LGT.SU2Irreps.linkInnerHom_rightHom`
(`Realization/SU2FischerInvariance.lean`), `LGT.SU2Irreps.toOrthonormal_normCoupling_U_single`
(`Realization/SU2ClebschGordan.lean`)

Source: arXiv:1503.02312, `USum`, lines 2235–2244; arXiv:1409.3085, Proposition 3, lines 458–483

### The bases of the links and the functions of the gauge field

The Hamiltonian in the basis of the links and the Hamiltonian on functions of the gauge field are
the same operator, up to a unitary map. On a finite lattice:

- `U(1)`, coupling `g ≠ 0`, any static charges `q`: the self-adjoint Hamiltonian on the fluxes with
  divergence `q` is unitarily equivalent to the one on the corresponding states in `L²(U(1)^E)`.
- `SU(2)`, coupling `g² > 0`, any matter that does not enter the Hamiltonian, such as static
  charges: the self-adjoint Hamiltonian on the gauge-invariant states of the spin basis is unitarily
  equivalent to the one on the gauge-invariant states in `L²(SU(2)^E; ℂ^m)`.

Lean: `LGT.StrongCoupling.exists_unitary_hamiltonianKS` (`Examples/FluxPictureU1.lean`),
`LGT.SU2Lattice.Untruncated.exists_unitary_physicalSpinOperator`
(`Models/SU2Lattice/SpinPicture.lean`)

Source: arXiv:1409.3085, arXiv:1511.08426 (for one link, without a proof)

## Strong-coupling states of `SU(2)`

The electric term is `H_E = (g²/2) Σ_e L_e²`, and `L²` has the eigenvalue `j(j+1)` on spin `j`. The
state `|Ω_φ⟩` is the product of a matter state `φ` and the state without flux. The gauge theory is
untruncated and the lattice is any finite lattice.

### Flux tubes are eigenvectors of the electric term

The state `|0⟩` without flux on a link satisfies `L²|0⟩ = 0` and `L² U_{mm'}|0⟩ = (3/4) U_{mm'}|0⟩`.
For a path of length `ℓ` that follows no link twice, in either direction, every entry of its Wilson
line applied to `|Ω_φ⟩` satisfies the eigenvalue equation of `H_E` with eigenvalue `(g²/2)(3/4) ℓ`.
If the factors of `φ` are nonzero, this state is nonzero for `ℓ > 0`, and the diagonal entries are
nonzero for `ℓ = 0` as well.

Lean: `LGT.SU2Lattice.Untruncated.electric_U_linkVacuum`,
`LGT.SU2Lattice.Untruncated.electric_wilsonLine_vacuum` (`Models/SU2Lattice/FluxTube.lean`),
`LGT.SU2Lattice.Untruncated.wilsonLine_vacuum_ne_zero`,
`LGT.SU2Lattice.Untruncated.hasEigenvector_electric_wilsonLine_vacuum`
(`Models/SU2Lattice/FluxTubeNonzero.lean`)

Source: arXiv:1503.02312, lines 1086–1157

### Strings with fermions at their ends

Let the matter state `φ` have a definite fermion number at every vertex. For a path of length `ℓ`
from `x` to `y` that follows distinct links forwards, the string `ψ†_x W ψ_y |Ω_φ⟩` satisfies the
eigenvalue equation of the mass and electric terms. Its energy is that of `|Ω_φ⟩` plus
`m_x − m_y + (g²/2)(3/4) ℓ`.

Lean: `LGT.SU2Lattice.Untruncated.strongCoupling_fermionHopping_vacuum`
(`Models/SU2Lattice/FluxTube.lean`)

Source: arXiv:1503.02312, lines 1086–1157

### Excited loops

A Wilson loop applied to `|Ω_φ⟩` is gauge invariant when `φ` is. For a closed path of length `ℓ`
that follows no link twice, and `φ` with nonzero factors, it is a nonzero eigenvector of `H_E` with
eigenvalue `(g²/2)(3/4) ℓ`. For a plaquette of the square lattice on a rectangle the eigenvalue is
`4 (g²/2)(3/4)`.

Lean: `LGT.SU2Lattice.Untruncated.gauge_wilsonLoop_vacuum`,
`LGT.SU2Lattice.Untruncated.electric_rectanglePlaquette_vacuum` (`Models/SU2Lattice/FluxTube.lean`),
`LGT.SU2Lattice.Untruncated.hasEigenvector_electric_wilsonLoop_vacuum`
(`Models/SU2Lattice/FluxTubeNonzero.lean`)

Source: arXiv:1503.02312, lines 1086–1157

## Staggered fermions

### The Dirac sea

On any lattice, for mass `m ≠ 0`, the states with the energy of the Dirac sea under the staggered
mass term are exactly `|sea⟩ ⊗ φ` with `φ` any state of the links; for `m > 0` this is the ground
space of the mass term. The strong-coupling vacuum of the `SU(2)` chain is the Dirac sea without
flux.

Lean: `LGT.GaugeSystem.tensor_staggeredMass_eq_smul_iff`,
`LGT.GaugeSystem.tensor_staggeredMass_eigenvalue` (`Gauge/DiracSea.lean`), `LGT.SU2Chain.vacuum_eq`
(`Models/SU2Chain/DiracSea.lean`)

Source: Kogut–Susskind 1975 (not in the sources)

### Translation by one site changes the sign of the mass

On a ring of even length, the translation by one site, with a parity twist at the boundary, maps the
Hamiltonian `H(m)` to `H(−m)` and keeps the electric and hopping terms. In the lattice Schwinger
model on a ring, with any background charges, the translation is the cyclic permutation of the
tensor factors.

Lean: `LGT.StaggeredRing.fermionShift_hamiltonian` (`Models/StaggeredRing/Shift.lean`),
`LGT.StaggeredRing.fluxMatter_fermionShift_hamiltonian` (`Models/StaggeredRing/Translation.lean`)

Source: Kogut–Susskind 1975 (not in the sources); arXiv:1305.3765, `eq:Hferm`

## Elimination of the gauge field

### The lattice Schwinger model on an open chain

The Gauss law determines the fluxes from the matter. Let `W` send a matter configuration to the
state with these fluxes.

- `H ∘ W = W ∘ H_eff`, where `H_eff` acts on the matter alone. This holds for fluxes in any additive
  group and any electric energy, in particular for integer flux and the couplings of the source.
- `W` is injective, and every eigenspace of `H_eff` is the preimage under `W` of the eigenspace of
  `H`.
- For integer flux, over a field of characteristic zero, the range of `W` is exactly the subspace on
  which the Gauss law holds.

Lean: `LGT.Schwinger.hamiltonian_comp_embed`, `LGT.Schwinger.embed_injective`,
`LGT.Schwinger.eigenspace_effectiveHamiltonian` (`Models/Schwinger/GaugeElimination.lean`),
`LGT.Schwinger.bccjHamiltonian_comp_embed` (`Models/Schwinger/Source.lean`),
`LGT.Schwinger.gaussLaw_comp_embed`, `LGT.Schwinger.mem_range_embed_of_gaussLaw`
(`Models/Schwinger/GaussLaw.lean`)

Source: arXiv:1305.3765, `eq:H`, `eq:Gaussferm`

### Exactness of the `ℤ_M` truncation on a chain

Let `q_k` be the background charges. If `M > 2 Σ_k (|q_k| + 1)`, which is twice a bound on the flux
that the Gauss law determines, the Schwinger model with flux modulo `M` has on its Gauss-law states
the same effective Hamiltonian as the untruncated `U(1)` model. The electric energy of a flux modulo
`M` is a constant times the square of its representative of least absolute value.

Lean: `LGT.Schwinger.zmodHamiltonian_comp_embed` (`Models/Schwinger/Truncation.lean`)

### The Schwinger model with several species or flavours

On an open chain the elimination `H ∘ W = W ∘ H_eff` holds for any species of matter with definite
charges. For several flavours of fermions `H_eff` is the spin Hamiltonian of the source, including
its signs and strings. The one-body operator `Σ_n ψ†_n Y ψ_n` commutes with `H_eff` when the flavour
matrix `Y` commutes with the mass and hopping matrices.

Lean: `LGT.Schwinger.speciesHamiltonian_comp_speciesEmbed` (`Models/Schwinger/Species.lean`),
`LGT.Schwinger.flavourEffectiveHamiltonian_eq_spin` (`Models/Schwinger/FlavourSpin.lean`),
`LGT.Schwinger.commute_flavourGenerator` (`Models/Schwinger/Flavours.lean`)

Source: arXiv:1611.00705, `spin_hamiltonian_raw`

### Elimination along a spanning tree for every group

Let the lattice be connected with a spanning tree and `G` any group. Let the matter be regular: the
orbit maps `h ↦ ρ(h) m` of its representation `ρ` are combinations of wave functions of a link, as
for fermions and static charges. The gauge-invariant states are in linear bijection with the states
of the matter and of the links outside the tree that are invariant under constant gauge
transformations. On them the Kogut–Susskind Hamiltonian with fermions acts as an explicit reduced
Hamiltonian.

Lean: `LGT.YangMills.physicalEquiv` (`Models/YangMills/GaugeReduction.lean`),
`LGT.YangMills.fermionicHamiltonian_embed` (`Models/YangMills/ReducedHamiltonian.lean`)

Source: arXiv:1805.05190, appendix `app:Elim`, for the open chain; the general lattice is an
extension

### Coulomb energy on a tree

When the lattice is a tree, only the matter remains. On matter states without total charge the
electric energy is `−½ Σ_{v,w} d(v,w) Σ_a Q_v(T_a) Q_w(T_a)`, where `d(v,w)` is the length of the
tree path from `v` to `w`, each link `e` counting its electric coefficient `c_e`. On the open chain
this gives fermions with a Coulomb interaction linear in the distance, for every matrix group with
normalized generators, for instance `SU(N)`.

Lean: `LGT.YangMills.treeElectric_apply_eq_coulomb` (`Models/YangMills/ReducedHamiltonian.lean`),
`LGT.YangMills.fermionHamiltonian_chain` (`Models/YangMills/OpenChain.lean`)

Source: arXiv:1805.05190, appendix `app:Elim`, for the open chain

### Decoupling of two static `SU(2)` charges

Consider `SU(2)` fermions on a tree with static spin-`1/2` charges at two different vertices. After
two explicit transformations the Hamiltonian, on the transforms of the states without total charge,
contains the static charges only through `σ₁ˣ` and `σ₂ᶻ`. The transformed Hamiltonian commutes with
`σ₁ˣ`; it commutes with `σ₂ᶻ` on the states with an even number of fermions, which include the
states without total charge.

Lean: `LGT.YangMills.staticDecoupled_apply`, `LGT.YangMills.commute_staticDecoupled_σ₁`,
`LGT.YangMills.staticDecoupled_σ₂` (`Models/YangMills/StaticFermions.lean`)

Source: arXiv:1805.05190, lines 347–444

### Compact QED on the torus in plaquette variables

On the `L × L` torus, the divergence-free fluxes, with values in any additive commutative group, are
the curls of height functions on the plaquettes plus the fluxes of two loops that carry the winding
numbers. In every sector of static charges and windings, the Hamiltonian
`(g²/2) Σ_e E_e² + (1/2g²) Σ_p (2 − U_p − U_p†)` is the plaquette Hamiltonian on wave functions of
the heights modulo constants, with an explicit Coulomb energy. The global constraint and the Coulomb
energy printed in the source are corrected.

Lean: `LGT.SquareTorus.isDivergenceFree_iff` (`Gauge/Lattices/SquareTorusHeight.lean`),
`LGT.CompactQED.hamiltonianKS_comp_sectorInclusion` (`Examples/CompactQEDTorus.lean`)

Source: arXiv:2006.10038, appendix `appformulation`, corrected

### Compact QED with several flavours of fermions

On any finite lattice, for given static charges:

- If every charge distribution of total charge zero is the divergence of an integer flux, as on a
  connected lattice, the Gauss law is eliminated exactly, `H ∘ W = W ∘ H_eff`, where `H_eff` acts on
  the fermion configurations and the divergence-free fluxes. The states that satisfy the Gauss law
  are the images of the states of total charge zero.
- `Σ_x ψ†_x Y ψ_x` commutes with `H` whenever the flavour matrix `Y` commutes with the chemical
  potentials.
- The electric energy of a variational state `g(θ) Λ(U(θ)) Φ`, with `g` real, `U` unitary and `Φ` a
  unit vector of the fermions, is the electric energy of `g` plus a term that contains the
  derivatives of `U` weighted by `g²`. The functions must be differentiable and the two integrands
  integrable.

Lean: `LGT.CompactQED.fermionHamiltonian_comp_closedEmbed`,
`LGT.CompactQED.commute_flavourGenerator` (`Models/FluxMatter/CompactQEDFlavours.lean`),
`LGT.SpeciesMatter.mem_range_closedEmbed_iff` (`Models/FluxMatter/ClosedFluxElimination.lean`),
`LGT.FermionFock.integral_electric` (`Realization/FermionVariation.lean`)

Source: arXiv:2304.05916

## Elimination of the matter

### Hard-core matter in `U(1)` theory

On any lattice without links from a vertex to itself, the Gauss law determines the occupations from
the integer fluxes. Let `W'` send a flux configuration whose Gauss charges are all `0` or `1` to the
state with these occupations. Then `H ∘ W' = W' ∘ H'`, where `H'` acts on the gauge field alone and
includes the plaquette terms. Over a field of characteristic zero the range of `W'` is exactly the
Gauss-law subspace.

Lean: `LGT.FluxMatter.hamiltonian_comp_embedFlux` (`Models/FluxMatter/MatterElimination.lean`),
`LGT.FluxMatter.mem_range_embedFlux_of_gaussLaw` (`Models/FluxMatter/GaussLaw.lean`)

Source: arXiv:1905.00652, lines 299–400

### `ℤ₂` gauge theory with fermions as a spin system of its links

On any finite lattice without links from a vertex to itself, the states of `ℤ₂` gauge theory with
fermions that satisfy the Gauss law are the isometric image of the space of the link qubits, and the
Hamiltonian becomes one of the links alone. For staggered fermions on the `M × N` torus, with `M`
and `N` even, there is an isometry from `2MN` qubits onto the gauge-invariant states that carries an
explicit Pauli Hamiltonian, plus a constant, to the fermionic Hamiltonian. This covers all sectors
of the torus without a further constraint on the qubits.

Lean: `LGT.FluxMatter.fermionicHamiltonian_comp_z2Embed`, `LGT.FluxMatter.mem_range_z2Embed_iff`
(`Models/FluxMatter/Z2FermionElimination.lean`), `LGT.Z2Fermion.exists_spin_equivalence`
(`Examples/Z2Square/FermionSpinHamiltonian.lean`)

Source: arXiv:2206.08909, lines 118–256, with the sign of the magnetic term corrected

### The global transformation that eliminates fermionic matter

Let `P_ℓ` be commuting sign operators on the links such that every link variable on `ℓ` anticommutes
with `P_ℓ` and commutes with the other `P`. Two kinds of auxiliary modes are attached to the
lattice; `c_x` is the Majorana mode at the vertex `x`, and `f_ℓ` are the modes of type II on the
links. Each vertex has a unitary `𝒰_x`, determined by an order of its links. On any finite lattice
the `𝒰_x` commute, and conjugation by `𝒰 = ∏_x 𝒰_x` sends an operator `w` on the link `ℓ` from `x`
to `y` to `i ξ (1 − 2 f_ℓ f_ℓ†) c_x w c_y`, with `ξ` a product of operators `P` on links at `x` and
`y`. In the order of the source, horizontal and vertical links have the sign factors `ξ_h` and
`ξ_v`.

Lean: `LGT.FermionElimination.Setup.globalConj`, `LGT.FermionElimination.Setup.commute_vertexUnit`,
`LGT.FermionElimination.Setup.globalConj_linkOp`, `LGT.FermionElimination.Setup.urtrans_hor`,
`LGT.FermionElimination.Setup.urtrans_vert` (`Reduction/FermionElimination/Global.lean`)

Source: arXiv:1805.05347, `Ulocdef`, `Urtrans`, `sgnfactors` (lines 222–255)

### Transformed plaquettes and mesons

On the vacuum `Ω` of the modes of type II, in the bulk of the square lattice:

- A plaquette term and its adjoint are multiplied by the sign operator `ξ_p = P_a P_b P_e P_f` of
  Fig. 2d.
- A horizontal meson operator `ψ†_x U_1 ⋯ U_L ψ_y` with `L ≥ 1` links becomes
  `−i^L ξ η†_x U_1 ⋯ U_L η_y`, with `η†_x = ψ†_x c_x`, `η_y = c_y ψ_y` and `ξ` the product of the
  operators `P` of Fig. 2e.

Both hold for any conjugation with the link transformation law above, and in particular for the
conjugation by `𝒰`.

Lean: `LGT.FermionElimination.plaquette_transform`,
`LGT.FermionElimination.plaquette_adjoint_transform`
(`Reduction/FermionElimination/Plaquette.lean`), `LGT.FermionElimination.meson_transform`
(`Reduction/FermionElimination/Meson.lean`), `LGT.FermionElimination.Setup.globalConj_plaquette`,
`LGT.FermionElimination.Setup.globalConj_meson` (`Reduction/FermionElimination/GlobalTerms.lean`)

Source: arXiv:1805.05347, `HBtr`, `mestr` (lines 294–316)

### Transformed loops and strings on arbitrary paths

On `Ω`, conjugation by `𝒰` multiplies the Wilson loop of any closed path, and the string of any open
path with its end fermions replaced by `η†_x` and `η_y`, by an explicit scalar and a product of
operators `P`. The scalar depends on the length, on the number of links followed backwards and on
the orders of the links at the vertices. Special cases are plaquettes and strings at the boundary of
the lattice, vertical strings, and hopping terms along paths through distinct vertices.

Lean: `LGT.FermionElimination.Setup.globalConj_wilsonLoop`,
`LGT.FermionElimination.Setup.globalConj_string`,
`LGT.FermionElimination.Setup.globalConj_plaquette_of_order`
(`Reduction/FermionElimination/GeneralTerms.lean`),
`LGT.FermionElimination.Setup.globalConj_string_of_order`,
`LGT.FermionElimination.Setup.globalConj_wilsonLoop_path`,
`LGT.FermionElimination.Setup.globalConj_hopping_of_injective`
(`Reduction/FermionElimination/PathTerms.lean`), `LGT.FermionElimination.Setup.globalConj_vertMeson`
(`Reduction/FermionElimination/GlobalTerms.lean`)

Source: arXiv:1805.05347, `Urtrans`, `HBtr`, `mestr`; Wilson loops, vertical and boundary strings
are extensions

## Dualities and topological ground spaces

The `ℤ₂` gauge Hamiltonian is `κ Σ_e (1 − X_e) − β Σ_p W_p`, with `X_e` the flip of the link `e`.

### `ℤ₂` gauge–Higgs theory and the toric code

On any finite graph the circuit of CNOT gates from every vertex to its incident links turns the
Gauss law into `σˣ_v = 1`. It sends the gauged product state to `|+⟩^{⊗V}` times the toric code
state, up to the factor `2^{−|V|}`, with the states `|+⟩ = |0⟩ + |1⟩` not normalized and the toric
code state the sum over all `s ∈ ℤ₂^V` of the link configuration with the differences of `s`. The
filtered states of the source are sent to `|+⟩^{⊗V}` times the toric code state with filters acting
on the links.

Lean: `LGT.Z2GaugeHiggs.gaussLaw_iff`, `LGT.Z2GaugeHiggs.cnot_gaugeAverage_vacuum`,
`LGT.Z2GaugeHiggs.cnot_filtered` (`Examples/Z2GaugeHiggs.lean`)

Source: arXiv:1407.1025, lines 249–265

### Wegner duality on the open rectangle

The duality map intertwines the `ℤ₂` gauge Hamiltonian with a transverse-field Ising Hamiltonian on
the plaquettes. Its range is the gauge-invariant subspace whenever every configuration of plaquette
fluxes occurs and every flat configuration is a pure gauge. On the open rectangle the
gauge-invariant eigenvalues are exactly the eigenvalues of the Ising Hamiltonian.

Lean: `LGT.Z2.hamiltonian_comp_dualityMap`, `LGT.Z2.range_dualityMap`,
`LGT.Z2.rectangle_exists_physical_eigenvector_iff` (`Examples/Z2Square/Duality.lean`)

Source: Wegner 1971; Kogut, RMP 51 (1979) (not in the sources)

### Wegner duality on the torus

On the `L × L` torus there are four duality maps, one for each pair of signs. Each intertwines the
`ℤ₂` gauge Hamiltonian with an Ising Hamiltonian with twisted boundary conditions. Together, on the
Ising states with `Π_p σᶻ_p = 1`, they give a linear equivalence with the gauge-invariant subspace.
The gauge-invariant eigenvalues are the eigenvalues of the four twisted Ising Hamiltonians on these
states.

Lean: `LGT.Z2.hamiltonian_comp_torusDualityMap`, `LGT.Z2.torusDualityEquiv`,
`LGT.Z2.torus_exists_physical_eigenvector_iff` (`Examples/Z2Square/TorusDuality.lean`)

Source: Wegner 1971; Kogut, RMP 51 (1979); Kitaev 2003 (not in the sources)

### Wilson and 't Hooft loops on the `ℤ₂` torus

On the four gauge-invariant ground states of the toric code on the `L × L` torus, the 't Hooft loops
shift the windings. Two Wilson loops and two 't Hooft loops act as the Pauli operators
`Z₁, Z₂, X₁, X₂` of two qubits, and a subspace of the ground space invariant under these four loops
is zero or the whole ground space. The range of each twisted duality map is the joint eigenspace of
the 't Hooft loops in the gauge-invariant subspace.

Lean: `LGT.Z2.tHooftLoop_toricCodeGroundBasis`, `LGT.Z2.eq_bot_or_eq_toricCodeGroundSpace`,
`LGT.Z2.range_torusDualityMap` (`Examples/Z2Square/TorusLoops.lean`)

Source: arXiv:1407.1025, lines 249–283; Kitaev 2003 (not in the sources)

### Tensor network states of the toric code on the checkerboard torus

The gauge-invariant ground space of the `ℤ₂` gauge theory on the checkerboard torus has dimension
four. The four closures of TNLean's toric-code projected entangled pair tensor form a basis of it.

Lean: `LGT.Z2.finrank_checkerboardGroundSpace`, `LGT.Z2.checkerboardGroundBasis`
(`Examples/PEPS/ToricCodeTorusDimension.lean`)

Source: arXiv:1407.1025, lines 249–283; Kitaev 2003 (not in the sources)

### Ground space of the quantum double

For a finite gauge group, the gauge-invariant ground states of the quantum double are the states
whose wave function vanishes off the flat configurations and is constant on gauge orbits. On the
`L × L` torus, `L ≥ 1`, the dimension of this space is the number of commuting pairs in the group up
to simultaneous conjugation. For `D₃` it is `8`.

Lean: `LGT.GroupElement.mem_quantumDoubleGroundSpace_iff` (`Models/PureGauge/QuantumDouble.lean`),
`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace` (`Models/PureGauge/QuantumDoubleTorus.lean`),
`LGT.D3.finrank_quantumDoubleGroundSpace` (`Examples/D3QuantumDouble.lean`)

Source: arXiv:1409.3085, `mag`; `discmag` (lines 594–599); lines 603–605 for finite groups;
degeneracy: Kitaev 2003 (not in the sources)

### The magnetic Hamiltonian has the quantum double ground space

Let the gauge group be finite, `β > 0`, and `D` a unitary representation whose character attains its
dimension only at the identity; for unitary representations this means that `D` is faithful. The
gauge-invariant eigenspace of `−β Σ_p (W_p + W_p†)` at its least eigenvalue is the ground space of
the quantum double.

Lean: `LGT.GroupElement.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian`,
`LGT.GroupElement.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_injective`
(`Models/PureGauge/MagneticGroundSpace.lean`)

Source: arXiv:1409.3085, lines 586–605

## Approximations of compact QED

Here the Hamiltonian is `H = (g²/2) Σ_e E_e² − (1/2g²) Σ_p (U_p + U_p†)`.

### Dynamics of the `ℤ_N` theory

Let every plaquette have net flow at most one in absolute value through every link, and let `g` be
fixed. Take the electric term of the `ℤ_N` Hamiltonian with the coupling `λ = g²/δ²`, `δ = 2π/N`;
the source leaves this scaling unstated. As `N → ∞`, the time evolution of the `ℤ_N` theory, with
the constant `λ|E|` added to its Hamiltonian, converges to that of compact QED for every state and
every time. States are compared by restriction to the fluxes in `(−N/2, N/2]`.

Lean: `LGT.ZNLimit.tendsto_evolution_hamiltonianZN` (`Examples/ZNLimitEvolution.lean`)

Source: arXiv:1503.02312, lines 856–868

### The spin-gauge model converges to compact QED

Replace every link by an angular momentum `ℓ`, with link variable `L₊/√(ℓ(ℓ+1))`. Let `g ≠ 0`, let
the plaquettes follow no link twice, and consider a set of fluxes preserved by `H`, for example
those with given static charges. As `ℓ → ∞`:

- every eigenvalue, counted with multiplicity, and the gap differ from those of compact QED by
  `O(1/ℓ²)`;
- if the first `n + 1` eigenvalues of compact QED are separated from the others, the projections
  onto the corresponding eigenvectors converge in norm with error `O(1/ℓ)`.

The gap statement applies to the hypercubic torus `(ℤ/L)^D` with `L ≥ 4`, without charges. The
constants may depend on the lattice, on `g`, on the set of fluxes and on the number of the
eigenvalue.

Lean: `LGT.SpinGauge.isBigO_eigenvalue_sub`, `LGT.SpinGauge.isBigO_gap_sub`,
`LGT.SpinGauge.isBigO_spanProjection_sub`, `LGT.SpinGauge.hypercubic_gap`
(`Examples/SpinGaugeLimit.lean`)

Source: model: arXiv:1503.02312, lines 1871–1898, where the matrix elements are said to approach
those of compact QED for small flux; the convergence of the spectrum is not in the source

### Compact QED from a Gauss-law penalty on spins

Put a spin of any size on every link and add finite-dimensional matter, with a penalty `λ Σ_v G_v²`
for violations of the Gauss law. The effective Hamiltonian of second order on the gauge-invariant
states is given explicitly: a diagonal energy, plaquette terms, diagonal corner terms, and hopping
and link terms. The lattice is finite, and its plaquettes are determined by their ordered pairs of
opposite corners; the formula assumes that no two links have the same pair of ends, the error bound
that no link joins a vertex to itself. Let the diagonal energy lie in `[0, d]`, and let `v` be an
explicit bound on the perturbation with `4v ≤ λ`. Each eigenvalue `μ_j` of the effective Hamiltonian
with `2(μ_j + v) ≤ λ` is within

`2v³/λ² + (2v²/λ²)(μ_j + v²/λ) + d v²/(4λ²)`

of the corresponding low eigenvalue of the full Hamiltonian, counted with multiplicity.

Lean: `LGT.PenaltySpin.coe_effective_apply`, `LGT.PenaltySpin.abs_eigenvalues_sub_le`
(`Examples/PenaltySpinSpectrum.lean`)

Source: arXiv:1204.6574, 1208.4299, three coefficients corrected

## String breaking

### Static charges in the abelian Higgs model

Let `E(q)` be the lowest min–max value of the abelian Higgs Hamiltonian with kinetic energy
`(1/2R²) Σ_v Q_v²` of the matter, in the sector of static charges `q : V → ℤ`. On every finite
lattice and for all couplings, `E(q) ≤ E(0) + Σ_v q_v²/(2R²)`. Hence static charges `q` at `x` and
`−q` at `y` cost at most `q²/R²`, independently of the distance between `x` and `y`.

Lean: `LGT.HiggsStringBreaking.minMaxValue_chargeSector_le`,
`LGT.HiggsStringBreaking.minMaxValue_pairCharge_le` (`Examples/HiggsStringBreaking.lean`)

Source: not in the sources; the Hamiltonian is arXiv:1702.05492, `eq:my_Hamiltonian`
