# LGTLean

A Lean 4 formalization of lattice gauge theory in the Hamiltonian formulation:
Kogut–Susskind models on finite lattices, their Gauss laws and gauge-invariant
subspaces, the exact reductions that eliminate the gauge field or the matter
field, and the gauge-invariant tensor network states built on them. It follows
the line of work of Zohar, Burrello, Bañuls, Cirac and coauthors.

LGTLean is built on [TNLean](https://github.com/LionSR/TNLean) (matrix product
states and projected entangled pair states) and, through it, on
[QICLean](https://github.com/LionSR/QICLean) (many-body systems, Hamiltonians,
channels) and Mathlib.

## Take part

Anyone can add a proof, with or without AI. [mission.yaml](mission.yaml) lists
what to read first, the theorems to prove next and an open problem. Agents start with [AGENTS.md](AGENTS.md).

## Scope

- **In scope.** Finite lattices. Gauge groups that are finite, or compact with
  link spaces taken in the flux or representation basis: `U(1)` with flux
  labels in `ℤ`, `SU(2)` with labels `(j, m, n)`. Operators act on finitely
  supported wave functions, so the untruncated Hamiltonian, the Gauss law and
  the reductions are statements of algebra. Truncations are treated afterwards,
  as compressions of the untruncated model.
- **Planned.** Gaps uniform in the volume, the analytic theory of the
  untruncated Hamiltonian on `L²` of the gauge group, infinite volume, the
  Euclidean formulation and the continuum limit. Nothing here is formalized yet;
  the target theorems are in [`docs/mass_gap.md`](docs/mass_gap.md). The mass
  gap of the four-dimensional continuum theory is open and is not claimed.

## Layout

| Layer | Directory | Content | May import |
|-------|-----------|---------|------------|
| **Net** | `LGTLean/Net/` | Nets of local algebras (`ManyBody.LocalNet`), interactions on them, commuting site algebras (`ManyBody.SiteAlgebras`), the net of matrix algebras | Mathlib, QICLean |
| **Gauge** | `LGTLean/Gauge/` | Lattices, link and matter structures, the gauge group and its action, Wilson lines, the Kogut–Susskind interaction, gauge invariance | Net |
| **Rep** | `LGTLean/Rep/` | Representations of the observable algebra, the gauge-invariant subspace, sectors, intertwiners | Gauge |
| **Realization** | `LGTLean/Realization/` | Concrete link and matter algebras: finite groups, the flux basis of an abelian group, the representation basis of `SU(2)`, spins and hard-core bosons | Rep |
| **Reduction** | `LGTLean/Reduction/` | Elimination of the gauge field and of the matter field, dualities, truncations | Realization |
| **Models** | `LGTLean/Models/` | One directory for each model | Reduction |
| **States** | `LGTLean/States/` | Gauge-invariant matrix product states and projected entangled pair states, the gauging map | all of the above, TNLean |

Only `Net` and `States` may import QICLean and TNLean modules directly;
nothing below `States` imports TNLean. `Net` mentions no gauge theory and is
meant to move to QICLean once its interface is settled.

The architecture, the conventions, the staged plan with its sources and the
current status are in [`docs/plan.md`](docs/plan.md). Reading notes on the
sources are in `docs/sources/`.

## Main results so far

| Statement | Declaration | Source |
|-----------|-------------|--------|
| Gauge invariance of the Kogut–Susskind Hamiltonian, for any gauge group and any lattice | `LGT.GaugeSystem.KogutSusskind.commute_gauge_hamiltonian` | arXiv:1409.3085, line 367 |
| Covariance of Wilson lines; Wilson loops and hopping terms are gauge invariant | `LGT.GaugeSystem.conj_gauge_wilsonLine`, `conj_gauge_wilsonLoop`, `conj_gauge_hopping` | arXiv:1409.3085, lines 360–367, 397 |
| The gauge link in the group-element basis, for any group; electric terms from class functions | `LGT.GroupElement.gaugeLink`, `electric_mem_invariants` | arXiv:1409.3085, lines 105–110, `gUh`, `electricp` |
| In the group-element basis a gauge transformation moves basis states by `g_e ↦ k(src) g_e k(dst)⁻¹`, and a state is gauge invariant iff its wave function is constant on gauge orbits | `LGT.GroupElement.gauge_tensorBasis`, `gauge_invariant_iff` | arXiv:1409.3085, lines 362–370 |
| On a ring, configurations are gauge equivalent iff their holonomies are conjugate; gauge-invariant states are the class functions of the holonomy | `LGT.Ring.exists_gaugeAct_eq_iff`, `LGT.Ring.gauge_invariant_iff` | arXiv:1409.3085, lines 397, 593–601 |
| In the group-element basis a Wilson loop is diagonal, with the character of the holonomy as eigenvalue | `LGT.GroupElement.wilsonLoop_tensorBasis` | arXiv:1409.3085, `HB`, `discmag` |
| The untruncated link of integer flux (`U(1)`) and the link of flux modulo `M` (`ℤ_M`) | `LGT.AbelianFlux.integerLink`, `zmodLink` | arXiv:1409.3085, line 375 |
| Truncated links in the flux basis are gauge links (not invertible, with the transformation laws), so truncated theories are gauge invariant | `LGT.AbelianFlux.cutoffLink`, `not_isInvertible_cutoffLink` | arXiv:1409.3085, lines 569–573 |
| A gauge system on the tensor product of any matter and link spaces | `LGT.GaugeSystem.tensor` | |
| Elimination of the gauge field in the lattice Schwinger model on an open chain: `H ∘ W = W ∘ H_eff` | `LGT.Schwinger.hamiltonian_comp_embed`, `bccjHamiltonian_comp_embed` | arXiv:1305.3765, `eq:H` |
| `W` is injective, and the eigenspaces of `H_eff` are the preimages of those of `H` | `LGT.Schwinger.embed_injective`, `eigenspace_effectiveHamiltonian` | |
| The range of `W` is exactly the subspace on which the Gauss law holds | `LGT.Schwinger.gaussLaw_comp_embed`, `mem_range_embed_of_gaussLaw` | arXiv:1305.3765, `eq:Gaussferm` |
| The `ℤ_M` truncation is exact for `M` large | `LGT.Schwinger.zmodHamiltonian_comp_embed` | |
| Elimination of hard-core matter in the `U(1)` theory on any lattice, with plaquette terms: `H ∘ W' = W' ∘ H'`, and the range of `W'` is exactly the Gauss-law subspace | `LGT.FluxMatter.hamiltonian_comp_embedFlux`, `mem_range_embedFlux_of_gaussLaw` | arXiv:1905.00652, lines 299–400 |
| Examples: `ℤ₂` on the square torus (plaquette eigenvalues `±1`); the dihedral group `D₃` (irreducible two-dimensional representation, three conjugacy classes, Wilson-loop eigenvalues `2, −1, 0`) | `LGT.Z2.plaquette_tensorBasis`, `LGT.D3.commute_rep_iff`, `LGT.D3.trace_rep` | arXiv:1409.3085, lines 645–678; `docs/examples.md` |
| A local symmetry of a matter matrix product state fixes its tensor (normal tensors) | `LGT.MPS.twisted_eq_of_site_invariant` | arXiv:1708.00362, Theorem 1 |
| A local symmetry of a normal gauge-field matrix product state acts on `B` by a unitary projective virtual representation: `R(g)·B = B X(g)`, `L(g)·B = X(g)⁻¹ B` | `LGT.MPS.exists_unitary_projectiveRepresentation_of_gauge_invariant`, `exists_gl_of_pair_invariant` | arXiv:1708.00362, Theorem 2 (`thm:OnlyFieldGaugeGroup`), `thm:InvFieldTensor`; normal tensors only |
| A local symmetry of a matter–gauge matrix product state with `AB`, `BA` normal: `R(g)·B = B X(g)`, `L(g)·B = Y(g)⁻¹ B`, `C(g)·A = X(g)⁻¹ A Y(g)`, with `X`, `Y` unitary projective representations | `LGT.MPS.exists_unitary_projectiveRepresentation_of_matter_gauge_invariant`, `exists_virtual_of_local_invariant` | arXiv:1708.00362, Theorem 3 (`thm:VirtualGroupTrans`) |
| Elementary blocks of the gauge-field tensor: `B` vanishes unless the virtual representations match the physical ones, and is then `B^{m,n} = c \|m⟩⟨n\|`; the sector structure of a normal `B` | `LGT.MPS.eq_zero_or_equiv_of_elementaryBlock`, `exists_eq_smul_single_of_elementaryBlock_of_unitary`, `exists_sector_equiv`, `exists_sector_contragredient_equiv` | arXiv:1708.00362, `prop:ElemBBlock`, `prop:BstructGeneral` |
| Gauge-field matrix product state in canonical form with a local symmetry: every block transforms by its own unitary projective representation, `X = ⊕_j ⊕_q X_j`, with no permutation of the blocks; the block structure of each block | `LGT.MPS.toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant`, `IsBNTExpansion.basis_exists_sector_equiv` | arXiv:1708.00362, Theorem 2 (`thm:OnlyFieldGaugeGroup`), `thm:InvFieldTensor`, `prop:BstructGeneral`; left-canonical BNT presentation |
| The `SU(2)` link truncated at `J_max = ½` is a gauge link; `Tr(U†U) = 2 − (3/2) P_{½}`; it is not invertible | `LGT.SU2Half.su2Link`, `trace_Urev_mul_U`, `not_isInvertible_su2Link` | arXiv:1409.3085, lines 680–748 |
| The untruncated `SU(2)` link over all spins, on homogeneous polynomials: `Uᵀ ε U = U ε Uᵀ = ε` and `U U' = U' U = 1`; the untruncated and truncated Kogut–Susskind Hamiltonians with fermions on any lattice are gauge invariant | `LGT.SU2Irreps.sum_eps_U_mul_U`, `sum_eps_U_mul_U'`, `normCoupling_isInvertible`; `LGT.SU2Lattice.Untruncated.commute_gauge_hamiltonian`, `commute_gauge_truncatedHamiltonian` | arXiv:1409.3085, Proposition 3, lines 460–493; arXiv:1503.02312, lines 2199–2251 |
| The untruncated `SU(2)` link in the representation basis is the link of the sources: the Fischer inner product is `SU(2)`-invariant, and entry by entry the blocks are the Clebsch–Gordan coefficients of Racah's formula times `√(dim J/dim K)` | `LGT.SU2Irreps.linkInnerHom_leftHom`, `linkInnerHom_rightHom`, `toOrthonormal_normCoupling_U_single` | arXiv:1503.02312, `USum`, lines 2235–2244; arXiv:1409.3085, Proposition 3, lines 458–483 |
| Strong coupling of untruncated `SU(2)` on any lattice: `L²\|0⟩ = 0`, `L² U\|0⟩ = ¾ U\|0⟩`; the flux tube along a path following no link twice has `H_E`-eigenvalue `(g²/2)·¾·length`; the fermion string; a Wilson loop on the vacuum is gauge invariant, with energy `4·(g²/2)·¾` for a plaquette | `LGT.SU2Lattice.Untruncated.electric_U_linkVacuum`, `electric_wilsonLine_vacuum`, `strongCoupling_fermionHopping_vacuum`, `gauge_wilsonLoop_vacuum`, `electric_rectanglePlaquette_vacuum`; these states are nonzero eigenvectors: `wilsonLine_vacuum_ne_zero`, `hasEigenvector_electric_wilsonLine_vacuum`, `hasEigenvector_electric_wilsonLoop_vacuum` | arXiv:1503.02312, lines 1086–1157 |
| `ℤ₂` gauge–Higgs model on any finite graph: the CNOT circuit turns the Gauss law into `σ^x_v = 1`; the gauged product state is `|+⟩^{⊗V} ⊗` the toric code; the filtered states | `LGT.Z2GaugeHiggs.gaussLaw_iff`, `cnot_gaugeAverage_vacuum`, `cnot_filtered` | arXiv:1407.1025, lines 249–265 |
| Gauge transformations at one matter site fix a matter–gauge matrix product state; the virtual Gauss law gives the lattice Gauss law | `LGT.MPS.trace_triple_invariant`, `trace_triple_gaussLaw` | arXiv:1708.00362, Definition 4, `eq:GaussLaw2` |
| Examples of arXiv:1708.00362: the `D₁₀` local symmetry without a global one, the Clebsch–Gordan tensor (symmetric, injective, orthonormal), the `SU(2)` Gauss law | `LGT.D10.physical_A`, `not_global_A`, `not_symmetric_B`; `LGT.ClebschGordan.physical`, `span_eq_top`; `LGT.SU2Gauss.gaussLaw` | arXiv:1708.00362, lines 2339–2693 |
| Plaquettes from a Gauss-law penalty with an error per hop independent of the lattice size: `λ Σ_v G_v² + V` is unitarily equivalent, up to `300 \|κ\| z² J³/λ²`, to `λ Σ_v G_v² + T` with `T = -(λc)⁻¹ P V² P` on the gauge-invariant subspace; for a `ℤ_m` Gauss law the ground energies agree at every size | `LGT.GaussPenaltyUniform.LocalHops.exists_isometry`, `eigenvalues_le_effectiveOn`, `LGT.PenaltyPlaquette.exists_isometry_box`, `LGT.PenaltyTranslation.abs_sub_le_of_isLeast_lattice` | arXiv:1503.02312, `eq:HG`, lines 1749–1834 (no error bound there); method of arXiv:1105.0675, lines 1799–2145 |
| Strong-coupling gap of compact QED: without charges the energies of `H_E` are `g²/2 Σ_e l_e²` over divergence-free integer fluxes, the vacuum is the unique ground state, and on the `L × L` torus (`L ≥ 4`) the gap is exactly `2g²`, attained by the plaquette | `LGT.StrongCouplingU1.exists_eigenvector_iff`, `electric_eq_zero_iff`, `isLeast_strongCoupling_gap` | arXiv:1503.02312, lines 1075–1132 |
| `ℤ₂` strong coupling: the gauge-invariant spectrum is `2κ\|c\|` over closed fluxes, the vacuum is unique, the gap on the `L × L` torus is `8κ` for `L ≥ 4` | `LGT.Z2.exists_physical_eigenvector_iff`, `electricHamiltonian_eq_zero_iff`, `strongCoupling_gap`, `strongCoupling_plaquette` | arXiv:1503.02312, lines 1075–1157 |
| `ℤ₂` gap with the plaquette term, uniform in the size: for `\|β\| ≤ (2/5)κ` the gauge-invariant ground state of `κ Σ_e (1 − X_e) − β Σ_p W_p` is unique and the gap is at least `8(κ − \|β\|)`, on every `L × L` torus with `L ≥ 4` and every open rectangle, with an analogue on open hypercubic lattices | `LGT.Z2.hasGroundStateGap_torus`, `hasGroundStateGap_rectangle`, `hasGroundStateGap_hypercubicOpen`, `ManyBody.hasGroundStateGap_productHamiltonian` | Method of Kirkwood and Thomas; cf. arXiv:math-ph/0412040 |
| Gap at strong coupling for every finite gauge group, uniform in the size: for `2(γ+8C)\|β\|d³ ≤ γ²` the gauge-invariant ground state of `Σ_e T_e − β Σ_p (W_p + W_p†)` is unique and the gap is at least `4(γ − 8C\|β\|d³/γ)`, on every `L × L` torus with `L ≥ 4` and every open rectangle, with an analogue on open hypercubic lattices | `LGT.GroupElement.hasGroundStateGap_torus`, `hasGroundStateGap_torus_energies`, `hasGroundStateGap_rectangle`, `hasGroundStateGap_hypercubicOpen` | Hamiltonian of arXiv:1409.3085; method of Kirkwood and Thomas; cf. arXiv:math-ph/0412040 |
| `ℤ₂` toric-code limit: ground space = plaquette-fixed states, spectrum `−βL² + 4βj`, ground state Ψ_TC; the gauge-invariant ground space on the torus has dimension four | `LGT.Z2.toricCode_ground_iff`, `toricCode_eigenvalue`, `toricCode_firstExcited`, `configBasis_repr_gaugeSum_one`, `finrank_toricCodeGroundSpace` | arXiv:1407.1025, lines 249–283; degeneracy: Kitaev 2003 (not in the sources) |
| Wegner duality: the duality map intertwines the `ℤ₂` gauge Hamiltonian with the transverse-field Ising model and is an isomorphism onto the gauge-invariant subspace on the open rectangle | `LGT.Z2.hamiltonian_comp_dualityMap`, `range_dualityMap`, `rectangle_exists_physical_eigenvector_iff` | Wegner 1971; Kogut, RMP 51 (1979) (not in the sources) |
| Wegner duality on the torus, sector by sector: four twisted duality maps intertwine the `ℤ₂` gauge Hamiltonian with Ising models with twisted boundary conditions under `Π_p σ^z_p = 1`, and together give the gauge-invariant subspace | `LGT.Z2.hamiltonian_comp_torusDualityMap`, `torusDualityEquiv`, `torus_exists_physical_eigenvector_iff` | Wegner 1971; Kogut, RMP 51 (1979); Kitaev 2003 (not in the sources) |
| Wilson and 't Hooft loops on the `ℤ₂` torus: gauge invariant, the Pauli algebra of two qubits on the four ground states, irreducibly; the duality sectors are their joint eigenspaces. TNLean's four PEPS toric-code closures are a basis of the four-dimensional gauge-invariant ground space of the `ℤ₂` gauge theory on the checkerboard lattice | `LGT.Z2.tHooftLoop_toricCodeGroundBasis`, `eq_bot_or_eq_toricCodeGroundSpace`, `range_torusDualityMap`, `finrank_checkerboardGroundSpace`, `checkerboardGroundBasis` | arXiv:1407.1025, lines 249–283; Kitaev 2003 (not in the sources) |
| Quantum-double limit of any finite gauge group: the gauge-invariant flat states are the functions on gauge orbits of flat configurations; on the `L × L` torus the ground space has dimension the number of commuting pairs up to conjugation (`8` for `D₃`) | `LGT.GroupElement.mem_quantumDoubleGroundSpace_iff`, `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace`, `LGT.D3.finrank_quantumDoubleGroundSpace` | arXiv:1409.3085, `mag`, `discmag`, lines 603–605; degeneracy: Kitaev 2003 (not in the sources) |
| The gauge-invariant ground space of the magnetic Kogut–Susskind Hamiltonian `-β Σ_p (W_p + W_p†)` of a finite group is that of the quantum double, for every representation whose character attains its dimension only at the identity (for unitary representations: faithful ones) | `LGT.GroupElement.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian`, `quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_injective` | arXiv:1409.3085, lines 585–605 |
| Digital simulation: the stator relation `Θ_B S = S Θ_A` passes to exponentials, and the plaquette step built from controlled group multiplications along the plaquette and an ancilla is exact for any finite group | `Matrix.IsStatorEigenpair.digital_evolution`, `LGT.Digital.pathCtrl_eq`, `LGT.Digital.squarePlaquette_magnetic_evolution` ; the full magnetic step and the even–odd scheme give `e^{-iH_Bτ}` exactly: `LGT.Digital.list_prod_magneticStep_mul_attachKet`, `evenOdd_magnetic_evolution` | arXiv:1607.08121, lines 455–611 (`eigrelplaq`, `WBedef`) |
| Elimination of fermionic matter: the transformed plaquette term `H̃_B` and the transformed meson operator, with the sign factors of Fig. 2d, 2e | `LGT.FermionElimination.plaquette_transform`, `plaquette_adjoint_transform`, `meson_transform` | arXiv:1805.05347, `HBtr`, `mestr` (lines 294–316) |
| Elimination of fermionic matter: the global transformation `𝒰 = ∏_x 𝒰_x` from commuting vertex unitaries on any finite lattice, `Urtrans` with the sign factors `ξ_h`, `ξ_v`, and the transformed plaquette and meson under `𝒰` | `LGT.FermionElimination.Setup.globalConj`, `commute_vertexUnit`, `globalConj_linkOp`, `urtrans_hor`, `urtrans_vert`, `globalConj_plaquette`, `globalConj_meson`; on any path and at the boundary `globalConj_wilsonLoop`, `globalConj_string`, `globalConj_string_of_order`, `globalConj_plaquette_of_order`, `globalConj_vertMeson`; for lattice paths `globalConj_wilsonLoop_path`, `globalConj_hopping_of_injective` | arXiv:1805.05347, `Ulocdef`, `Urtrans`, `sgnfactors` (lines 222–255), `HBtr`, `mestr` (lines 294–316); Wilson loops, vertical and boundary strings are extensions |
| The `ℤ₂` gauge theory with staggered fermions on the `M × N` torus is a spin system of its links: an isometry from the `2MN` qubits onto the gauge-invariant states carries an explicit Pauli Hamiltonian to the fermionic one; the elimination holds on any finite lattice | `LGT.Z2Fermion.exists_spin_equivalence`, `LGT.FluxMatter.fermionicHamiltonian_comp_z2Embed`, `mem_range_z2Embed_iff` | arXiv:2206.08909, lines 118–256, with the sign of the magnetic term corrected |
| The representation basis of a link for every compact group (Peter–Weyl): `√(dim j) D^j_{mn}` is a Hilbert basis of `L²(G)`, and the Fourier transform is unitary and intertwines the left and right translations | `LGT.CompactGroup.IrrepFamily.peterWeylBasis`, `fourier`, `linkL2_leftHom`, `linkL2_rightHom` | arXiv:1409.3085, `Fourier`, lines 93–110 |
| Spin networks form a Hilbert basis of the gauge-invariant functions in `L²(G^E)`, for every compact group and finite lattice | `LGT.CompactGroup.IrrepFamily.spinNetworkHilbertBasis`, `exists_hilbertBasis_spinNetwork`, `topologicalClosure_map_physical` | arXiv:gr-qc/9411007, Lemma `lem2.5` and lines 311–320; arXiv:1409.3085, lines 76–110 and 356–370 (bases and gauge action) |
| Gauge-invariant PEPS in the representation basis: the link tensor `eqBten2`, and the Clebsch–Gordan vertex tensor `CGtensor` for any intertwiners and weights, on any lattice | `LGT.PEPS.RepBasis.gpeps_invariant`, `gpeps_cg_invariant` | arXiv:1511.08426, `eqsym1`, `eqBten2`, `CGtensor`, Appendix A |
| Untruncated `U(1)` gauge-invariant PEPS: with all integer fluxes on the links and virtual legs the state is gauge invariant for any weights, and for link weights of finite support it is a nonzero vector of the physical subspace | `LGT.PEPS.rowGaugeOp_gpeps`, `LGT.PEPS.U1.integerState_invariant`, `integerVector_mem_physical`, `integerVector_ne_zero` | arXiv:1511.08426, lines 336–345, 403–444 |
| Untruncated `SU(2)` gauge-invariant PEPS: with all spins on the links and virtual legs the Clebsch–Gordan state is gauge invariant for any weights, on lattices with two incoming and two outgoing links at every vertex; for link weights of finite support it is a vector of the physical subspace of the Kogut–Susskind theory with fermions, nonzero under an explicit condition on the weights | `LGT.PEPS.SU2CG.cgTensor_rowSym`, `gpeps_cgTensor_rowInvariant`, `fermionVector_mem_physical`, `spinVector_ne_zero` | arXiv:1511.08426, `CGtensor`, `eqsym1`, `eqBten2`, Appendix A |
| Gauged fermionic PEPS on any finite lattice: the fermionic state in a background field is covariant under gauge transformations, the gauged state of a finite group is gauge invariant, and expectation values of Wilson loops, mesons and electric operators are averages over the probabilities `⟨ψ(𝒢)\|ψ(𝒢)⟩ / Z` | `LGT.FermionicPEPS.matterAct_backgroundState`, `gaugedState_mem_physical`, `stateExpect_wilsonLoop`, `stateExpect_meson`, `stateExpect_electric`; `LGT.GroupElement.configState_mem_physical_iff` | arXiv:1710.11013, `gaugedstate`, `psiG`, lines 95–209, appendices `appb`, `appc`, `appe` |
| Vertex states of the fermionic `U(1)` and `SU(2)` PEPS: the pairing states that satisfy the Gauss law are exactly those with `T` coupling opposite charges (20 parameters for `U(1)`), respectively with `T` of Schur form; the gauged operators satisfy the physical Gauss law | `LGT.FermionicPEPS.U1.gauss_fiducial_iff`, `rotation_fiducial_iff`, `evenGauss_gaussianState_iff`, `commute_gaugedOp_even`, `commute_gaugedOp_odd` | arXiv:1507.08837, `th:gauss`, `lemma:local`, `lemma:rot`; arXiv:1607.08115, Statement 1 and `TSU2` |
| Fermionic Gaussian states: a vector is Gaussian exactly when its Majorana covariance matrix satisfies `Γ² = −1`, and is determined by it up to a scalar; overlaps are `det((1 − ΓΓ')/2)^{1/2}`; contracting virtual modes maps covariance matrices by `M_A + M_B (M_D + Γ_in)⁻¹ M_Bᵀ` | `LGT.FermionFock.isGaussian_iff_covMajorana`, `IsGaussian.exists_eq_smul`, `IsGaussian.overlap`, `IsGaussian.covMajorana_contract`, `IsGaussian.contract_norm`, `fockInner_pairingState` | arXiv:1710.11013, appendix `appd` (sign corrected); arXiv:1507.08837, `app:covariance` |
| Normalizable gauge-invariant PEPS with infinitely many fluxes, for `U(1)` and `SU(2)`: the state is a vector of the Hilbert space fixed by every gauge transformation exactly when an explicit sum over the weights converges, and that sum is its squared norm | `LGT.PEPS.U1.memℓp_integerState_iff`, `norm_sq_integerL2`, `LGT.PEPS.SU2CG.memℓp_spinState_iff`, `norm_sq_spinL2`, `exists_normalizable` | arXiv:1511.08426, lines 325–345, 434–444 (the summability condition is not stated there) |
| Staggered fermions: the ground space of the staggered mass is spanned by the Dirac sea on any lattice; on a ring of even length the translation by one site with a parity twist at the boundary (the cyclic permutation of the tensor factors) maps `H(m)` to `H(−m)` | `LGT.GaugeSystem.tensor_staggeredMass_eq_smul_iff`, `LGT.SU2Chain.vacuum_eq`, `LGT.StaggeredRing.fermionShift_hamiltonian`, `fluxMatter_fermionShift_hamiltonian` | Kogut–Susskind 1975 (not in the sources); arXiv:1305.3765, `eq:Hferm` |
| The exact Schrieffer–Wolff transformation for any separated part of the spectrum, in any C*-algebra and for an unbounded self-adjoint `H₀` with a bounded perturbation, with explicit errors at every order | `ManyBody.exists_isGapInverse_of_hasSpectralGap`, `ManyBody.SchriefferWolff.norm_effective_sub_sum_le`, `ManyBody.SchriefferWolff.mem_graph_exp_iff` | arXiv:1105.0675, `sec:SW`, for matrices |
| Effective Hamiltonians to second and fourth order with explicit errors and multiplicities, in any dimension; applied to the Gauss-law penalty and to the loop method with an electric term | `LGT.Feshbach.abs_level_sub_level_effectiveOn_le`, `abs_level_sub_level_fourthOrder_add_le`, `LGT.GaussPenaltyBound.abs_level_sub_level_secondOrder_le`, `LGT.LoopMethodLattice.Lattice.abs_level_sub_level_electric_le` | arXiv:1503.02312, lines 1749–1834, 2367–2379; arXiv:1303.5040, lines 1031–1139 (no error bounds there) |
| Product formulas of any order: the error is bounded by nested commutators, with an explicit constant, in any complete normed algebra; the fourth-order formula for a lattice gauge theory has an error proportional to the volume | `ProductFormula.norm_productFormula_pow_sub_exp_le`, `LGT.FiniteGroupFermion.norm_suzukiFour_sub_exp_le_hypercubic` | arXiv:1912.08854, `thm:trotter_error_comm_scaling`; model of arXiv:1804.02082 |
| Product formulas for local observables: the error of a Wilson loop or of a meson string does not depend on the size of the lattice | `ProductFormula.norm_heisenberg_productFormula_pow_sub_le`, `LGT.GaugeSystem.KogutSusskind.norm_heisenberg_suzuki_wilsonLoop_le_unitaryBond` | not in the sources; compare arXiv:1912.08854, `prop:pf-local-obs` (another statement, not formalized) |
| Trotter error of the pure `U(1)` theory without a flux cutoff, first and second order | `LGT.PureFlux.norm_lieStep_iterate_sub_le`, `norm_strangStep_iterate_sub_le` | not in the sources |
| Protection of the Gauss law by an energy penalty, for every finite gauge group and any finite lattice, with explicit constants independent of the volume; for a periodic drive, slow heating with explicit constants | `LGT.FiniteGroupFermion.IsFermionSystem.exists_linear_protection`, `ManyBody.PeriodicDrive.exists_slow_heating` | arXiv:2007.00668, lines 60–254, for `U(1)` and `ℤ₂`; arXiv:1509.05386, `thm: main`, `prop: slow heating` |
| Truncation of the link spaces: the error of the evolution decreases like `(χ\|t\|)^M/M!` in the cutoff, for an unbounded electric energy, on any finite lattice, for `U(1)` and `SU(2)` with matter | `ManyBody.IsGeneratedBy.truncation`, `LGT.FluxMatter.truncation_u1_fermionicHamiltonian`, `LGT.SU2Lattice.Untruncated.truncation` | arXiv:2110.06942, `thm:truncate_ham` |
| The dynamics of the `ℤ_N` theory converges to that of compact QED, for every state and time | `LGT.ZNLimit.tendsto_evolution_hamiltonianZN` | arXiv:1503.02312, lines 856–866 |
| The vacuum energy of untruncated compact QED at strong coupling, with an error bound and uniqueness of the ground state | `LGT.PureFlux.exists_vacuum_u1`, `exists_vacuum_squareTorus` | arXiv:1503.02312, lines 1077–1104 (no error bound there) |
| Gaussian fermionic PEPS: the probability of a gauge field configuration is a normalized `√det` of covariance matrices | `LGT.FermionicPEPS.configProb_gaussian` | arXiv:1710.11013, `appd` |
| Gauged fermionic PEPS for any compact gauge group: the state `∫ D𝒢 \|𝒢⟩ \|ψ(𝒢)⟩` in `L²(G^E)` is gauge invariant, and the expectation value of a Wilson loop is an average over a density on the gauge field configurations; instances `U(1)` and `SU(2)` | `LGT.FermionicPEPS.gaugedStateL2_mem_physical`, `LGT.CompactGroup.expect_wilsonLoop`, `LGT.FermionicPEPS.density_gaussian` | arXiv:1710.11013, lines 63–70, 159–206, `appc` |
| Lattice symmetries of the gauged `U(1)` PEPS on even tori: rotations, and translations by one site with inversion of the electric field, the latter for every matrix `T` | `LGT.FermionicPEPS.StaggeredU1.rotation_gaugedState`, `translation_gaugedState` | arXiv:1507.08837, Statements of lines 1472 and 1496, with the rule `bosrot` corrected |
| A translation-invariant Gaussian PEPS with one fermionic mode at every site is a state of BCS type, for any finite abelian group of translations; its covariance matrix is computed momentum by momentum | `LGT.FermionFock.exists_contract_eq_smul_bcsState`, `IsGaussian.covMomentum_contract` | arXiv:1507.08837, `BCSnormd`, `BCSnnormd` (lines 943–967) |

Deviations from the sources are recorded in `docs/paper-gaps/`. The staged
plan and what comes next are in [`docs/plan.md`](docs/plan.md).

## Building

Never build Mathlib from source: fetch the prebuilt cache first.

```bash
lake exe cache get
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean
lake build
```

The toolchain in `lean-toolchain` is copied from TNLean at the revision pinned
in `lakefile.toml`; the two move together.

## License

Apache 2.0, see `LICENSE`.
