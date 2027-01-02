# Paper-Gap Notes

This directory records places where the formal development differs from, or
needs more detail than, the cited source. A note identifies the exact source
passage, states the mathematical input in the notation of the paper, and names
the current formal boundary. The format and the markers that cite these notes
are those of TNLean (`docs/paper-gaps/policy.tex`, and the faithfulness rule of
its `CLAUDE.md`). A suspected error of a source becomes a note when a Lean proof
has decided it; until then it is listed as suspected in `docs/sources/`.

`python3 scripts/check_paper_gaps.py` checks the protocol, and runs in CI: every
note carries one verdict, is listed below with that verdict and is cited by a
Lean file; every marker in a docstring stands beside the path of its note. A
sentence that only refers to a marker elsewhere is written without bold type.

A note is required in particular whenever a statement that the source makes
for a compact gauge group is formalized only for a finite group or for a
truncated link space.

Notes:

- `rsd15_covariance_derivative.tex` (local correction, resolved) distinguishes the
  scaled and unscaled second moments in a derivative of a Gaussian sum.

- `phase_routing.tex` (scope restriction, resolved) records the rooted
  routing consequence of the cube-of-a-tree lemma and which incidence
  counts are used to transfer conditional entropies.

- `f12_ising_commutator.tex` (local correction, resolved) supplies the
  factor `−2i` for the left mode in the display after (10) of
  arXiv:1209.0472v2 by telescoping (8).
- `dgr18_singletons.tex` (false source, resolved) corrects the prefactor in
  arXiv:1808.00439v2, Lemma 1.2. Two adjacent singletons force coefficient
  one, which suffices for arbitrary bounded local tests.
- `dprv02_string_coefficient.tex` (local correction, resolved) expands the
  exact fraction in arXiv:hep-th/0111090v3, (3.14). The first two terms of
  the difference between the charge-two and charge-one coefficients are
  `3/N - 1/N²`. The stated order in `1/N` is unchanged.
- `lt01_antisymmetric_casimir.tex` (local correction, resolved) identifies the
  `K` of the antisymmetric Casimir in arXiv:hep-lat/0107007v2, Appendix A.3,
  with the number `k` of boxes in the column.
- `clll24_local_kl_count.tex` (false source, resolved): in arXiv:2402.16780
  the code distance is `min(4, L)`, not 4, on the periodic lattice. The local
  KL error set used for the fidelity "lower bound" (line 401) contains two
  patterns with the same syndrome, so it is not correctable. The MED set is
  correctable (computer check).
- `mnhyb26_gauss_code_dimensions.tex` (clarification, resolved): the length
  bound of the classical Gauss's law code of arXiv:2608.00165 in `D ≥ 2`
  dimensions, left unwritten at line 340: `8 n_out ≥ ((2D+3)d + d mod 2) N`,
  and `(D+1)N` for `d = 3`.
- `srw24_css_hamming_length.tex` (local correction, resolved): in the proof
  of Lemma `lemma:asymptotic_optimality` of arXiv:2405.19293 the `r` of
  eq. `rlog` is not an integer (`M = 64` needs `127` qubits); the lemma holds
  with an inner code of disjoint affine `3`-flats, `n ≤ M + 2 log₂ M + 17`.
- `bccj13_schwinger_link_variable.tex` (local correction, resolved): the spin
  Hamiltonian `eq:Hspin` of arXiv:1305.3765 omits the link variable in its
  hopping term while keeping the electric field operators; the formalized
  elimination of the gauge field keeps the link variable. Also records the
  identification of the couplings and what is not formalized.
- `bccjs13_free_condensate_sign.tex` (local correction, resolved): the condensate
  of free staggered fermions on the open chain, `eq:freecond` of arXiv:1310.4118,
  is negative for a positive mass with the definition of the source; the print
  has the opposite sign. The bulk limit `eq:freecondbulk` is proved with the same
  correction and an error bound, and its logarithm for `x → ∞`.
- `bccjk16_crossing_point.tex` (local correction, resolved): the crossing point of
  two blocks of the Schwinger model with two flavours, from one energy in each block
  (arXiv:1611.00705, line 195), needs the numbers of the second block in the products
  with its chemical potentials; the printed value is off by `ν̄₀ - ν̄₁`.
- `hh20_staircase_initial_state.tex` (false source, resolved): the statement of
  arXiv:2004.07254 that for every gauge-invariant initial state the maximal
  violation is delayed to times of the order `λ^{-L/2}` is false for `L = 4`: an
  explicit superposition reaches full violation at times of the order `1/λ`, and
  for `J_f² ≥ 3 J_a²` and a special error so does the product state of the source.
- `hhsahg21_pseudogenerator_sequence.tex` (false source, resolved): the statement of
  arXiv:2108.02203 that a noncompliant sequence of local pseudogenerators
  protects the gauge symmetry over indefinite times for generic initial states
  is false for every `L ≥ 3` and every even number `N` of bosons with
  `2 ≤ N < L`, by a resonance of second order.
- `kmzc17_local_symmetry_normal.tex` (scope restriction, resolved): Theorem
  `thm:TrivTensorTrans` of arXiv:1708.00362 is formalized for normal tensors
  and for a canonical form `eq:BNTexpansion` in a basis of normal tensors in
  any gauge, by reduction to the left-canonical presentation.
- `zc19_hardcore_projector_order.tex` (local correction, resolved): in
  arXiv:1905.00652 the physical hopping term `Hspinphys` and the final
  Hamiltonian have the projector `P_0(x + e_i)` on the right of the link
  operator; as printed the term vanishes on the physical states. The
  formalized Hamiltonian has the projectors in the order that the hop requires.
- `zc19_auxiliary_u1_average.tex` (false-source, resolved): the `δ(0)`-normalized
  group average of arXiv:1905.00652 (lines 764–811) is replaced by its dual, the
  evaluation `ev` at `φ = 0` on finitely supported flux wave functions, which
  intertwines the Hamiltonians and gauge actions. The source's step needs total
  charge zero (local fix). The claimed isomorphism of physical spaces (lines
  828–833) is false on lattices with a closed path, open boundaries included:
  `ev` is injective on the physical states iff the lattice is a forest
  (formalized, with the kernel element on a closed path). The corrected form, for
  the fermion Fock sites of the source: physical states modulo the loop-flux
  differences are isomorphic to the physical states of total charge zero
  (`LGT.GaugeSystem.evalPhiZeroQuotEquivChargeZero`, `LGT.GaugeSystem.tensorFockQuotEquiv`).
- `zc19_gauge_removal_direction.tex` (local correction, resolved): the unitary
  `𝒲 = exp(iΣφΣQ)` of arXiv:1905.00652 (lines 184–190) raises the flux of a
  physical state; its inverse removes it, and the Gauss law gives
  `E(x) = Σ_{y≤x} Q(y)`, not `y < x`. Also the transformed Gauss law is `−Q`
  (line 257) and the scalar phase is `θ(x+e_i) − θ(x)` (line 285).
- `zc19_fermion_hardcore_representation.tex` (scope restriction, resolved): the
  representation of `η = cψ` by spins after `c` is removed (arXiv:1805.05347,
  lines 617–645) is formalized through the intertwiner `K = Σ_S η†_S p σ⁻_S`,
  and composes the fermion removal with the matter removal of
  arXiv:1905.00652 (lines 406–434). The case of `N` modes per vertex is
  formalized through local fermion families and the on-site Jordan–Wigner strings
  (`LGTLean/Reduction/FermionElimination/LocalFermion.lean`); no restriction remains.
- `gk22_onsite_scope.tex` (local correction, resolved): the gauging map of
  arXiv:2209.07355, the gauged MPS `eq:gaugedmps`, the gauging of a normal
  subgroup and the operators `Û_g` with `eq:Uhatgrouprop` and `eq:UhatGNprop`
  were first formalized for on-site symmetries and now hold for the
  non-anomalous MPO symmetries of the source. Local fix: with `eq:Ldef` as
  printed, `Btensor` carries `L`, not `L⁻¹`.
- `zcr16_hyperfine_hint_normalization.tex` (local correction, resolved): in the
  hyperfine realization of the `SU(2)` link of arXiv:1503.02312, `M` already
  carries the factor `1/√2` and equals `U`, so the interaction `H_int` of
  line 2352 has a superfluous `1/√2`.
- `zb14_truncated_trace.tex` (false source, resolved): the trace formula
  `Tr(U^{j†} U^j) = 2j + 1 - f_j(J_max) P_{J_max}` of arXiv:1409.3085 (line 720)
  and arXiv:1503.02312 (line 2248) holds for `j = ½` only; for `j ≥ 1` every
  sector with `J > J_max - j` loses weight. The corrected formula is
  `LGT.RepBasis.Coupling.trace_Urev_mul_U`.
- `zb14_strong_coupling_gap_finite.tex` (scope restriction, open): the gap at strong coupling is
  proved for finite gauge groups; the source states the Hamiltonian for finite and compact groups.
- `zb14_link_truncation.tex` (scope restriction, open): the truncated links of
  arXiv:1409.3085 (lines 569–573) and arXiv:1503.02312 (lines 1867–1898) stand
  for truncated theories, not for `U(1)` or `SU(2)`; lists where the cutoff is
  exact, the bounds are uniform in it, or the limit of a large cutoff is proved.
  Open: changes of variables that divide by the link variable, phases away from
  strong coupling, and the models at `J_max = 1/2`.
- `zb14_finite_fourier_scope.tex` (scope restriction, resolved): the Fourier
  transform of arXiv:1409.3085 (lines 93–101) and Prop. 3 (lines 469–483) are
  formalized for finite groups and, with the Haar measure, for every compact
  group, under the source's notion of a complete family of irreducible
  representations; Prop. 3 with multiplicity labels (as printed it needs
  multiplicity-free tensor products, a local fix). The transform on all
  links and the spin-network Hilbert basis of the gauge-invariant functions in
  `L²(G^E)` hold for every compact group.
- `su2_monomial_coupling.tex` (scope restriction, resolved): the explicit `SU(2)`
  coupling of the representation basis (`LGT.SU2Irreps.coupling`) uses the
  monomial bases of the spaces of homogeneous polynomials and intertwiners
  fixed up to one scalar per pair of blocks; gauge covariance and, after a
  rescaling, invertibility of the untruncated link are proved, and in the
  bases `x^α / √α!` the rescaled blocks are the Clebsch–Gordan coefficients
  times `√(dim J / dim K)` of arXiv:1409.3085 and arXiv:1503.02312 (`USum`),
  entry by entry (`LGT.SU2Irreps.toOrthonormal_normCoupling_U_single`).
- `sskbdc17_dyck_condition.tex` (local correction, resolved): in arXiv:1707.06434
  the Dyck condition of line 360 is stated with the inequality reversed, and the
  dimension `phys_subspace` (line 368) counts all values of the final flux; the
  sector `j_0 = 0 = j_N` has dimension `C_{N+1}`.
- `zb15_finite_alphabets.tex` (scope restriction, open): the gauge invariance
  of gauge-invariant projected entangled pair states (arXiv:1511.08426,
  arXiv:2410.18947) is formalized for infinite physical and virtual index sets
  when every sum is finite, which holds for the link tensors of the source and
  covers `U(1)` with all integer fluxes and `SU(2)` with all spins. As vectors,
  the states with square-summable coefficients are treated, a hypothesis the
  source does not state, with criteria on the weights for `U(1)` and `SU(2)`;
  with finite bond dimension the state is an invariant vector for arbitrary matter
  and link spaces and any group (`LGT.PEPS.tensorState_mem_physical`);
  the converse theorems and the group averages are for finite index sets.
- `hvscv15_corners.tex` (local correction, resolved): the blocked tensor of a gauged projected
  entangled pair state on a connected region is `G`-injective on the boundary legs exactly when no
  vertex has two of them (arXiv:1407.1025, which sets corners aside in a footnote; arXiv:1412.5604,
  whose proof does not mention them). With one label for every boundary vertex it always is.
- `hvscv15_gauging_normalization.tex` (local correction, resolved): the identity
  `G†G = ∫dg U(g)` of arXiv:1407.1025 (lines 105–118, 143) holds with the factor
  `|G|^{1-|V|}` for an orthonormal group-element basis, and only on a connected
  lattice: `ℤ₂` on two isolated vertices has a globally invariant product of
  two odd states that the gauging map annihilates. Formalized for finite groups.
- `bgmpzc24_regular_demonstration.tex` (local correction, resolved): in the
  demonstration of arXiv:2410.18947 (line 518) the vertex representation
  carries `R_g^†` on the outgoing legs; on kets it is `R_g`, as the outgoing
  legs are contracted with bras. With `R_g^†` on kets the map is not a
  homomorphism for a nonabelian group.
- `bgmpzc24_invertible_neighbourhoods.tex` (false source, resolved): Theorems
  `thm:1` and `thm:2` of arXiv:2410.18947 (necessity of `eqB` and `eq:13`) are
  false when the far region of a link contains another link at the
  transformed end: a nonzero gauge-invariant state of the Klein four-group on
  two vertices joined by two links, with injective link tensors, violates both
  conclusions, at the target of a link and, with the links reversed, at its
  source (`Examples/PEPS/FarRegionCounterexample.lean`). The source's
  "without loss of generality" (lines 872–876) removes such links from an
  injective region, which need not keep it injective. The corrected statements
  assume left and right injective link tensors (as the proof and the caption
  at lines 945–950 do), far regions with no link at the transformed end, and a
  nonzero state, which the source does not assume. `lem:union-injective` is
  proved for nonempty virtual alphabets, which a nonzero state has.
- `bgmpzc24_big_enough.tex` (clarification, resolved): the corollaries of
  `thm:2` of arXiv:2410.18947 (lines 1011–1041) assume a normal PEPS on a big
  enough graph, which the source does not define. Normality is read as
  injectivity of the blocked full subgraphs of a family of regions, and "big
  enough" as disjoint such regions at the two ends of every link; these give
  invertible neighbourhoods of every link, and both corollaries are formalized
  with the source's hypotheses.
- `zcr13_loop_fermion_fock.tex` (scope restriction, resolved): the fermionic loop
  method of arXiv:1303.5040v3 is formalized to fourth order for all the fermions of
  the torus, which block each other and may be exchanged, on the Fock space
  tensored with the untruncated `U(1)` flux basis.
- `zcr13_loop_electric_term.tex` (false-source, resolved): with the electric term in
  the perturbation, arXiv:1303.5040v3 (line 1122) prints the renormalization
  `δH_E = +(μ²ε²/λ³) Σ E²`; it is `-(4μ²ε²/λ³) Σ E²`. The four orders of the effective
  Hamiltonian are formalized for an unbounded `H_E`, and the printed one is refuted.
  Bounds on the error, which the source does not state, are proved for a bounded electric
  term: for the low min–max levels with independent ancillas, and on the whole torus with an
  error per site. A bound for the unbounded `H_E` is open.
- `zcr16_flux_tube_minimality.tex` (false-source, resolved): "the minimal
  energy is obtained for the direct line" (arXiv:1503.02312, line 1136), read for
  a general representation, fails: charges of `S₃` in its two-dimensional
  representation are screened by flux loops at a cost independent of distance
  (formalized), as are adjoint `SU(2)` charges (formalized). The corrected statement assumes a
  central element acting nontrivially on the charge, and is proved for any group.
- `zcr16_gauge_invariant_operators.tex` (scope restriction, open): the statement
  that gauge-invariant operators are Wilson loops and strings bounded by matter
  operators (arXiv:1503.02312, lines 807–812) is proved in the flux basis, for
  operators with finitely many flux transfers, on finite lattices: without
  matter for `U(1)`, any abelian flux group and `ℤ_N`; with hard-core bosons and
  with fermions (Jordan–Wigner) for `U(1)`. For `ℤ_N` with dynamical hard-core
  matter, an extension of the source, loops and strings `ψ† U ψ` do not suffice
  (the `ℤ₂` pair string is formalized as a counterexample), and with junctions
  of `N` strings the span is exact, likewise with fermionic (Jordan–Wigner)
  matter. For finite groups in the group-element basis, pure or with
  finite-dimensional matter, the gauge-invariant operators are spanned by twirls
  of product operators, with dimension given by characters (the number of
  orbits on pairs for permuting charges); Wilson loops of one representation do not span for
  `D₄` (formalized counterexample to the statement read for nonabelian groups),
  nor do those of all representations for the holomorph of `ℤ_8`, which has a
  class-preserving outer automorphism (formalized). The spin-network form of the
  operators is formalized for finite groups and, in the representation basis,
  for any group, pure and with matter (`SU(2)` with all spins and fermions), the
  spanning statement for operators with finitely many nonzero blocks. For
  `SU(N)` and `U(N)` the fundamental Wilson loops generate the gauge-invariant
  polynomial functions of the links, on any lattice; with fermions loops and
  strings do not suffice for `SU(2)`, by the baryon (formalized
  counterexample). With the junctions of `N` strings they generate the
  gauge-invariant polynomials in the links and the matter fields for `SU(N)`, on
  any lattice. With insertions of electric fields the Wilson loops generate
  the gauge-invariant polynomials in the links and the electric fields, and the
  loops, strings and junctions those in the links, the electric fields and the
  matter fields together. The pure abelian
  theories are also treated on infinite lattices, on the fluxes on finitely many
  links. Open: on an infinite
  lattice, abelian groups with matter, finite groups and the representation basis.
- `truncated_u1_protection.tex` (scope restriction, resolved): the protection of the
  Gauss law of `U(1)` (2007.00668) is formalized for unbounded flux and states of
  bounded flux; the threshold of the linear penalty grows with the flux, which a
  resonance shows to be necessary (formalized). The quadratic penalty bounds the
  mean violation at all times. For a compact nonabelian group, with the projections
  `1 - P_v` in place of the generators, links with a cutoff only.
- `tamps22_long_time_leakage.tex` (false-source, resolved): the long-time leakage
  bound `thm:long_time_bound` of arXiv:2110.06942 is false for `0 < r < 1`
  (a path of three levels has leakage `0.422` against the bound `0.354`), and
  `thm:truncate_ham` is false at `Λ̃ = Λ₀`. A single Dyson expansion gives
  explicit bounds at all times; for `r = 0`, the case of gauge theories, the
  printed statement is correct.
- `zcr16_zn_large_n_limit.tex` (scope restriction, resolved): the claim of
  arXiv:1503.02312 (lines 856–868) that the `ℤ_N` Hamiltonian tends to `eq:abKS`
  gives no scaling. With `λ = g²/δ²`, plaquette coupling `1/g²` and the constant
  `λ|E|` subtracted, the compressions to a flux window `|l_e| ≤ M` have
  eigenvalues within `|E| g² (2π)² M⁴/(24N²)`, also on the gauge-invariant
  window, and converge as `N → ∞`. The low-energy states of the untruncated
  theory lie in the window uniformly in `N`, and on the whole flux space the
  `k`-th eigenvalue converges to the `k`-th min–max value of `H_KS` over finitely
  supported wave functions. The same holds on every Gauss law sector, for every
  `k`, and the operators converge on every finitely supported wave function,
  with no cutoff. Identifying the min–max values with the spectrum of the closure
  is out of scope.
- `zcr13_staggered_phases.tex` (false-source, resolved): the statement of
  arXiv:1303.5040 (lines 1614–1616) that the phases of the hopping terms needed
  for the Dirac equation can be achieved by canonical transformations of the
  fermions holds in one space dimension and is false in two or more: the
  hopping operators with and without phases are not similar. With a gauge field
  the phases are equivalent to the opposite sign of the plaquette terms.
- `zcr16_zn_self_duality.tex` (scope restriction, open): arXiv:1503.02312
  (lines 1046–1050) and arXiv:1303.5040 (lines 1622–1624) derive the phases of
  the `ℤ_N` theory in `3 + 1` dimensions from its self-duality, stated without
  proof. The self-duality is proved exactly on the periodic cubic lattice
  `(ℤ_L)^3`, for the gauge-invariant states without electric flux around the
  torus, and with 't Hooft's twists for every electric flux. The phase
  transition and the value `N_c ≈ 6` are not formalized; self-duality alone
  does not imply them.
- `zcr16_naive_mass_sum.tex` (local correction, resolved): the mass term of the
  naive-fermion Hamiltonian of arXiv:1503.02312 (line 1962) sums over sites and
  directions, multiplying the mass by the dimension; the formalized term sums
  over sites.
- `bdl11_interval_margins.tex` (local correction, resolved): in 1105.0675,
  line 783, the perturbed interval must have its margins around the eigenvalues
  in `I₀`, not around `I₀`.
- `bdl11_product_projections.tex` (local correction, resolved): in 1105.0675,
  equation `ABABAB` must bound by the projections `P^A ⊗ P^B`, and the other
  case needs the roles exchanged; the proposition holds, with
  `1 - ‖pq - p₀q₀‖² ≥ (1 - ‖p - p₀‖²)(1 - ‖q - q₀‖²)`.
- `bdl11_local_vacuum.tex` (scope restriction, open): the theorem on the ground
  state energy of 1105.0675, line 1938, is formalized at second order for a
  single ground state at every site, with the generator a product of
  exponentials; the note lists the lattice models to which it applies.
- `kessler12_nonnormal_gap.tex` (false-source, resolved): in 1205.5440, line 168,
  the condition `Δ > 2ε‖V‖` on the spectral gap does not suffice for a generator
  that is not normal; the norm of the reduced resolvent replaces `1/Δ`.
- `adhh15_local_observables.tex` (false-source, resolved): the theorem of
  1509.05386 on local observables under `νN + D̂` (line 838) fails with a
  constant independent of the volume, as line 684 requires and 2007.00668 quotes, for times
  of order `ν` and later (`ManyBody.exists_lt_norm_flow_sub_flow`); the
  conservation laws are not affected.
- `hlmjh20_compliant_sequences.tex` (false-source, resolved): compliant integer
  coefficients of 2007.00668 grow exponentially with the volume, so that the
  quoted theorem needs a protection strength that does as well; coefficients
  that separate the values on regions of bounded size suffice.
- `zcr16_penalty_second_order.tex` (scope restriction, resolved): the second-order
  effective Hamiltonian of a Gauss-law penalty (arXiv:1503.02312, lines
  1749–1834) is formalized on the whole `L × L` torus, `L ≥ 3`, untruncated:
  `D − 4κ₀²L²/λ − (2κ₀²/λ)Σ(□ + □†)` on the gauge-invariant states
  (`LGT.PenaltyPlaquette.effective_torus`). The source states no error bound;
  beyond it, the note records the exact identity `-P V R V P = -(λ c)⁻¹ P V² P`
  with the surviving pairs, and, for `‖V‖ ≤ v`, `4v ≤ λg`, by a Feshbach–Schur
  bound in both directions: the min–max levels of `H_G + V` below `dim K` are
  within `2v³/(λg)²` of those of `-(λ c)⁻¹ P V² P` on the gauge-invariant
  subspace `K`, in any dimension; in finite dimension they are the eigenvalues
  with `2|e| ≤ λg`, exactly `dim K` of them. The bosonic proposal is covered on
  the sector of `N` atoms for hops of any amplitudes `t_k`, with
  `v = Σ|t_k|(N+1)/2` and `g = 1`. A local
  Schrieffer–Wolff rotation gives an error per hop that does not depend on the
  lattice; the ground energies are then equal at every size for a `ℤ_m` Gauss
  law, and for bosons only an upper bound is proved at every size. The odd
  orders of the loop method vanish exactly; a fourth-order bound (both
  directions with multiplicities, `O(v⁶/Δ⁵)` when the order-five words vanish,
  which they do by parity) gives, for one ancilla on one plaquette,
  `H_eff = const − (ε⁴/Δ³)(U_□ + U_□†)`, and on several plaquettes with
  independent commuting ancillas the sum of these terms (cross terms cancel); the
  two fermionic ancilla species of arXiv:1303.5040 on one plaquette give the
  source's `−(2ε⁴/Δ³)(U_□ + U_□†)` with no ordering sign,
  with global bounds, and with bounds uniform in the size of the lattice (error
  per plaquette, multiplicities, gap per excited ancilla); the fermions
  of the source on the whole torus are `zcr13_loop_fermion_fock.tex`; non-commuting
  hops are open. With hop amplitudes
  `t_k/N₀` the bounds hold uniformly in
  `N₀` (`v = Σ|t_k|C/2` for `N + 1 ≤ C N₀`). The quantum-rotor approximation is
  proved on states supported within `δ` of `N₀` (error `(2δ+1)/N₀ + δ(δ+1)/N₀²`
  per hop), and approximate eigenvalues of the rotor plaquette Hamiltonian are
  carried to the atomic spectrum. The canonical transformation `eq:cantrans` is
  formalized exactly as the relabelling of the flux basis by the signs `σ(src e)`
  of a two-colouring: the sum Gauss law becomes `σ(div E − q)`, the penalty that
  of compact QED, and on the square lattice the atomic plaquettes become
  `U₁U₂U₃†U₄†` or its inverse. With the electric energy added, the effective
  theories of atoms and rotor agree spectrally in both directions with
  multiplicity (on the window by Weyl's bound, untruncated through a tail bound).
  A Feshbach–Schur bound with a positive block-diagonal term, controlled by a
  relative bound rather than its norm, closes the chain from the atomic
  Hamiltonian `H_G + gΣδ² + V` to compact QED on the sector of `N` atoms, for
  energies with `2(μ+v) ≤ λ`. Bounds uniform in the lattice
  size are not formalized and not claimed by the source.
- `kmzc17_gauge_symmetry_normal.tex` (scope restriction, resolved): Theorem
  `thm:OnlyFieldGaugeGroup` and Lemma `thm:InvFieldTensor` of arXiv:1708.00362
  are formalized for a normal tensor, for the canonical form
  `eq:BsBlockStructure`, and for `eq:BNTexpansion` with gauges `V_{j,q}`, by a
  proof that avoids `thm:GlobalSymmUnitary`; Theorem `thm:VirtualGroupTrans`
  is formalized without restriction.
- `kmzc17_gauge_tensor_blocks.tex` (scope restriction, resolved): the structure of the
  gauge-field and matter tensors of arXiv:1708.00362 (`prop:ElemBBlock`,
  `prop:BstructGeneral`, `thm:GenWigEck`, `lem:WigEckClassA`, `prop:RXLYconnectionNormal`,
  `prop:HBsturct`, `prop:RedToNormal`, `prop:EveryNormCompInv`) is formalized with the
  source's hypotheses. The note keeps the corrections: `prop:HBsturct` is false for the whole
  physical space and holds on the span of the vectors `φ_{αβ}`; `prop:RedToNormal` needs a
  triangular form in place of orthogonal projections; misprints in `lem:WigEckClassA`.
- `kmzc17_global_symmetry_q_blocks.tex` (false source, resolved): Corollary
  `thm:GlobalSymmUnitary` of arXiv:1708.00362 claims the permutation does not
  permute the `q` blocks; `A = [1] ⊕ [-1]` with `Θ = -1` is a counterexample
  (`LGT.MPS.GlobalSymmCounterexample`). The corrected statement, with the `q`
  blocks permuted and phases kept, is
  `LGT.MPS.exists_perm_gaugePhaseEquiv_of_rotatePhysical`.
- `kmzc17_global_symmetry_virtual.tex` (scope restriction, resolved): Theorem
  `thm:GlobalSymmVirtTrans` of arXiv:1708.00362 is proved for one normal block
  and any group, and as stated for a preconnected group
  (`States/GlobalSymmetryCF.lean`); the phases the source drops are shown
  trivial.
- `ibc22_z2_spin_hamiltonian.tex` (local correction, resolved): the spin
  Hamiltonian of arXiv:2206.08909, lines 248–251, prints the magnetic term as
  `-2λ_B Σ YYXXZZ`; with the phases of the source it is `+2λ_B Σ YYXXZZ`. The
  equivalence with the fermionic theory is proved for the corrected sign,
  with the additive constant that the source drops.
- `zc17_gauged_fermionic_peps.tex` (scope restriction, resolved): the gauged
  fermionic states of arXiv:1710.11013, the probability density of the gauge
  field and the averages for Wilson loops and mesons are formalized for every
  compact group with its Haar measure on a finite lattice. The electric energy,
  unbounded for an infinite group, is self-adjoint; the gauged states are in its
  domain, and its expectation value is an average over the gauge field.
- `zbwc15_gaussian_vacuum.tex` (local correction, resolved): in Statement
  `th:gauss` of arXiv:1507.08837 the Gaussian state must have a nonzero vacuum
  amplitude; without it a Gaussian state such as `b†b†|Ω⟩` can carry charge.
- `zc17_gaussian_map_sign.tex` (local correction, resolved): the output covariance
  matrix of the Gaussian map in arXiv:1710.11013 (lines 465–471) and
  arXiv:1507.08837 (`eq:Gaussian_map`) has `M_D + Γ_in`, not `M_D - Γ_in`, for
  the covariance matrices as defined there; the overlap formula of the first
  source agrees with the corrected sign. The momentum-space form is included.
- `zbwc15_bcs_vacuum_amplitude.tex` (local correction, resolved): the pairing
  function `g = β/α` of the BCS form of arXiv:1507.08837 (`BCSfuncs0`) needs a
  nonzero vacuum amplitude, which can fail for a nonzero state with complex
  parameters; the product form with `α` and `β` is proved without it. Also
  corrects the sign of `k₂` in the printed bond matrix.
- `zbwc15_rotation_electric_field.tex` (local correction, resolved): the
  rotation of the gauge field in arXiv:1507.08837 (`bosrot`, lines 1328–1332)
  must invert the electric field of the links that it reverses; with the printed
  rule the Statement at line 1473 is false.
- `zbwc15_translation_condition.tex` (false source, resolved): the condition
  `eqtau` of arXiv:1507.08837 (lines 637–640) is not necessary for translation
  invariance, and the family of Statement `th:Tmatrix` is not the most general
  one; counterexamples on every even torus of length at least four are
  formalized.
- `zbwc15_parent_hamiltonian.tex` (false source, resolved): the pairing term of the
  parent Hamiltonian of arXiv:1507.08837 has the wrong sign; the criterion for
  gapless points (lines 1064–1067) holds for real and fails for complex
  parameters, and the gap can close at paired momenta. The identity
  `det(D - G_in(k)) = E(k)/(256γ)` is proved, with `γ` computed.
- `zc17_translink_left_right.tex` (local correction, resolved): the source says
  that the invariance of the link operators under right transformations implies
  the invariance under left ones (line 140). This needs `D(G)` closed under
  transposition; a counterexample is formalized, and the formal definition asks
  on each link for the condition that is used there.
- `qd_torus_scope.tex` (scope restriction, resolved): the ground state of the magnetic
  Hamiltonian of a finite group in the gauge-invariant sector is that of the quantum double
  (arXiv:1409.3085, lines 585–605), on every finite lattice and family of plaquettes, with the
  whole spectrum. The ground-space dimension, not in the sources, is `|Hom(π₁, G)/G|` on every
  connected lattice, computed on the square torus, on the hypercubic torus of any dimension and
  on square cellulations of the surfaces of every genus.
- `z2_square_scope.tex` (scope restriction, resolved): the strong-coupling
  statements of arXiv:1503.02312 (lines 1075–1157) are formalized for every
  gauge group with links in the representation basis, on every lattice, finite or
  infinite, and with every matter. The spectrum, gap, ground-space degeneracy, loop
  operators and duality of the `ℤ₂` theory go beyond the sources.
- `z4_square_scope.tex` (scope restriction, open): the equivalence of the `ℤ₄`
  theory with two copies of the `ℤ₂` theory (arXiv:2503.20566) is proved on open
  rectangles without charges; on a torus the spectra differ.
- `zcr16_u1_strong_coupling_gap.tex` (scope restriction, resolved): the
  strong-coupling spectrum of compact QED without charges (arXiv:1503.02312,
  lines 1075–1132) is formalized on every lattice, finite or infinite, with the
  gap `2g²` of the plaquette excitation on `ℤ^d`, `d ≥ 2`, and on the `L × L`
  torus for `L ≥ 4` (for `L ≤ 3` winding lines are shorter).
- `ks75_staggered_shift.tex` (scope restriction, resolved): the shift symmetry
  of staggered fermions on a ring of even length (Kogut–Susskind 1975, not
  local; arXiv:1305.3765, lines 530–549) is formalized for a translation of the
  site and link algebras, corrected at the boundary by a parity twist; the
  translation is constructed for the tensor product realization as the cyclic
  permutation of the tensor factors, and the shift symmetry holds for the
  lattice Schwinger model on the ring with the staggered background charges.
- `zc18_bulk_sign_factors.tex` (scope restriction, resolved): the transformed
  plaquette `HBtr` and horizontal meson `mestr` of arXiv:1805.05347 under the
  assembled transformation `𝒰`, first formalized only where all neighbouring links
  exist, hold at every plaquette and string of any finite lattice, with the sign factor a
  product over the links after each link of the path; the `ℤ₂` construction of Section 4 is
  formalized on the source's open lattice through an outside vertex. General Wilson loops and
  strings, and periodic lattices, are extensions of the source.
- `zfrc16_stator_plaquette.tex` (scope restriction, open): the digital plaquette step of arXiv:1607.08121
  (lines 501–611) is formalized for a finite group and any path, exactly; for an
  infinite compact group the control state `|e⟩` is not a vector of `L²(G)`. The
  stators of lines 455–499 are formalized for arbitrary Hilbert spaces, and the
  gauge–matter interaction also for compact groups. The operator `𝒰_pe` of
  `Upedef` (lines 583–585) applies the controlled interactions in the order
  opposite to `S_□` (line 525), which changes the holonomy for a nonabelian
  group, and the final state of line 601 has `𝒰†_pe` where `𝒰_pe` is meant. The
  gauge–matter step (lines 613–697) is formalized with `𝒰_W` the controlled
  gauge transformation `Σ_g |g⟩⟨g| ⊗ θ_g` in place of
  `e^{i Z_{mn} ψ†_m ψ_n}` (they differ by a function of the link, which
  commutes with `H_t`), and the link sets of `EqSeq` on any lattice with
  an even–odd splitting, the open `L × L` lattice of the source for every `L`
  and the torus for even `L`; the
  interaction `Σ_m Q^m ⊗ |m̃⟩⟨m̃|` of line 848 is `e^{-i (N/2π) log Q log P̃}`,
  where `Eq:Z3StatorQUqp` and `Eq:Z3StatorQUpp` (lines 894–909) write `+i`.
  In appendix B three of the four twist exponents are misprinted (the
  correct ones are `e^{iθ}`, `e^{i(2θ+θ')}`, `e^{-iθ'}`, `e^{-i(θ+2θ')}`), and
  the flat potential is gauged away on the open lattice for all angles, as the
  source states, and on the torus only when
  `e^{iLθ} = e^{iLθ'} = 1`.
- `bzfc18_d3_implementation.tex` (false source, resolved): the plaquette
  isometry of `D_3` in arXiv:1804.02082 (lines 777–789) adds the group
  elements of the links in `ℤ_3 × ℤ_2` instead of multiplying them in `D_3`;
  a flip of the control's rotation controlled by the link's reflection
  repairs it. Three misprints of the electric term (lines 952, 968, 1071)
  are corrected.
- `cstwz19_commutator_expansion.tex` (scope restriction, open): the commutator
  expansion `thm:comm_exp_conj` of arXiv:1912.08854 is formalized with its
  coefficients and both norm bounds on the remainder; the remainder as a sum of
  integrals is not stated. Trotter error with commutator scaling is proved with
  the constant `c^{p+1}/(p+1)` and the factor `e^{|t| c ∑‖H_γ‖}`.
- `cstwz19_local_observables.tex` (scope restriction, resolved): the evolution
  of a local observable under the light cone Hamiltonian, `prop:pf-local-obs`
  of arXiv:1912.08854, is compared on every finite part of `ℤ^d`, with explicit
  constants that do not depend on it, for power laws with `α > d + 1`. For the
  product formula applied to the whole Hamiltonian there is a different
  volume-independent bound, on any set of sites, that tends to zero as `N^{-p}`
  in every dimension; it is polynomial in time for finite range and exponential
  decay, but exponential in time for power laws. The lemma `lem:norm_delta_H` of the source needs
  `α > d + 1` in place of `α > d`, by a computation that is not in Lean; the
  proposition assumes `α > 2d`.
- `bzfc18_trotter_constants.tex` (local correction, resolved): in the Trotter
  bounds of arXiv:1804.02082, `firstordertrott` (line 571) prints
  `λ_{GM}² (2d - 1)/4` where the `d(2d - 1)` pairs of gauge–matter parts with
  the bound of line 1120 give `(2d - 1)/2`; line 570 has `‖H_{GM}, H_M‖` for a
  commutator and uses commutators with the whole `H_{GM}` where the
  first-order formula needs sums over the parts; and `secondordertrott`
  omits the nested commutators `[[H_B, H_E], H_{GM}]` and
  `[[H_E, H_{GM}], H_M]`. The corrected totals are formalized from the
  appendix bounds. For the Kogut–Susskind Hamiltonian with links in the
  group-element basis both bounds are proved with every constant of lines
  1120–1180, for any `d_U` and every lattice with square plaquettes whose `2d`
  classes of links are matchings; a unitary change of fermion modes replaces
  `𝒰_W` (local fix), and the triples with vanishing nested commutators
  (`[[B_p, E_e], B_p']` with `e ∉ p'`, by the Jacobi identity, and third bonds
  avoiding the far end points of two bonds) carry weight zero. The omitted
  triples add `8(d - 1)βελ` and `2εMλ`. The staggered model of a finite group,
  with fermions in any unitary representation of dimension `d_U`, has the bounds on the even torus with `L > 2`, on `(ℤ_L)^d` with `L > 2`
  even and `𝒩_links = d L^d`, and on the open lattice with the source's
  `𝒩_links = d(L - 1)L^{d-1}` (line 587) for every `d` and `L`, in any order of
  the classes; the bounds on the torus are written out for a character. The printed `d = 3` bounds take `max|f| = 2`.
- `zcr16_su2_strong_coupling_gap.tex` (scope restriction, open): the gap of
  pure `SU(2)` at strong coupling (arXiv:1503.02312, lines 1075–1137) is proved
  on finite lattices for the electric Hamiltonian alone, as `(g²/2)(3/4)` times
  the girth.
- `zcr16_strong_coupling_string_tension.tex` (scope restriction, open): the string tension of
  arXiv:1503.02312 (lines 1075–1157) is computed at order zero in the magnetic
  term; the formal lower bound holds at small nonzero magnetic coupling, on
  finite lattices, uniformly in the volume and in the flux cutoff, and without a
  cutoff; the upper bound `g²/2` holds at every coupling.
- `zb14_staggered_determinant.tex` (scope restriction, open): in the `U(N)`
  theory with fermions the factor `det(g⁻¹)` of the odd vertices
  (arXiv:1409.3085v2, `theta`, lines 170–175) is not included in the gauge
  transformations; it is trivial for `SU(N)`.
- `zcr16_su2_mass_gap_confinement.tex` (scope restriction, open): the mass gap
  and the linear confinement of `SU(2)` with the magnetic term are proved on
  finite lattices at strong coupling, for the eigenvalues with a spin cutoff and,
  with the same constants, for the min–max values with all spins; the source
  argues at order zero in the magnetic term.
- `sskbdc18_static_charge_singlet.tex` (false-source, resolved): arXiv:1805.05190v2
  says that on the Dirac sea the variational state with `s₁ = s₂ = -1` is the
  singlet of the two static charges. This holds for an even number of occupied
  sites; for an odd number that state is a vector of the triplet, and the singlet
  has `s₁ = 1`. The corrected statement and the counterexample are formalized.
- `zcr16_sun_strong_coupling_gap.tex` (scope restriction, open): the gap of pure
  `SU(N)` at strong coupling and the energy of static charges
  (arXiv:1503.02312, lines 1075–1157) are proved on finite lattices, on the
  untruncated link space. For the electric Hamiltonian alone they are
  `(g²/2)(N² - 1)/(2N)` times the girth and the distance. With the magnetic term
  the gap and a linear lower bound on the static potential are proved for
  `g⁴ ≥ 320 e N²(d - 1)/(N² - 1)`, uniformly in the volume, and the linear upper
  bound for every `g² > 0`.
- `bezc20_coulomb_energy.tex` (local correction, resolved): in the appendix of
  arXiv:2006.10038v2 the Fourier solution of the Poisson equation on the `L × L`
  torus has the prefactor `1/L²`, not `1/L`, and the Coulomb energy has the sum
  of the squares of the Coulomb field, not of the field, which is zero. The
  corrected statements are formalized for all static charges and windings, and
  the printed ones are refuted.
- `bezc20_plaquette_constraint.tex` (local correction, resolved): the global
  constraint `∏_p U_p ψ = ψ` of arXiv:2006.10038v2 has only the solution zero
  among the square-summable functions of the plaquette variables. The wave
  functions are taken on the heights modulo constants, where it is an identity.
- `bezc20_theta_modular.tex` (local correction, resolved): the modular relation
  of the theta function in arXiv:2006.10038v2 has the factor
  `e^{-iπ z·Ω⁻¹·z}`, not `e^{-iπ z·Ω·z}`. The print is refuted in one variable;
  the corrected relation is proved for every `g`.
- `bezc20_poisson_summation_electric.tex` (local correction, resolved): in the
  second form of `⟨|N_k|²⟩` of arXiv:2006.10038v2 the first term is
  `1/(2πγ_k)`, without the factor `4 - 2cos(2πk₁/L) - 2cos(2πk₂/L)`. The printed
  form fails at some momentum on every torus with `L ≥ 2`.
- `bezc20_half_shift_phase.tex` (local correction, resolved): the modes of the half
  shift in the magnetic sums of arXiv:2006.10038v2 are `(1/2L) e^{+ip·k}`, not
  `(1/2L) e^{-ip·k}`. The print gives the average at the plaquette `-p`; it is
  refuted for two static charges, and leaves the magnetic energy unchanged for
  `γ^I = 0`.
- `bezc20_magnetic_second_moment.tex` (local correction, resolved): the second form of
  `⟨(-1)^{N_p} |N_k|² cosh(…)⟩` in arXiv:2006.10038v2 lacks the term
  `1/(2πγ_k) ⟨(-1)^{N_p} cosh(…)⟩`. The print is refuted for all real parameters.
- `bezc20_gram_matrix_sign.tex` (local correction, resolved): the Gram matrix of the
  tangent vectors in arXiv:2006.10038v2 has `+ 4 r_k r_{k'}`, `r_k = γ_k^I / γ_k^R`,
  not `- 4 r_k r_{k'}`. The corrected matrix is formalized, and the print is refuted
  on the diagonal for `γ_k^I ≠ 0` without static charges.
- `bezc20_electric_field_static_part.tex` (local correction, resolved): the printed
  expectation value of the electric field in arXiv:2006.10038v2 is its transversal
  part, which has no divergence. With static charges the Coulomb field and the
  constant field are to be added.
- `zc17_mass_term_average.tex` (false-source, resolved): arXiv:1710.11013 says that
  the expectation value of the mass terms needs no average over the gauge field. It
  is an average with the weight `p(G)`, since the state of the fermions depends on
  the configuration. A gauge-invariant state of the construction on a ring of two
  vertices is the counterexample.
- `zc17_two_point_sign.tex` (local-correction, resolved): arXiv:1710.11013 prints
  `⟨ψ†_a ψ_b⟩ = -i ℛ_{ba}` for the covariance matrix `ℛ`; the identity is
  `⟨ψ†_a ψ_b⟩ = i ℛ_{ba} + ½ δ_{ab}`, and the estimator of the mesons changes sign.
- `ebcz20_layer_norm.tex` (false-source, resolved): arXiv:2008.00882 states that the
  norm of a state with several layers is the product of the norms of the layers. The
  factorization holds for each configuration of the gauge field; the norm of the state
  is strictly smaller than the product.
- `zbwc15_alpha_positive.tex` (false-source, resolved): arXiv:1507.08837 states that the
  amplitude `α(k)` is nonnegative for all parameters `y, z`, and that the energy vanishes
  at some momentum only if `α(0,0) = 0` or `α(π,0) = 0`, also for complex `y, z`. Both hold
  for real parameters and fail for `y = 0`, `z² = i`.
- `ebcz20_clock_shift.tex` (local-correction, resolved): arXiv:2008.00882 prints
  `P† Q P = e^{iδQ}` for `Q|q⟩ = e^{iδq}|q⟩` and `P|q⟩ = |q-1⟩`; the relation is
  `P† Q P = e^{-iδ} Q`.
- `zc17_local_operator_kernel.tex` (local-correction, resolved): arXiv:1710.11013 writes the
  kernel of an operator on a set of links as a product over the links. It is a function
  of all the links of the set; the printed form fails for the projection onto `g_1 g_2 = 1`. For
  one link, as in the electric energy, the two forms agree.
- `ebcz20_electric_kernel.tex` (local-correction, resolved): in the matrix `M(Φ)` with
  which arXiv:2008.00882 evaluates the electric energy, the entries `M_{r₁r₂}` and
  `M_{l₁l₂}` are `-i tan(Φ/2)`, not `i tan(Φ/2)`; two misprints in the operator formulas
  before it are corrected.
- `ebcz20_virtual_gauss_signs.tex` (local-correction, resolved): with the virtual electric
  field `s(k_+† k_+ + k_-† k_-)` of arXiv:2008.00882 the fiducial state is invariant only
  for `z = 0`; with `s(k_+† k_+ - k_-† k_-)` it is invariant for every matrix `T`, and the
  bond identity has the sign `+`. The wave function on a lattice is gauge invariant with this
  field and the sign `s` once in the gauging operator, and with no other choice of these signs.
- `zwbc16_odd_vertex_gauss_law.tex` (local-correction, resolved): at an odd vertex the gauge
  transformation of arXiv:1607.08115 acts on the matter by `Θ̃_g`, not by its adjoint;
  with the adjoint the fiducial state is invariant only for `g² = 1`.
- `zwbc16_left_right_singlets.tex` (clarification, resolved): Statement 1 of
  arXiv:1607.08115, on the exchange of left and right transformations, holds because `SU(2)`
  is closed under complex conjugation; it fails for some subgroups of `U(2)`.
- `zwbc16_plaquette_expansion.tex` (local-correction, resolved): for `SU(2)` a Wilson loop is
  self-adjoint, so the expansion of a plaquette in arXiv:1607.08115 counts one correction
  twice and contradicts the value `z⁴/2` that follows it. On the torus every plaquette occurs
  once, with the coefficient `z⁴/4`, and its expectation value is `Re(z⁴)/2 + O(z⁵)`.
- `zwbc16_wilson_line_rate.tex` (local-correction, resolved): the rate of decay of a long Wilson
  line in arXiv:1607.08115, line 1400, is not the ratio of the two largest eigenvalues of the row
  operator with the line, but the ratio of its leading eigenvalue to that of the row operator
  without the line.
- `zwbc16_translation_conjugation.tex` (local-correction, resolved): the rule printed in
  arXiv:1607.08115, lines 976–982, for the translation of the gauge field by one site shifts the
  link operators but does not conjugate them, as the sentence around it requires.
- `zwbc16_redundant_phases.tex` (local-correction, resolved): the phases `η_u, η_r` of the `SU(2)`
  state are redundant if `t, x, z` are complex, but the phase of `z` cannot be removed; for `t = 0`
  the signs of `x` and `z` can.
- `zwbc16_bcs_sign.tex` (local-correction, resolved): with the Fourier transform of
  arXiv:1607.08115 the pairing function of the state at `x = z = 0` is
  `-2t²(sin k₁ - i sin k₂)`; the printed parent Hamiltonian belongs to this sign.
- `zwbc16_wilson_loop_orders.tex` (clarification, resolved): arXiv:1607.08115 finds the order
  `z^{4A}` of the area for the `1 × l` and `2 × 2` Wilson loops and says that larger loops
  behave differently. This begins with the `3 × 3` square, which is of the order `z^28`, not
  `z^36`; every `l × w` loop with `l, w ≥ 2` is `O(z^{3P-8})` with the perimeter `P`.
- `zcr12c_flux_bound.tex` (false source, resolved): in the simulation of the
  `SU(2)` theory in one dimension (arXiv:1211.2241, lines 316–321 and 490–496)
  the flux is said never to exceed `j = 1/2`, and the simulation to be exact to
  all orders. It is exact to the third order; on every chain with at least four
  sites the flux `j = 1` occurs in the fourth order, and the two Hamiltonians
  differ there. The bound on the flux by the triangle inequality at a vertex is
  formalized on arbitrary finite lattices.
- `zcr12c_ancilla_cutoff.tex` (scope restriction, open): the hopping mediated at second order by
  heavy fermions on the middles of the links (arXiv:1211.2241, lines 227–303 and 435–464) is
  proved with an error for every site for bosons below a cutoff, on any finite lattice; the
  bounds grow with the cutoff. The printed coefficients are correct. On an open chain the
  counterterm leaves a potential at the two end vertices, which the source does not mention.
- `zcr12_atomic_exchange.tex` (local correction, resolved): in the exchange
  Hamiltonian of atoms of spin one with the printed rates (arXiv:1204.6574, lines
  148–173), the electric energy has the coefficient `μ - Ω²/λ`, not `μ`, up to
  `O(ε)`; the difference is of the order of the plaquette term of the second step.
  The effective Hamiltonian of second order is proved on every square lattice, with
  a remainder of norm at most `486 |E| ε`.
- `zcr12_spin_penalty_coefficients.tex` (local correction, resolved): in the
  gauge theory of spins on the links from a Gauss-law penalty, `L_x L_x' + L_y L_y'`
  is `c† d' + h.c.` with `c = L₋/√2`, not twice that (arXiv:1204.6574, line 178);
  the diagonal term has both orders at every corner (line 182); and the square of
  the transverse field `2 β L_x` gives `β² {L₊, L₋}`, not `4 β² {L₊, L₋}`
  (arXiv:1208.4299, line 394). The effective Hamiltonian is proved with an explicit
  error for spins of any size and matter on any finite lattice with plaquettes.
- `rbc20_weak_coupling_product_state.tex` (false source, resolved): the ground
  state of the `ℤ₃` theory with the Gauss law at weak coupling is said to be a
  product state (arXiv:2007.11630, `Energy.tex` line 5, `appendix.tex` lines 38–39).
  For every nontrivial group and every finite lattice without loops no nonzero
  product over the links obeys the Gauss law and has trivial holonomy around a
  plaquette that follows some link once.
- `tsct20_zeno_short_time.tex` (false source, resolved): the final bounds of
  `thm:Zeno` and `thm:Zeno2` of arXiv:2006.16248, proportional to
  `t² log r / r`, are false for every odd `r` at short times. The bounds with
  two terms hold.
- `bccjs15_electric_expansion.tex` (local correction, resolved): the expansion of the
  electric energy of the Schwinger model in the spins (arXiv:1505.00279, lines 730–736)
  lacks the factor `¼` in front of the terms of the first order. The corrected identity
  holds on every chain; the printed operator is a different one on every chain with a link.
- `sbccj14_boundary_flux.tex` (local correction, resolved): arXiv:1412.0596, line 139,
  sets `L(0) = 0` for the link to the right of the site 0. The vanishing field is the one to
  the left of the chain; with the printed value the charge of the site 0 is missing on
  every link.
- `gzc17_bosonic_enhancement.tex` (local correction, resolved): the auxiliary particles
  of arXiv:1702.05492 are bosons, and a hop into an occupied vertex has the matrix element
  `√2`. The second-order term is `-(ε²/λ) Σ (U U† + U† U)`, twice the printed one (line
  1091), and the plaquette has the coefficient `-11 ε⁴/λ³`, not `-(5/2) ε⁴/λ³` (lines 517
  and 1138); the printed values belong to matrix elements equal to one.
- `qtflag19_noise_rate.tex` (local correction, resolved): white noise coupled by
  `√(2κ) Σ ξ G` gives the effective Hamiltonian `H - i κ Σ G²`; arXiv:1911.00003, line 999,
  prints `κ²`, which no normalization of the noise independent of `κ` gives.
- `bccjs13_free_condensate_sign.tex` (local correction, resolved): the condensate of the free
  staggered chain, for the operator defined in arXiv:1310.4118, lines 143–145, is not positive
  in any ground state with positive mass; the printed value, lines 155–158, is positive.
- `kcb14_boson_gauge_phase.tex` (local correction, resolved): in the gauge transformation of the
  truncated compact QED of arXiv:1407.4995, line 83, the phase of `b_{n-1}` has the wrong sign.
- `kcb14_noise_double_sum.tex` (local correction, resolved): a change of the flux on one link
  violates the Gauss law at both ends of the link, not at one site as in arXiv:1407.4995,
  line 265; the constant of the estimate changes, the scaling does not.
- `zfrc16_letter_magnetic_angle.tex` (local correction, resolved): the rotation of the control
  that gives the magnetic evolution of a plaquette is `exp(-iλ_Bτ(Q̃ + Q̃†))`; arXiv:1607.03656,
  line 139, has an additional factor 2 in the exponent.
- `zfrc16_letter_plaquette_phase.tex` (local correction, resolved): the sequence for the stator of
  a plaquette in arXiv:1607.03656, lines 277–280, contains a rotation of the control that gives a
  relative phase `i`; without it the sequence is correct.
- `bccjs15_purification_beta.tex` (clarification, resolved): the evolution of the vectorized
  identity with `H ⊗ 1 + 1 ⊗ Hᵀ` reaches the thermal operator `e^{-βH}` at the time `β/2`; the
  time is not named in arXiv:1505.00279, lines 706–722.
- `sskbdc18_pos_coulomb_constant.tex` (local correction, resolved): the linear potential between
  the charges in arXiv:1811.04899, line 102, lacks the factor `g²/2` of the electric term.
- `bec23_staggered_charge.tex` (local correction, resolved): the background charge of the staggered
  fermions in arXiv:2304.05916, line 150, stands on the even sites instead of the odd ones.
- `bec23_isospin_sign.tex` (local correction, resolved): the isospin chemical potential in
  arXiv:2304.05916, lines 678 and 690–694, has the wrong sign for the definitions given there.
- `bec23_villain_sign.tex` (local correction, resolved): a sign is missing in the exponent of the
  Villain approximation in arXiv:2304.05916, line 212.
- `bec23_pair_rotation.tex` (local correction, resolved): the Gaussian operator of
  arXiv:2304.05916, lines 268, 286 and 801–822, has a factor `½` too much, and the text and the
  printed angle fill opposite eigenvectors of the hopping matrix.
- `bec23_heisenberg_exchange.tex` (local correction, resolved): the exchange terms of the electric
  energy at half filling in arXiv:2304.05916, lines 889–901, are to be summed over distinct sites.
- `area_law_strong_coupling.tex` (scope restriction, open): the entanglement area
  law conjectured for gapped ground states (arXiv:2203.16012, `TEXT_main.tex`
  line 6) is proved for gauge theories at strong coupling, with a constant
  independent of the volume and of the cutoff, and otherwise with the gap as a
  hypothesis and a constant that depends on the cutoff.
- `area_law_subvolume.tex` (scope restriction, open): for compact QED on the
  square lattice without a cutoff, a gap at any coupling is shown to bound the
  entropy of a square of side `r` by `C r^(1 + e₀)`, `e₀ < 1`, and not by its
  boundary.
- `ssbs23_triangle_relation_scope.tex` (scope restriction, resolved): the triangle relation of
  arXiv:2311.06773 (`eq:trianglerelation`) is formalized for all sublattice scars on tori with even
  dimensions `Lx, Ly ≥ 4`. Earlier it was restricted to `Lx, Ly ≥ 6`.
- `vlhh21_noncompliant_sequence.tex` (scope restriction, open): the quantum link
  model of arXiv:2104.07040 is formalized for the link spin `1/2` only. For the
  sequence `c_j = (-1)^{j+1}`, whose protection time the source leaves open, the
  gauge symmetry is protected for times of order `V`, uniformly in the volume,
  and not longer: on six sites a resonance of second order violates it.
- `bhm25_one_link_rotor.tex` (scope restriction, open): the Hamiltonian form of the
  infinite-mass limit of arXiv:2506.00755 is formalized for one link with gauge group `U(1)`, as a
  statement on infima of Rayleigh quotients, with an error of order `1/m`.
- `bhm25_ground_energy.tex` (scope restriction, open): the Hamiltonian form of the infinite-mass
  limit of arXiv:2506.00755 is formalized for every energy level on a finite lattice, as a statement
  on min-max values of the energy forms, with and without the Gauss law, without a rate.
- `mih26_continuous_time.tex` (scope restriction, open): the limit of continuous time of the
  transfer matrix is proved for the energies, as max-min values, not for the resolvents.
- `zgz23_su2k_limit.tex` (scope restriction, open): the claim of arXiv:2304.02527
  that `SU(2)_k` gauge theories converge to the `SU(2)` Kogut–Susskind model as
  `k → ∞` names no mode of convergence. Proved on every finite trivalent
  lattice: every eigenvalue tends to the min–max value of the `SU(2)`
  Hamiltonian, and nondegenerate ground states converge up to phases. The
  `SU(2)` Hamiltonian is given by its matrix elements in the spin network basis.
  The printed Racah formula `eq:Racah` has `j₆` for `j₅` in its last factor.
- `torelon_one_loop_splitting.tex` (scope restriction, open): arXiv:2612.00849
  conjectures `Δ_N^(1) > 0` for all `N ≥ 2`. Proved for the one-loop formula of
  its Lemma `lem:polmatch`; the lemma itself, which identifies the limit of the
  physical mass difference with the formula, is not formalized.
- `wbmshv14_gauged_gap.tex` (local correction, resolved): the gap of a gauged Hamiltonian on a torus
  is bounded by the gaps of the twisted Hamiltonians, not by that of the matter Hamiltonian, and the
  flat connections at genus two are not labelled by pairs commuting with their neighbours
  (arXiv:1412.5604v3, lines 431, 1427–1429 and 1585).
- `winding_sums_eigenvalues.tex` (scope restriction, open): arXiv:1307.1416
  conjectures that three finite sums for the quark number density of
  one-dimensional `SU(3)` QCD are identical. Proved for every number of flavors
  with the average in the eigenvalue representation of the source; the Weyl
  integration formula behind it is not formalized.
- `smp12_ssla26_dimer_cut_weights.tex` (scope restriction, open): the formula for the largest
  boundary probability of dimers on a cylinder in arXiv:1108.1699 and arXiv:2601.15377 is proved for
  the square lattice, and the inequality behind it for the triangular lattice with equal weights at
  the cut. The diagonal weight `t ≠ 0, 1` and the horizontal weight `α ≠ 1` of the sources are missing.
- `bilayer_dimer_flux_free_sector.tex` (false source, resolved): arXiv:2011.10055 concludes from the
  values of the chiral subcharges that the bilayer dimer model without flux is only weakly
  fragmented. On a cylinder of any fixed even circumference from 4 on every fragment is proved to
  have an exponentially small part of the states without flux. The subcharges do not label the
  fragments; the ordered word of the dimers between the layers is a finer invariant.
- `dual_weights_resolved_terms.tex` (scope restriction, open): arXiv:1811.02817
  states that the terms `W(n, n̄, {λ_ℓ})` of its equation `final_form` are
  nonnegative. The formalization defines the term by the central projector of
  `λ_ℓ` at every link and finds a negative one for `U(2)` and `d ≥ 3`. That this
  is the printed sum over `a_ℓ, b_ℓ` is shown on paper only.
- `bcv21_polyakov_real_action.tex` (scope restriction, open): the large-`N` limit of the lattice
  Polyakov-loop model of arXiv:2111.00474 is proved at zero chemical potential, for the quadratic
  action with nonnegative couplings on a fixed finite set of sites.
- `heavy_dense_pressure.tex` (scope restriction, open): arXiv:1908.03136 gives the
  pressure for `N_c → ∞` at fixed `h₁ > 1`. The formalization takes `μ → ∞` at fixed
  `N_c`. The coefficient of `κ⁴` in the source disagrees with the exact one.
- `strong_coupling_two_flavors.tex` (scope restriction, open): arXiv:2212.11328 and
  arXiv:2112.11875 state that two-flavor strong coupling QCD in continuous time
  has no sign problem. Negative weights are proved for a Fock space model of the
  sites; its derivation from the lattice path integral is on paper. The same model with three
  flavors is used without a separate numerical check of the site integrals.
- `mm21_pair_flip_charges.tex` (local correction, resolved): arXiv:2108.10324
  expects that all configurations of the pair-flip model on the square lattice
  with at least one dimer are connected. The conserved charges of the source
  exclude this as it stands; it is proved on rectangles for each value of the
  charges.
- `bw17_scalar_qcd_flavor_exponents.tex` (scope restriction, open): arXiv:1710.08243
  expects positive weights of scalar QCD at strong coupling for more than three
  flavors when every flavor current is conserved. A negative weight is proved for
  four or more flavors with the flavors fixed on each link; the weight summed over
  the flavors at fixed exponents is not treated.
- `ms26_pair_correlator_index.tex` (local correction, resolved): the formula
  `master201` of arXiv:2611.34829 prints the index `i` on both factors; the
  second is defined with `Y_{jj}` and carries `j` in the formalization, as in
  line 296 of the source.
- `ylgi19_strict_confinement_range.tex` (local correction, resolved): the sum in the
  Hamiltonian of arXiv:1912.04300 runs to `L - 1`, where the term acts on a spin
  outside of the chain; the formalization stops at `L - 2`.
- `ydiins26_family_a_trace.tex` (scope restriction, open): for the circuits of the families `B` and
  `C` of the `ℤ₂` gauge theory on a ring (arXiv:2606.05719, line 548) the Lie algebra on the subspace
  `W` of the initial state is `su(W)` for every even `N`. For the family `A` only `su(W) ⊆` is proved;
  the source's `u(W)` needs a nonzero trace of the mass term on `W`.
- `gh24_wegner_gap.tex` (clarification, resolved): the gap of the deformed
  gauge theory with Wegner duality, arXiv:2409.10612, lines 386–485 for `ℤ₂` and
  line 500 for `ℤ_N`. The source gives no explicit constant, refers to similar
  arguments for the ground spaces of cubes, and restricts the extents. The
  formalized proof is another one, for every `N ≥ 2` and all extents at least
  `6`, with a constant that depends on neither for Potts-like terms, and on `N`
  for the authors' clock-like terms (arXiv:2512.04174, line 957).
- `lc26_gauge_twirl.tex` (false-source, resolved): arXiv:2606.20242 states that
  averaging over gauge transformations between Trotter layers removes the
  leakage out of the physical space (lines 334, 417), and that four sets of
  angles evaluate the average exactly (lines 334, 377–380). Both are false as
  stated; the formalized statements are the correct bounds.
- `schwinger_charge_sectors.tex` (scope restriction, open): arXiv:2409.13510 conjectures that the
  lowest energies of the charge sectors of the lattice Schwinger model increase with `|q|`, for every
  mass. False for some `m < 0`. Proved for even `N` if `3 m g² a³ > 1`, and
  if `a = 1/g` and `m ≥ 0`; open for small `m > 0` at other spacings.
- `mnhyb26_gauss_code_dimensions.tex` (clarification, resolved): the length
  bound of the classical Gauss's law code of arXiv:2608.00165 in `D ≥ 2`
  dimensions, left unwritten at line 340: `8 n_out ≥ ((2D+3)d + d mod 2) N`,
  and `(D+1)N` for `d = 3`.
- `srw24_css_hamming_length.tex` (local correction, resolved): in the proof
  of Lemma `lemma:asymptotic_optimality` of arXiv:2405.19293 the `r` of
  eq. `rlog` is not an integer (`M = 64` needs `127` qubits); the lemma holds
  with an inner code of disjoint affine `3`-flats, `n ≤ M + 2 log₂ M + 17`.
- `dcrt17_osss_positive_weights.tex` (scope restriction, open): Theorem
  `thm:OSSS` of arXiv:1705.03104v2 (lines 278–290) is for all monotonic
  measures on `{0, 1}^E`; `LGTLean/Net/DecisionTree.lean` requires every subset
  to have a strictly positive weight.
