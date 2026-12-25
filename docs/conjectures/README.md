# Conjectures from the lattice gauge theory literature

A register of claims that the literature on lattice gauge theory (quantum simulation, classical
simulation, theory) states as conjectures or leaves without proof. The quotations were checked
against the TeX sources on arXiv on 2026-12-24. The sweep covered 847 abstracts and the sources
of several hundred papers, searched by keyword; it is not complete.

**Status.** *Proved* and *refuted* mean a Lean theorem without extra hypotheses. *Paper argument*
means an unrefereed argument that is not formalized. *In work* names the branch.

## Settled

| Claim | Source | Status |
|---|---|---|
| The physical space of the `ℤ_N` theory with staggered fermions, `N = 2^η > 2`, has a dimension that is a power of two only for two sites: "we conjecture that `V = 2` is the only case where `D` is a power of 2 with `N > 2`" | Turco, Spagnoli, Roggero, arXiv:2607.14861, App. `app:number_physical_states` | **Proved**, for the hypercubic torus and for every connected lattice with half of the sites odd: `LGT.finrank_staggeredPhysical_hypercubicTorus_ne_two_pow`, `LGT.finrank_staggeredPhysical_ne_two_pow` |
| Non-Clifford stabilizers are needed for the physical space of the `ℤ_N` theory with `N = 2^η`, `η > 2`, in `d ≥ 2` dimensions: "It still remains to be formally shown that non-Clifford operations are actually required for `d ≥ 2` and `η > 2`, we conjecture that it is" | same, conclusions | **Proved** for the hypercubic torus of even size: no set of Clifford operators has the physical space, in the binary encoding, as its common fixed space: `LGT.binaryPhysical_ne_clifford_fixed` |
| The matrix of angles of a uniformly controlled rotation on qudits of dimensions `d_1, …, d_k`, from the decomposition of the plaquette evolution: "we conjecture our particular implementation yields an invertible `M`" when the control words are all of `ℤ_{d_1} × ⋯ × ℤ_{d_k}` | arXiv:2506.10945, `eq:conjecture` | **Proved**, for the rows and columns in any order: `LGT.isUnit_uniformControl_submatrix` |
| The truncated `U(1)` chain with a non-periodic electric field of `d = 3` values "is expected to continue to be dimensionally incompatible with stabilizer codes" | arXiv:2602.22121, App. `app: higher dimensional counting` (numerical check for `n ≤ 10000`) | **Proved**: the dimension is never a power of 3, nor of 2: `LGT.finrank_truncatedU1Physical_ne_three_pow`, `LGT.finrank_truncatedU1Physical_ne_two_pow` |
| "we conjecture that the qudit physical subspace dimension is also not a perfect power", for a general number `d` of field values | same | **Refuted** for `d = 5` and two cells, where the dimension is `25 = 5²`: `LGT.finrank_truncatedU1Physical_five` |

**First claim.** The proof computes the exact power of two in `Σ_r binom(2m, m + rN)`
(`LGT.exists_odd_wrappedCentralBinomial`): it is at most `m`, while the sum exceeds `2^m`. The
paper proves the case `N > V/2` and reports a numerical check for `V ≤ 600`.
A web search on 2026-12-24 found no earlier proof.

**Second claim.** The basis states fixed by a Clifford operator are cut out by polynomials of degree
two over `ℤ/2` in the qubit labels. Sixteen configurations, fifteen physical and one not, on which
the values of every such polynomial add up to zero, give the result. The matter matters for
`η = 3`: an exhaustive computation (not formalized) shows that for `d = 2`, `N = 8` and no matter the
Gauss law at a vertex is cut out by quadratic polynomials, so there Clifford stabilizers are enough.

**Third and fourth claims.** With `N = 2d + 1` the dimension is
`D_d(n) = (N Σ_r binom(2n, n + rN) - 4ⁿ) / 2` (checked numerically, not formalized). For `d = 3` the
recursion modulo `16` and modulo `819` excludes powers of 2 and of 3. For a general `d` a search
over `d < 400`, `n ≤ 60` finds that `D_d(n)` is a power of `d` only for `(d, n) = (5, 2)`, and never
a power of 2; neither statement is proved. The other perfect powers found, for instance
`D_5(1) = 3²` and `D_9(2) = 7²`, are not powers of `d`. That the numbers for `d = 3` (OEIS A198636)
contain no perfect power at all, as the source conjectures, is open.

## Settled or partly settled on other branches

The statements were read against the sources; the branches were not built again for this register.

| Claim | Source | Result | Branch |
|---|---|---|---|
| Sublattice scars of the spin-1/2 `U(1)` quantum link model: the charge conjugation eigenvalue `(-1)^{L_x L_y / 4}` | Sau, Stornati, Banerjee, Sen, arXiv:2311.06773 | **Proved** for all even dimensions: `LGT.QuantumLink.chargeConj_eq_of_mem_sublatticeScars` | LGTLean `claude/lgt-scar-triangle` |
| The "triangle relation" between these scars for all lattices with `L_y ≥ 4` | same | **Proved** for all scars with `O_kin = ±2` on tori with even `L_x, L_y ≥ 4`: `LGT.QuantumLink.sublatticeTriangleEquiv` | same |
| Exponentially many anomalous zero modes of the same model for `L_y = 4`, `L_x ≫ 1` | Biswas, Banerjee, Sen, arXiv:2202.03451 | **Proved**, at least `2^{L_x/2}` for even dimensions and `L_y ≥ 4`: `LGT.QuantumLink.two_pow_le_finrank_anomalousZeroModes` | same |
| "All local Hamiltonians with an exponentially degenerate nullspace feature a zero mode with area-law scaling of entanglement entropy" | Karle, Serbyn, Michailidis, arXiv:2102.13633 | **Refuted** by an area-weighted Motzkin chain with free qubits, where every zero mode has half-chain entropy at least `n log 2` on `2n` sites: `ManyBody.not_areaLawZeroModeConjecture`. The form for "generic" Hamiltonians in the discussion stays open | QICLean `claude/area-law-zero-modes` |
| The orbifold lattice gives the Wilson action as the scalar mass tends to infinity | arXiv:2506.00755 (formal derivation and Monte Carlo data) | **Proved** for the Euclidean theory on a finite lattice, with error `O(1/m²)`: `LGT.Orbifold.exists_abs_orbifoldMean_sub_wilsonMean_le`. Without the determinant term the limit has spatial links in `U(N)` and is not the `SU(N)` theory: `LGT.Orbifold.not_tendsto_orbifoldMean_wilsonMean`. The Hamiltonian statement is open | LGTLean `claude/orbifold-infinite-mass` |
| Lifetime of gauge invariance under linear protection with `c_j = (-1)^{j+1}`: "no analytic proof of a renormalized gauge theory up to a timescale exponential in `V` exists" | arXiv:2104.07040 | **Settled in the worst case** for link spin 1/2: at least of order `V` in every volume, at most of order `V/λ²` on six sites: `LGT.QuantumLinkRing.exists_noncompliant_protection`, `LGT.QuantumLinkRing.exists_le_gaugeViolation`. The initial state of the source is open | LGTLean `claude/gauge-protection-noncompliant` |
| The exact large-`N` form of the one-link `SU(N)` integral at fixed determinant charge `q = xN`: "It remains a challenge to prove this form rigorously" | Borisenko, Chelnokov, Voloshyn, arXiv:2008.00773, `Hfunct_res`, `QN_exact_largeN` | **Proved** in the reading that every coefficient of `N⁻² log H_N` in powers of `h` converges, for `0 ≤ x < 1`: `LGT.OneLink.tendsto_coeff_log_seriesH`. Convergence at a fixed real `h` is open. The closed form of the planar function itself also occurs in arXiv:2609.31189 and arXiv:2611.11670 | LGTLean `claude/sun-one-link-large-n` |
| The linearization identity between two-dimensional gauge theory and an Ising or Potts model with random weights "does not remain true literally for `SU(2)` replaced by `S⁷` or `S²`" | Skopenkov, arXiv:2012.02591 | `S⁷`: **proved**, the identity fails on a polygon with 13 faces for every `β ≠ 0`: `LGT.Euclidean.OrientedTriangulation.octonion_linearization_fails`. `S²`: **refuted** if only the set of links changes, `LGT.Euclidean.OrientedTriangulation.IsDisc.s2_linearization_one`; true if the vertex units are also restricted to `i, j, k`, `LGT.Euclidean.OrientedTriangulation.s2_linearization_imaginary_fails` | LGTLean `claude/octonion-linearization` |
| The non-local stabilizer Rényi entropy is attained at the Schmidt coefficients in decreasing binary order | Sierant, arXiv:2609.13106, `conj:cb`; used for gauge theories in arXiv:2609.28634 | **Partial**, the general conjecture is open: the case of local permutations with phases for all spectra, `StabilizerEntropy.stabilizerPurity_le_schmidtState_of_norm_eq`; all local unitaries for steps at ranks `2^k`, `StabilizerEntropy.nonlocalEntropy_eq_of_dyadic`, and for balanced cuts at ranks `2^n - 2^i`, `i ≤ n - 2`, `StabilizerEntropy.nonlocalEntropy_eq_of_codyadic` | QICLean `claude/nonlocal-magic-cb` |
| Entanglement area law and PEPS approximation for gapped gauge theories in 2+1 dimensions | Assumed in tensor network work; proved in 1+1 dimensions in arXiv:2203.16012 | **Partial**: an area law at strong coupling for `SU(2)`, compact QED and `ℤ_N`; PEPS of polynomial bond dimension on the open square lattice, with constants that depend on the cutoff. At any coupling only under a gap on the full link space, again with constants that depend on the cutoff. Without a cutoff: the area law is proved given the gap, see `area_law_compact_group.md`, and so is an approximation by gauge-invariant PEPS of polynomial bond dimension with the error `3/(2 L)`, also with commuting matter, see `peps_without_cutoff.md` (with matter from a gap on all states; on the gauge-invariant states see the plan `physical_gap.md`); for `SU(N)` at strong coupling both hold without a hypothesis on the gap | LGTLean `claude/lgt-area-law-2d` |

## In work

The entanglement area law in two space dimensions at any coupling, from a gap alone, with a constant
that does not depend on the cutoff of the links, for compact QED: `area_law_2d.md`, continued on
`claude/area-law-no-cutoff`. **Proved** so far, with the gap as a hypothesis: the weaker bound
`S ≤ C r^(1 + e₀)`, `e₀ < 1`, for squares of side `r` (`LGT.CompactQED.exists_entropy_restrictVector_le_rpow`);
positive constraints whose gap does not see the on-site terms
(`LGT.ProductTerms.exists_positiveConstraints_onsite`); and a cutoff of order `log n` near a region of
size `n`, for every size of the lattice (`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le`). The later
steps of the proof for spins remain to be repeated with these. The next one, the bootstrap round, is stated
in `area_law_bootstrap.md`; it is open, and the thresholds that make its recursion close are proved. The open part
is reduced, on paper, to two statements about a state and local terms (`area_law_scan.md`). A weaker law with a power of `log L` has
a plan of proof on paper: `area_law_log.md`.

The gap at strong coupling, which is the only hypothesis of the area law: `compact_qed_gap.md` for compact QED and
`compact_group_gap.md` for a compact gauge group, with the constants of the two proofs.

The area law for the entropy of the gauge-invariant algebra of a region: `area_law_gauge_algebra.md`, in Lean, with the formula for the sectors of the electric centre of a nonabelian group (`LGT.YangMills.IsLinkBasis.algebraEntropy_gaugeAlgebra_eq_sectors`).

The area law of `SU(N)` at strong coupling in any dimension, by the expansion: `area_law_expansion_nonabelian.md`, in Lean (`LGT.YangMills.IsLinkBasis.exists_groundVector_expansion`).

The area law of the Wilson loops of the pure gauge theory at strong coupling, for the ground state of the untruncated Hamiltonian: `wilson_loop_area_law.md`, in Lean (`LGT.YangMills.wilsonLoop_area_law_specialUnitary`). It is not the area law of the entropy.

The `ℤ₂` gauge theory in `2 + 1` dimensions with a gap in both phases, an area law of the Wilson loops in one and a perimeter law in the other: `z2_perimeter_law.md`, in Lean (`LGT.Z2.gap_and_wilsonLoops`). A known phenomenon.

Gap, topological entanglement and confinement in the plane: `gap_and_confinement.md`. In Lean: if a static charge is invisible on the two halves of an annulus, an open 't Hooft line with any dressing has expectation value zero (`LGT.YangMills.IsLinkBasis.norm_inner_centerLine_le`); a gap on the gauge-invariant states gives exponential clustering on every finite lattice (`LGT.YangMills.IsLinkBasis.exists_clustering`), and on a torus winding Wilson loops with mean zero and decaying correlations (`LGT.YangMills.IsLinkBasis.exists_windingLoop_correlation_le`). On paper: a deconfined static charge forces a topological term in the ground state, and without that term a charge is visible in every annulus around it. That the energy then grows needs a stability hypothesis beyond the gap.

PEPS of `SU(N)` at strong coupling in any dimension from the expansion, to any accuracy: `peps_from_expansion.md`, in Lean (`LGT.YangMills.IsLinkBasis.exists_groundVector_network`), with symmetric tensors as a corollary. With heavy fermions, for every `N`: fermionic PEPS with a gauge-invariant state, in Lean (`LGT.YangMills.exists_groundVector_fermionicNetwork_specialUnitary`, `exists_groundVector_fermionicNetwork_hypercubic`).

Thermal states, at every coupling, mass and temperature, without a gap: `thermal_states.md`. The area law of the mutual information on all states is in Lean, without a cutoff (`LGT.YangMills.exists_thermalState_specialUnitary`), by the known argument; the gauge-invariant states and tensor networks are open in Lean.

The seventh Casimir operator of a trivalent `SU(3)` vertex (arXiv:2407.19181): `seventh_casimir.md`. That its lowest eigenvalue is zero in every sector, and nondegenerate, is in Lean (`LGT.SU3Vertex.isLeast_eigenvalue`, `finrank_sector_inf_ker`); that the whole spectrum is nondegenerate is open in dimension at least three. The classical cubic missing-label operator is nondegenerate in every sector, in Lean (`LGT.SU3Vertex.exists_orthonormal_cubic`). The search that led to it: `link_model_candidates.md`.

## Candidates

| Claim | Source | Remark |
|---|---|---|
| The truncated `U(1)` theory with a non-periodic electric field is dimensionally incompatible with stabilizer codes in higher space dimensions, and for every `d` other than the exception above | arXiv:2602.22121 | See the third and fourth settled claims; the case `d = 2` in 1+1 dimensions is proved in the source |
| The dimensions for `d = 3` contain no perfect power | same | A question on exponential Diophantine equations |
| `SU(2)_k` Kogut–Susskind models converge to `SU(2)` as `k → ∞` | arXiv:2304.02527 | Exact there for one plaquette |
| Lattice decay rule for the vacua of gapped 1+1-dimensional gauge theories: "We conjecture that this rule can be used in any gapped (1+1)D gauge theory" | arXiv:2601.16262, `sec:lattice_decay` | The count of vacua is representation theory; the continuum limit is not |
| The states with the largest integer energies `±n_0` of a fragmented spin chain are bubble eigenstates for every length | arXiv:2106.14897 | Exact diagonalization there for `L = 16, 18, 20`. A search here over all clusters of at most 26 sites finds no counterexample among clusters on part of the ring; no proof |
| Equal spacing of the AKLT scar tower for every extensive local Hamiltonian | arXiv:2601.14206 | Proved there for Dicke states; not a gauge theory |
| Sharpness of the deconfinement transition of Potts lattice gauge theory | arXiv:2207.08339, `conj:sharpness` | Classical statistical mechanics |
| Wilson's area law for loops at every coupling, mass gap and continuum limit in four dimensions | Chatterjee, arXiv:1803.01950, `pblmarea`, `pblm1` | Out of reach of the methods here. At strong coupling see [`wilson_loop_area_law.md`](wilson_loop_area_law.md) |
| The one-loop splitting of the two torelon polarizations is positive for every size: "we conjecture that `Δ_N^{(1)} > 0` (`N ≥ 2`)" | arXiv:2612.00849, `conj:polsign` | Interval arithmetic there for seven sizes up to `N = 16`. A proof needs an error bound for the continuum limit and a finite computation |
