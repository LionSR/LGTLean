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
| The "triangle relation" between these scars for all lattices with `L_y ≥ 4` | same | **Proved** for all scars with `O_kin = ±2` on tori with even `L_x, L_y ≥ 4`: `LGT.QuantumLink.sublatticeTriangleEquiv`. That each of the three spaces has dimension one beyond `4 × 4` is open | same |
| Exponentially many anomalous zero modes of the same model for `L_y = 4`, `L_x ≫ 1` | Biswas, Banerjee, Sen, arXiv:2202.03451 | **Proved**, at least `2^{L_x/2}` for even dimensions and `L_y ≥ 4`: `LGT.QuantumLink.two_pow_le_finrank_anomalousZeroModes` | same |
| "All local Hamiltonians with an exponentially degenerate nullspace feature a zero mode with area-law scaling of entanglement entropy" | Karle, Serbyn, Michailidis, arXiv:2102.13633 | **Refuted** by an area-weighted Motzkin chain with free qubits, where every zero mode has half-chain entropy at least `n log 2` on `2n` sites: `ManyBody.not_areaLawZeroModeConjecture`. It is false also on translation-invariant rings of odd length with one chiral involution for all sites, `ManyBody.not_ringAreaLawZeroModeConjecture`, and for almost every value of a coupling in a continuous family of such rings, `ManyBody.not_genericCouplingAreaLawZeroModeConjecture`. Open are even rings, and "generic" read as almost every Hamiltonian of a symmetry class that forces the nullspace | QICLean `claude/area-law-zero-modes` |
| The orbifold lattice gives the Wilson action as the scalar mass tends to infinity | arXiv:2506.00755 (formal derivation and Monte Carlo data) | **Proved** for the Euclidean theory on a finite lattice, with error `O(1/m²)`: `LGT.Orbifold.exists_abs_orbifoldMean_sub_wilsonMean_le`. Without the determinant term the limit has spatial links in `U(N)` and is not the `SU(N)` theory: `LGT.Orbifold.not_tendsto_orbifoldMean_wilsonMean`. In the Hamiltonian formulation, on a finite lattice for every `N ≥ 1` and at a fixed ratio of the masses, the ground energy minus that of the scalars without the magnetic terms converges to the ground energy of the Kogut–Susskind form, both as infima of Rayleigh quotients: `LGT.Orbifold.tendsto_orbifold_groundEnergy`. For one `U(1)` link the lowest level of angular momentum `ℓ` lies `ℓ²/2 + O(1/m)` above that of angular momentum zero: `LGT.Orbifold.OneLink.exists_abs_level_sub_le`. Excited levels for `SU(N)`, the dynamics, and uniformity in the volume are open | LGTLean `claude/orbifold-infinite-mass` |
| Lifetime of gauge invariance under linear protection with `c_j = (-1)^{j+1}`: "no analytic proof of a renormalized gauge theory up to a timescale exponential in `V` exists" | arXiv:2104.07040 | **Settled in the worst case** for link spin 1/2: at least of order `V` in every volume, at most of order `V/λ²` on six sites: `LGT.QuantumLink.exists_noncompliant_protection`, `LGT.QuantumLink.exists_le_gaugeViolation`. For the initial state of the source it depends on the mass: for `μ = 0` it is violated at the time of order `V/λ²` on ten sites, `LGT.QuantumLink.exists_le_gaugeViolation_sourceConfig`; for `μ ≠ 0` the violation on four sites is at most `C/V²` at all times, `LGT.QuantumLink.exists_forall_gaugeViolation_le`. Larger volumes and link spin above 1/2 are open | LGTLean `claude/gauge-protection-noncompliant` |
| The exact large-`N` form of the one-link `SU(N)` integral at fixed determinant charge `q = xN`: "It remains a challenge to prove this form rigorously" | Borisenko, Chelnokov, Voloshyn, arXiv:2008.00773, `Hfunct_res`, `QN_exact_largeN` | **Proved** in the reading that every coefficient of `N⁻² log H_N` in powers of `h` converges, for `0 ≤ x < 1`: `LGT.OneLink.tendsto_coeff_log_seriesH`. At a fixed real `h` it is proved for `0 < x < 1` and `h² < (1 - x^{1/3})³`, `LGT.OneLink.tendsto_log_seriesH_rpow`; for every real `h` and `x > 0` the limit exists and is explicit, `LGT.OneLink.exists_tendsto_log_seriesH`, and gives the free energy of the `SU(N)` integral over the Haar measure as a supremum over the charge, `LGT.OneLink.tendsto_log_integral_SU`. The critical line of the source holds, `LGT.OneLink.freeEnergy_eq_iff`, and for `0 < h < 1` the transition is of third order with an infinite third derivative on one side, `LGT.OneLink.tendsto_third_right`. Corrections in `1/N²` are open. The closed form of the planar function itself also occurs in arXiv:2609.31189 and arXiv:2611.11670 | LGTLean `claude/sun-one-link-large-n` |
| The large-`N` limits of the `SU(N)` and `U(N)` one-link integrals differ "unless `Re A = Re B`" | The same source, Introduction and Summary | **Refuted**, for the integrals over the Haar measure: `A = diag(2, 1/2, 2, 1/2, …)`, `B = A⁻¹` has equal limits for every `h ≥ 0`; see `LGT.OneLink.tendsto_log_sunSeriesDiag_alt` and `LGTLean/Examples/OneLink/HaarSource.lean`. The substitution `U → gU` with `g ∈ SL(N, ℂ)` explains it. For `A = e^μ C`, `B = e^{-μ} C⁻¹` with `det C > 0` and `μ + N⁻¹ log det C` constant, the limits agree for all `h > 0` exactly if `det A = det B` | LGTLean `claude/sun-one-link-large-n` |
| The linearization identity between two-dimensional gauge theory and an Ising or Potts model with random weights "does not remain true literally for `SU(2)` replaced by `S⁷` or `S²`" | Skopenkov, arXiv:2012.02591 | `S⁷`: **proved**, the identity fails on a polygon with 13 faces for every `β ≠ 0`: `LGT.Euclidean.OrientedTriangulation.octonion_linearization_fails`. `S²`: **refuted** if only the set of links changes, `LGT.Euclidean.OrientedTriangulation.IsDisc.s2_linearization_one`; true if the vertex units are also restricted to `i, j, k`, `LGT.Euclidean.OrientedTriangulation.s2_linearization_imaginary_fails` | LGTLean `claude/octonion-linearization` |
| `SU(2)_k` Kogut–Susskind models "converge to the standard SU(2) Kogut-Susskind model as k → ∞" | Zache, González-Cuadra, Zoller, arXiv:2304.02527; exact there for one plaquette, otherwise numerical | **Proved** for the low spectrum on every finite trivalent lattice, `g ≠ 0`, `a > 0`: every eigenvalue, counted from below, converges to the min–max value of the limit, `LGT.QDeformed.SpinNetworkLattice.tendsto_minMaxValue_qHamiltonian`; the ground states converge if the two lowest values of the limit differ, `LGT.QDeformed.SpinNetworkLattice.exists_groundState_limit`, which holds for `g⁴ > (8/3) ∑_□ 3^{n(□)}` with `n(□)` the number of links of a plaquette, `LGT.QDeformed.SpinNetworkLattice.exists_groundState_limit_strongCoupling`. The error of every eigenvalue is at most `C / (k + 2)²`, `LGT.QDeformed.SpinNetworkLattice.exists_abs_minMaxValue_sub_le`. Uniformity in the volume is open. arXiv:2603.15820 discusses the limit of the matrix elements only | LGTLean `claude/octonion-linearization` |
| The non-local stabilizer Rényi entropy is attained at the Schmidt coefficients in decreasing binary order | Sierant, arXiv:2609.13106, `conj:cb`; used for gauge theories in arXiv:2609.28634 | **Partial**, the general conjecture is open: the case of local permutations with phases for all spectra, `StabilizerEntropy.stabilizerPurity_le_schmidtState_of_norm_eq`; all local unitaries for steps at ranks `2^k`, `StabilizerEntropy.nonlocalEntropy_eq_of_dyadic`, and for balanced cuts at ranks `2^n - 2^i`, `i ≤ n - 2`, `StabilizerEntropy.nonlocalEntropy_eq_of_codyadic`. For balanced cuts and steps at both kinds of ranks there are linear-programming certificates in floating point only, neither exact nor in Lean | QICLean `claude/nonlocal-magic-cb` |
| Entanglement area law and PEPS approximation for gapped gauge theories in 2+1 dimensions | Conjectured for gapped systems and proved in 1+1 dimensions in arXiv:2203.16012 | **Proved** for the pure theory of a compact matrix group on the open square lattice, without a cutoff and at any coupling, from a gap on the gauge-invariant states: `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_physical_gap`, and with gauge-invariant PEPS of polynomial bond dimension `exists_hasInvariantPEPS_of_physical_gap`. For `SU(N)` with `20 N ≤ g⁴ C_F` the gap is proved too: `LGT.YangMills.exists_configEntropy_le_specialUnitary`. Light matter, three space dimensions and the gap at weak coupling are open | LGTLean `claude/dazzling-cray-cl70g8`, record `area_law_overview.md` there |

## In work

The open parts named in the rows above, on the same branches.

## Candidates

| Claim | Source | Remark |
|---|---|---|
| The truncated `U(1)` theory with a non-periodic electric field is dimensionally incompatible with stabilizer codes in higher space dimensions, and for every `d` other than the exception above | arXiv:2602.22121 | See the third and fourth settled claims; the case `d = 2` in 1+1 dimensions is proved in the source |
| The dimensions for `d = 3` contain no perfect power | same | A question on exponential Diophantine equations |
| Lattice decay rule for the vacua of gapped 1+1-dimensional gauge theories: "We conjecture that this rule can be used in any gapped (1+1)D gauge theory" | arXiv:2601.16262, `sec:lattice_decay` | The count of vacua is representation theory; the continuum limit is not |
| The states with the largest integer energies `±n_0` of a fragmented spin chain are bubble eigenstates for every length | arXiv:2106.14897 | Exact diagonalization there for `L = 16, 18, 20`. A search here over all clusters of at most 26 sites finds no counterexample among clusters on part of the ring; no proof |
| Equal spacing of the AKLT scar tower for every extensive local Hamiltonian | arXiv:2601.14206 | Proved there for Dicke states; not a gauge theory |
| Sharpness of the deconfinement transition of Potts lattice gauge theory | arXiv:2207.08339, `conj:sharpness` | Classical statistical mechanics |
| Wilson's area law for loops at every coupling, mass gap and continuum limit in four dimensions | Chatterjee, arXiv:1803.01950, `pblmarea`, `pblm1` | Out of reach of the methods here |
| The one-loop splitting of the two torelon polarizations is positive for every size: "we conjecture that `Δ_N^{(1)} > 0` (`N ≥ 2`)" | arXiv:2612.00849, `conj:polsign` | Interval arithmetic there for seven sizes up to `N = 16`. A proof needs an error bound for the continuum limit and a finite computation |
