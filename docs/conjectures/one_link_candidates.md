# Candidates after the `SU(N)` one-link integral

Search of 2026-12-25 for claims that their authors leave unproved, about group integrals, large-`N`
formulas and exactly solvable lattice gauge models. The TeX sources on arXiv were searched by
keyword; the search was not exhaustive.

| Claim | Source | Remark |
|---|---|---|
| The numerators `B_s(z)` of the coefficients of the planar one-link integral, `R_s(u) = u B_s(−u)/(1+u)^{3s+1}`, count the description trees of type `(2,2)` with `s` edges by the statistic `ν − 2` | Voloshyn, arXiv:2611.11670, `eq:gww-tree-refinement`; arXiv:2609.31189; OEIS A336110 | **Chosen.** Stated as a conjecture, checked there for `s ≤ 9`; checked here for `s ≤ 18`. No proof found. **Proved** in Lean for every `s`, see `description_trees.md` |
| Leading term of the `SU(N)` Weingarten function: `Wg^{N,q}(σ) = N^{−r} (N!)^{−q} (δ_{σ,1} + O(1/N))` | Borisenko, Chelnokov, Voloshyn, arXiv:1812.06069, `WgSUN_asymp` | False for `q ≥ 2`: the prefactor is `∏_{i<N} i!/(i+q)!`, for `q = 2` equal to `1/(N! (N+1)!)`; true for `q ≤ 1`. Second choice. **Refuted** in Lean for `q ≥ 2`, with the correct leading term proved, see `weingarten_su_asymptotics.md` |
| No further phase transition of the mean-field `SU(N)` Polyakov-loop model above its critical surface: "we could not prove it analytically" | arXiv:2111.00474, text after `Fren_sun_large_beta` | Reachable with the free energy proved here, but the claim depends on the range of couplings. Third choice. **Proved** in Lean for `S_g = b ρ²`, `0 ≤ b < 1`, with the source's saddle-point free energy, see `polyakov_no_further_transition.md` |
| Factorization of the generic discriminant of the hierarchy of differential recursions | arXiv:2609.31189, Conjecture "Universal discriminant" | Resultants of growing degree; far from the present tools |
| Orders of the transitions of a unitary matrix model with determinant insertions, "more rigorous ways" wanted | arXiv:2102.11305, conclusions | Not one precise statement |
| Eigenvalue-density formula for the average of characters at a large representation | arXiv:1108.2712 | Asymptotic conjecture supported by a saddle point; status after 2011 not checked |
| Pressure `p ~ N_c` in the baryon-condensed regime of heavy dense QCD to all orders in the hopping expansion | arXiv:1908.03136 | Known through three orders; no closed statement to all orders |
| Exact Polyakov-loop models with static determinant at large `N` | arXiv:2512.07026, arXiv:2507.00689 | Derivations by saddle point, no isolated conjecture found |

## Second search, 2026-12-25

The later papers of the same authors, and the literature on principal chiral and Polyakov-loop models at
large `N`. The keyword search covered the TeX sources of about a dozen papers.

| Claim | Source | Remark |
|---|---|---|
| The critical surface of the simplicial chiral models is `β_c = 1/d` for all `d` | hep-th/9508015, hep-lat/9609003 | Stated as a conjecture from numerics, solved there for `d ≤ 4` and `d → ∞`. **Proved** in Lean from the source's effective action, see `simplicial_chiral_critical.md` |
| At criticality, `(a_c + b_c)/2` and `a_c b_c` have `1/d` expansions with integer coefficients | hep-lat/9609003, after `β_c d = 1` | "found numerically to be integer numbers up to order `d^{−8}`". **Proved** in Lean to all orders, see `simplicial_integer_expansion.md` |
| Chiral chains with `L ≥ 7`: `β_c < 1/2` and exponent `α = −1` | hep-lat/9609003, Section on chiral chains | "We expect"; a scenario from strong-coupling series, no solution known for `L ≥ 5` |
| The large-`N` transition of the two-dimensional principal chiral model is the limit of the determinant transition of `U(N)` | Green and Samuel, quoted in hep-lat/9609003 | Called a conjecture there; partial Monte Carlo support; out of reach |
| Complex and real screening masses in three regions, with no transition between them | arXiv:2111.07103, 2311.03907 | The free-energy part is `polyakov_no_further_transition.md`; the masses come from a quadratic expansion around the saddle point |

## Third search, 2026-12-25

The statements that the review hep-lat/9609003 marks as numerical, expected or conjectured.

| Claim | Kind of evidence there | Remark |
|---|---|---|
| Integer coefficients of the `1/d` expansions at the criticality of the simplicial models | fits through order 8 | **Chosen and proved**, see `simplicial_integer_expansion.md` |
| First-order transition for `d > 4`, `r_c = a_c² > 0` | numerical | **Proved** in Lean for every `d > 4`, uniformly in `N` (`exists_critical_ge`), and for the limit `N → ∞` (`simplicial_first_order`), see `simplicial_chiral_critical.md` |
| Chiral chains with `L ≥ 7` have `β_c < 1/2` and `α = −1` | "we expect", strong-coupling series | No solution is known for `L ≥ 5`, no equation to start from |
| Hyperscaling `2ν = 2 − α` for the double-scaling exponents of chiral chains, "expected to hold for all `L`" | numerical at `L = 4`, a few percent | `ν` is defined through complex zeros at finite `N`; no precise statement for general `L` |
| The transition of the two-dimensional principal chiral model is the limit of the determinant transition of `U(N)` (Green and Samuel) | partial Monte Carlo | Out of reach |

## Fourth search, 2026-12-25: zeros of the one-plaquette partition function

`Z_N(x) = det I_{j−k}(x)`, `x = 2/g²`, `x = N t`; `κ(t) = |t e^{√(1−t²)}/(1+√(1−t²))|`, so that `κ < 1`
near `t = 0` is Kapteyn's domain for Bessel functions. The two best targets. Both are now proved in Lean, (A)
without the approach of the zeros to the boundary; see `one_plaquette_zeros.md`. The table is as written before:

| Target | Source | Test | Idea |
|---|---|---|---|
| **(A) No zero of `Z_N` in the single-cut strong-coupling region `κ(t) ≤ 1`**, and the zeros reach its boundary as `N → ∞` | hep-lat/9307016, footnote before Table `tab:Bess_zeros` (TeX lines 1234–1240): the exact domain of the zeros at `N = ∞` "is an interesting open problem which remains to be solved", with a form "conjectured […] on the basis of numerical evidence" by Kölbig and Rühl, Z. Phys. C 12 (1982) 135. 2604.00095, TeX lines 471 and 481: "The zeros are evidently aligning with the large-N instanton condensation lines", "We expect the zeros to densely fill the whole multi-cut region" | `scripts/numerics/check_gww_zeros.py`: every zero found has `κ > 1`; the least value is 1.89, 1.54, 1.30 for `N = 4, 6, 10`, and 1.18 for `N = 16` in a separate run | The Borodin–Okounkov formula `e^{−x²/4} Z_N = det(1 − K_N)` and Kapteyn's inequality `\|J_m(m t)\| ≤ κ(t)^m` bound the trace norm of `K_N` by a multiple of `κ^{2N}`. This gives no zeros on compact subsets of `κ < 1` for large `N`. An `N`-uniform statement up to `κ = 1`, and the density of the zeros outside, are harder |
| **(B) For even `N` no zero is purely imaginary** | hep-lat/9307016, TeX lines 1224–1231: zeros come in quadruplets "unless it is purely imaginary"; 2604.00095, TeX line 481: "in each the upper and lower half plane, there are `N/2` trajectories of zeros". The statement (B) is ours, read off from these | the same script: `Z_N(iy) > 0` for `N = 2, 4, 6, 8` at `y = 0.1, …, 39.9`; 11 or 12 sign changes for `N = 1, 3, 5, 7` | `N = 2`: `J_0² + J_1² > 0`. In general the determinant splits as `det(I_{j−k} − I_{j+k}) · det(I_{j−k} + I_{j+k})` with shifted indices, and at `x = iy` the two factors should be complex conjugates; it remains that the real and imaginary parts have no common zero |

The identification of the boundary of the strong-coupling region with `κ = 1` is ours, from the instanton
action `arccosh(1/t) − √(1−t²)`. The paper of Kölbig and Rühl was not available here, and the search for
proofs was not exhaustive.

## Fifth search, 2026-12-25: unproved statements on unitary matrix models

Ten keyword queries on arXiv abstracts and the TeX sources of about twenty papers; not exhaustive. Line numbers
refer to the TeX sources. **(C) is now proved** in Lean with the bound `k − 1`, see `gww_master_field.md`; **(D)** is
proved in Lean for the averages, as asymptotic expansions at fixed `g > 1`, together with the forms
of `W_3` and `⟨Tr U Tr U²⟩_c`, see `gww_genus_expansion.md`. The table is as written before.

| Target | Sentence | Test | Provable? |
|---|---|---|---|
| **(C) The "master field" of the Gross–Witten–Wadia model**, Okuyama, arXiv:1705.06542, lines 688–711, `eq:master-wind` | "it is natural to conjecture that the `N×N` matrix `M_0^{-1}M_1` can be thought of as a 'master field' of GWW model"; "we have checked numerically that the expectation values of winding Wilson loops are also reproduced from the trace of master field in the large `N` limit": `⟨Tr U^k⟩ = Tr (M_0^{-1}M_1)^k`, `N ≫ 1` | `scripts/numerics/check_gww_master_field.py`: the difference is at most 0.34 for `k ≤ 4`, `N = 3, 10, 25`, `g = 1/2, 1, 3/2, 4`. Where both sides are exponentially small they differ by a factor of about `k`, so the relation holds at order `N` only | **Yes, short.** `M_0^{-1}M_1` is multiplication by `z` compressed to the polynomials of degree `< N`, and `M_0^{-1}M_k` the same for `z^k`. Both `(M_0^{-1}M_1)^k` and `M_0^{-1}M_k` are contractions for the inner product `M_0` and agree on the polynomials of degree `< N − k`. So the traces differ by at most `2k`, for every `N`, every `g` and every positive weight on the circle. The argument is standard for orthogonal polynomials on the circle. In Lean the formula `⟨Tr U^k⟩ = Tr M_0^{-1}M_k` (`eq:exact-tr`, proved in the source) is needed too |
| **(D) The form of the genus expansion in the gapped phase**, arXiv:1707.09625, lines 991 and 1190–1192 | "the starting point is an educated guess for the `g` dependence of the coefficients […] Such expressions should be proved rigorously": the coefficient of `N^{−2p}`, `p ≥ 2`, in `W_1` is `(g−1)^{2−3p} Σ_{n≤p−2} c_{p,n} g^n` | Not tested here | **Probably, longer.** For `W_1` the discrete Painlevé II equation gives a recursion for the coefficients as rational functions of `g`. The order of the pole at `g = 1` should follow by induction; the regularity at `g = 0` and the degree of the numerator need a cancellation. The forms for `W_k`, `k ≥ 2`, are further statements |

Considered and set aside: the conjecture on the first Borel singularities of Itzykson–Zuber integrals (arXiv:2612.20536,
`conj:stokes`, proved there for `N = 2`), precise but far from the present tools; the limit of moments of determinants
of random unitary pencils (arXiv:2506.04400), whose missing part is an analytic domain of convergence.

## Sixth search, 2026-12-26: unitary matrix models and large-`N` lattice gauge theory, 2018–2026

Sixteen keyword queries on arXiv abstracts (159 papers), then a keyword search in the TeX sources of about forty. Not exhaustive.
Line numbers refer to the TeX sources.

| Target | Sentence | Test | Remark |
|---|---|---|---|
| **(E) Character expansion of the Itzykson–Zuber pair correlator**, arXiv:2611.34829, line 210, and arXiv:2612.07961, lines 3945 and 4218 | "We propose the following Schur formula […] at arbitrary matrix size `N`"; a general proof is listed among "the most important open problems" | Exact agreement for `N = 2, 3, 4`, `\|λ\| ≤ 6, 6, 5`, with one case of three removable boxes that the source does not check | **Formalized** in Lean for every `N` (`LGT.OneLink.hasSum_pairTerm`), see `iz_pair_correlator.md`; a removed preprint had claimed a proof |
| Real roots and interlacing of the deformed monotone Hurwitz numbers, from integrals over Grassmannians, arXiv:2308.04015, lines 909 and 926 | "conjecture on the basis of overwhelming empirical evidence" | 1430 checks of the authors | Precise; no recursion that preserves interlacing is known to us. The limit of the roots as `g → ∞`, line 945, looks easier |
| Correction terms in the left tail of the higher Tracy–Widom distributions of multicritical unitary models, arXiv:2105.00509, line 1192 | "using the analogy to the `p = 2` case […] we can conjecture" | none here | Needs Riemann–Hilbert analysis |
| Endpoint `n = N²/4` of the density of states in the counting of two-matrix singlets, quoted in arXiv:2609.12588, line 1212 | "numerical evidence" | none here | No closed statement at finite `N` |
| Validity of quenched Eguchi–Kawai reduction at large coupling, arXiv:2009.09539, line 221 | "remains a conjecture" | – | Out of reach |

The bound on Weingarten functions up to `n = o(N^{2/3})` conjectured by Collins and Matsumoto is proved in arXiv:2502.15892.

## Seventh search, 2026-12-26

The runners-up of the sixth search, then 21 more keyword queries on arXiv abstracts (38 further papers). Not exhaustive.

| Target | Sentence | Test | Remark |
|---|---|---|---|
| **(F) Zeros of the deformed monotone Hurwitz polynomials at large genus**, from integrals over Grassmannians, arXiv:2308.04015, lines 945–951, `con:largeg` | "As `g → ∞`, the roots […] approach the values `−(d−2)/1, −(d−3)/2, …, −1/(d−2), 0`. Moreover, the convergence to a number less than `−1` is increasing from below" | `scripts/numerics/check_deformed_hurwitz_roots.py`: eleven profiles with `d ≤ 6`, `g = 8, …, 16` | Checked and set aside. **Not open in its eventual form.** An anonymous unrefereed preprint, Zenodo 24546686 (2026-11-26), claims it for every profile, and states that the limits already follow from work of Accadia, Lewański and Ruzza (arXiv:2604.12880), of which only the abstract was read here. We found the same mechanism before seeing it, below. **False from the start of the sequence**: for `(2,2)` the smallest zero is `−2`, the limit, at `g = 0` and `−2.079` at `g = 1`; also observed in the preprint |
| Real roots at genus zero | arXiv:2308.04015, `con:realrooted` | – | Claimed as proved in arXiv:2612.31266; positive genus open |

Mechanism of (F), on paper. The generating function in `h` is `Σ_λ f^λ χ^λ(μ)/d! ∏_□ (1−(1−t)hc)/(1−hc)`, minus products over the
splittings of `μ`. The poles nearest to zero are `h = ±1/(d−1)`, from `λ = (d)` and `(1^d)`, and their residue is proportional to
`∏_{c=1}^{d−1} (d−1−c+ct)`. At the zero with index `c` the poles `±1/(d−2)` give a term proportional to `(a−2)(d−2+m_1)`,
`a = (d−1)/c`, `m_1` the number of parts equal to one. Its factor `a − 2` changes sign at the zero `−1`.

## Eighth search, 2026-12-26: generalized symmetries and anomalies on the lattice

Twenty arXiv queries, 269 papers not seen in the earlier searches, the TeX of about 36 read
for conjectures.

- **Settled:** arXiv:2612.10180v2, symmetries of the Onsager charges of staggered fermions in
  general dimension; see `staggered_onsager_flavor.md`.
- **Second candidate, open:** arXiv:2501.12514v3, line 547, `eq:DDdagger`: "We conjecture that
  the dual formula to be" D^{(g)} D^{(g)†} = ∑_ĝ χ_ĝ(g) Õ_ĝ for the duality operator from the
  g-twisted sector when a finite group is gauged. For the standard lattice gauging map it should
  follow from column orthogonality of characters; the source gives no general definition of
  D^{(g)}, and neither the argument nor a numerical check has been carried out.
- Not pursued: 2412.01886 (statistics of excitations and cohomology of Eilenberg–MacLane
  spaces), 2608.12455 (Conjecture 1, line 1000, fermionic symmetries in 2+1 dimensions),
  2611.22928 (non-invertible cellular automata, line 1343, partly proved in a companion paper).

## Ninth search, 2026-12-26: lattice chiral symmetry and anomalies, 2022–2026

Sixteen arXiv queries, 241 results; the TeX of about 40 papers searched for conjectures and open
questions.

- **Answered for the named cluster with a shifted duality:** arXiv:2612.39163, line 2481; see
  `kw_nonpalindromic_unit_cell.md`. It concerns a spin chain, not a gauge theory.
- Too broad or physical to settle: 2501.10862, line 1021 (shift and time-reversal anomalies against
  gravitational anomalies); 2505.20436, lines 1861–1878 (propagator zeros in symmetric mass
  generation); 2507.21209 (classification of lattice anomalies).

## Tenth search, 2026-12-26: dualities and non-invertible symmetries of lattice gauge theories

Eighteen arXiv queries (two failed), 185 results; the TeX of 34 papers searched.

- **Already proved elsewhere:** arXiv:2607.14861, lines 347, 1256 and 1189 (number of physical states;
  non-Clifford stabilizers), both in Lean on the branch `claude/eloquent-newton-i1a11c`; see
  `physical_states_power_of_two.md` for a second proof of the first.
- Not a precise statement: 2409.10612, line 506 (the nine-fold degeneracy "should be applicable to a much
  broader class"); 2507.16966, lines 886, 1147, 1460 (equivalence in the continuum limit); 2510.18689, line 699
  (modulated symmetries from anomalies of higher-form symmetries).

### Second part, 2026-12-26

A further 285 results (two sets of queries) and the TeX of about 210 papers, those already in the register
of `claude/eloquent-newton-i1a11c` left out.

- **Candidate, stated without proof in the source:** arXiv:2409.10612, `Deformed_3+1d.tex`, line 500, for the
  3+1-dimensional ℤ_N gauge theory with a deformation that preserves the non-invertible Wegner duality:
  "All our results generalize to this model straightforwardly. In particular, there is a frustration-free
  point (λ = 1) […] where the deformed model […] has N³+1 exactly degenerate ground states (on a periodic
  cubic lattice)". The source proves N = 2 (lines 269–366) and does not write down the ℤ_N Hamiltonian.
  *Reading:* H = ∑_{ℓ⊥p} P_ℓ Q_p, with P_ℓ and Q_p the projections on X_ℓ ≠ 1 and on ∏_{ℓ∈p} Z_ℓ ≠ 1, on
  gauge-invariant states. *Combinatorial form:* two nonzero ℤ_N-valued closed 1-chains in the same homology
  class are connected by adding multiples of ∂p whenever a link ℓ ⊥ p carries a nonzero value.
  *Numerics* (`scripts/check_wegner_zn_ground_states.cpp`, all states of each class listed): true for N = 2 on 2×2×1, 2×2×2, 3×2×1,
  3×3×1, 4×2×1; N = 3 on 2×2×1, 3×2×1; N = 4, 5, 6 on 2×2×1. For N = 3 on 4×2×1 and 2×2×2 and N = 4 on 3×2×1 only
  the homology classes 0 and 1 were enumerated, and are connected. **False** if two of the three extents are 1 (2×1×1 and 3×1×1,
  N = 2, 3), so the lattice size needs a condition.
  **Since proved in Lean**, with the exact condition: see `wegner_zn_ground_states.md`.
- Precise but out of reach: arXiv:2610.00464, `conj:level-k-TQD`, the least level of the Clifford hierarchy
  for twisted quantum doubles: it quantifies over all states in a topological phase.
- Quantum error correction, not gauge theory: arXiv:2601.00064, lines 3478–3481.

## Eleventh search: exact dualities on finite lattices, 2026-12-26

About 180 titles from the arXiv listing and the TeX of about 45 papers, filtered against the register of
`claude/eloquent-newton-i1a11c`. Nothing below is in Lean.

- **Fermions and hard-core bosons in the quantum link model.** arXiv:2512.14833, `letterV3_noblue.tex`, lines 259–262:
  "the absence of the sign problem in the Gauss Law sector (d,−d) and its shift partner (−d+1,d−1) […] the partition
  functions in these sectors are identical if the fermions are replaced by (hardcore) bosons." The argument moves two
  fermions in local configurations; arXiv:2602.22332, line 36, says "It can be analytically proven". *Finding:* **true**
  for the Hamiltonian of the source, with a short proof on every finite bipartite graph. In this sector the states are the matchings of the graph,
  a hop creates or removes one dimer, and every fermion stays at its odd site or at the partner of that site. Ordering
  the fermion operators by these odd sites removes all signs. *Addition:* the plaquette term −J ∑ (U + U†), which the source also
  considers, turns two parallel dimers and exchanges two fermions. So the fermions at J have the spectrum of
  the bosons at −J, and the sector is not free of signs in this basis for J > 0. *Check:*
  `scripts/numerics/check_quantum_link_sectors.py`, 2×2 and 4×2 tori.
- **ℤ_N ladder and clock chain.** arXiv:2208.04182, `main.tex`, lines 376–380: in the sector n "for n odd we obtain that the
  lowest energy state is no longer unique. In fact it is doubly degenerate", for λ → ∞. The source treats N = 2, 3, 4. *Finding:* **false for
  odd N ≥ 5**: for N = 5, n = 3 it is unique, and for n = 4 it is double although n is even. The rule holds for even N, n ≠ N/2; for odd N it holds with
  n replaced by the representative in (−N/2, N/2). This follows from the energy 4 cos(πn/N) cos(π(2m+n)/N) per plaquette. *Check:*
  `scripts/numerics/check_zn_ladder_sectors.py`, all gauge-invariant states, N ≤ 7.
- **Count on the torus**, same source, lines 476–490: "only 2^{L²} physical states" on a periodic L × L lattice, and the
  states ∏ U_i^{s_i}|Ω_(n,m)⟩ for all clock configurations s as the states of a sector. *Finding:* **false**: the product of all plaquettes is 1, so N
  configurations give the same state; a sector has N^{L²−1} states and all sectors together N^{L²+1}. *Check:* same script.
- Minor: arXiv:2602.22332, line 36, "the ground state […] always lies in the sector" (d, −d). For V/t < −√3/2 on the 2×2 torus the
  sector with all matter sites filled or empty is lower. The text restricts the statement to V/t > 0; not contradicted there for
  2×2 (all sectors, V/t from 0.3 to 6) and 4×2 (V/t = 0.05 only).
- Consistent, dropped: arXiv:2510.20893, unitary equivalence of the fermionic and the bosonic toric code on the torus: the
  relations between the stabilizers agree, including the sign.
