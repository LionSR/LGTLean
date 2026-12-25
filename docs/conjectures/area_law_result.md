# A gap implies the area law for compact QED in 2+1 dimensions, without a cutoff

**Status, 2026-12-25. Proved in Lean**: `LGT.CompactQED.exists_fluxEntropy_le`
(`LGTLean/Examples/CompactQEDAreaLaw.lean`), with the axioms `propext`, `Classical.choice`, `Quot.sound` only. **The gap is a
hypothesis.** Where the gap is proved, at `g⁴ ≥ 21`, there is no hypothesis left
(`LGT.CompactQED.exists_fluxEntropy_le_of_le`, `LGTLean/Examples/CompactQEDClosedFluxAreaLaw.lean`). Every step below names its declaration.

**Beyond compact QED, proved in Lean as well** (`LGTLean/States/PlanarAreaLaw.lean`, `LGTLean/Examples/CompactGroupAreaLaw.lean`), with
the same axioms:

- *The general theorem*, `LGT.LocalCutoff.exists_configEntropy_le`: a gap implies `S(A) ≤ C |∂A|` for planar Hamiltonians with bounded
  local terms and an on-site energy that grows, with any set of states of a link. It mentions no gauge theory. See `area_law_general.md`.
- *Every compact matrix group*, `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_physical_gap`: the pure theory on the
  `L × L` lattice, from a gap on the gauge-invariant states. **The gap is a hypothesis.** `C` depends on the group, its representation, the bounds
  of the couplings and the gap only.
- *`SU(N)`, `N ≥ 2`, at strong coupling*, `LGT.YangMills.exists_configEntropy_le_specialUnitary`: for `20 N ≤ g⁴ C_F`,
  `C_F = (N² - 1)/(2 N)`, there is for every `L` a gauge-invariant ground state with the gap `(g²/2) C_F - (18/5) N/g² ≥ (8/25) g² C_F`; it is unique up
  to a phase and obeys the area law. There is no hypothesis on a
  gap and no cutoff. For `SU(2)` the condition is `g⁴ ≥ 160/3`. See `area_law_compact_group.md` and `compact_group_gap.md`.

The rest of this note is about compact QED.

## The theorem

*Setting.* The `L × L` square lattice with open boundary. Every vertex carries its right and its upper link; a link that leaves
the square has flux zero in the absence of charges. The states are the square-summable functions of the integer fluxes `l_e`
of all links, and

`H = (g²/2) ∑_e l_e² - (1/(2 g²)) ∑_p (U_p + U_p†)`,

with `U_p` the shift of the fluxes around the plaquette `p` by one. There is no matter and no bound on the fluxes.

**Theorem** (`LGT.CompactQED.exists_fluxEntropy_le`)**.** For every `g ≠ 0` and `Δ > 0` there is a constant `C(g, Δ)` with the following property.
Let `L` be any size, and `Ω` a normalized eigenvector of `H` without static charges, with eigenvalue `E₀`, such that every
finitely supported state without static charges that is orthogonal to `Ω` has energy at least `E₀ + Δ`. Then for every set `A` of
vertices

`S_Ω(A) ≤ C(g, Δ) |∂A|`,

where `S_Ω(A)` is the von Neumann entropy of `Ω` on the outgoing links of the vertices in `A`, and `|∂A|` the number of edges
of the lattice between `A` and its complement.

The hypothesis is `LGT.FluxTail.HopData.IsGappedGroundStateOn` for `LGT.StrongCoupling.fluxSector` at zero charge, the entropy is
`LGT.CompactQED.fluxEntropy`. Nothing is assumed about the states with static charges. `C` does not depend on `L`, `Ω` or `A`.

**Where the hypothesis is proved.** For `g⁴ ≥ 21`, that is `g ≥ 2.15`, the gap is at least `(5/4) g²`, for every `L`
(`LGT.CompactQED.exists_isGappedGroundStateOn_square_of_le`). So the area law has no hypothesis there. For
`g⁴ ≥ 640 e`, `g ≥ 6.46`, an area law is proved already, by an expansion, with an explicit constant, for the Rényi
entropy of order `1/2` and for every set of links (`LGT.StrongCoupling.cutNorm_groundVector_hamiltonianKS_le`,
`LGT.StrongCoupling.eventually_regionEntropy_hamiltonianKS_le`). The theorem adds the interval `21 ≤ g⁴ < 640 e`, and the
implication at every other coupling.

## What it does not say

- It does not say that there is a gap. Below `g⁴ = 21` a gap uniform in `L` is not proved in Lean; on paper it is for `g⁴ ≥ 19` (`compact_qed_gap.md`).
- If the gap closes as `L` grows, `C(g, Δ_L)` is not controlled. `C` is not explicit in the statement, and nothing is said about
  `g → 0`, `Δ → 0` or the continuum limit. **It is not a statement about the mass gap or about Wilson's area law for loops.**
- It is about the entropy of von Neumann. For Rényi orders below one a gap does not imply an area law for spins in two dimensions
  (Kuwahara, arXiv:2610.15199v2, abstract).
- The entropy is that of the tensor product of the link spaces. It contains the entropy of the distribution of the fluxes through the
  boundary, and is not the entropy of the algebra of gauge-invariant operators of a region.
- It covers sets of vertices with their outgoing links, not every set of links.
- It does not cover static charges, periodic boundaries, matter or three space dimensions, and gives no tensor network. For other gauge groups see the top.

## The chain of the proof

*Spins* means: the step is that of the proof for spins, OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, as formalized in TNLean. *Adapted*: the argument is that of the proof for spins, under weaker hypotheses.
*Here*: the step is not in that proof; this is not a claim that it is new in the literature (for step 4 see below).

| | Step | Declaration | Origin |
|---|---|---|---|
| 1 | A gap without charges becomes a gap on all states, after a penalty `λ ∑_v (1 - cos(2π ρ_v / K))`; charges that are multiples of `K` cost electric energy | `LGT.CompactQED.isGappedGroundState_penalized` | here |
| 2 | Sub-volume law `C r^(1 + e₀)`, `e₀ < 1`, with constants that depend neither on the number of states of a site nor on the on-site energies | `LGT.SubvolumeLaw.exists_regionEntropy_le_rpow`, `LGT.CompactQED.exists_entropy_restrictVector_le_rpow` | adapted |
| 3 | The entropy of one site is bounded through its on-site energy, in place of the logarithm of the dimension | `LGT.SiteEntropy.regionEntropy_singleton_le` | here |
| 4 | Near a point `c`, fluxes cut at `⌈log(n + d(e, c))⌉`: gap `Δ/2`, ground state within `n^(-s)` of `Ω`, for every `L` | `LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le` | here |
| 5 | The entropies and mutual informations of `Ω` within distance `n` of `c` are those of the state with the cutoff, up to `n^(-s)` | `LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le` | here |
| 6 | Positive local constraints with a gap, with tails that do not see the on-site energies; truncated near a region | `LGT.ProductTerms.exists_positiveConstraints_onsite`, `LGT.LocalCutoff.IsPlanarHamiltonian.exists_constraints_of_isGapped`, `LGT.LocalCutoff.exists_scan_vector` | adapted |
| 7 | Distant constraints can be omitted, although their number grows with the distance | `ManyBody.domainConstraintWord_omission_of_growth` | adapted |
| 8 | Amplification for sites of different dimensions, by padding to one dimension; then for planar Hamiltonians | `LGT.AreaLawInterface.amplificationAt`, `LGT.LocalCutoff.exists_amplification` | adapted |
| 9 | The transport of the scan with the terms near the region only, for sites of different dimensions | `TNLean.PEPS.AreaLaw.Scan.CollarScan.actualRounds_transport_sites` (in this repository) | adapted |
| 10 | The scan of a collar, for one unit vector and a finite family of local terms with a gap | `LGT.AreaLawInterface.scanStatement` | adapted |
| 11 | Two scan bounds imply the bootstrap to `r^(1 + 2·10⁻⁶)` and the collar bound | `LGT.AreaLawInterface.exists_safeBoxBound`, `LGT.AreaLawInterface.collarBound_of_sharpScanBound` | spins |
| 12 | The scan statement (10), with the data of 4–6, gives `RoughScanBound` and `SharpScanBound` for the restrictions of `Ω` to all large heights, with constants that depend on `g`, `Δ` only | `LGT.AreaLawInterface.exists_regionEntropy_target_le`, `LGT.AreaLawInterface.exists_regionMutualInformation_collar_le`, `LGT.CompactQED.exists_scan_vector`, `LGT.CompactQED.exists_roughScanBound`, `LGT.CompactQED.exists_sharpScanBound` | adapted |
| 13 | Collar bound and amplification imply the area law, by the decomposition of the plane into two families of regions | `LGT.AreaLawInterface.exists_regionEntropy_le` | spins |
| 14 | The entropy of `Ω`, a vector on infinitely many configurations, is the limit of the entropies with a cutoff; so the bound holds for `Ω` | `LGT.BoxEntropy.tendsto_regionEntropy_boxState`, `LGT.LocalCutoff.exists_configEntropy_le_of_initial` | here |

Steps 11 to 14 are joined in `LGT.LocalCutoff.exists_configEntropy_le_of_initial`. **Steps 4 to 8 and 12 to 14 are proved for a class of planar
Hamiltonians** (`LGT.LocalCutoff.IsPlanarHamiltonian`, `area_law_general.md`), and compact QED is an instance of the general theorem
`LGT.LocalCutoff.exists_configEntropy_le`; only step 1 is about compact QED.

**What was needed beyond the proof for spins.** The constant for spins depends on the number of states of a site and on the norm of
all terms, on-site terms included, so a cutoff in the theorem for spins gives a constant that grows with the cutoff. The five points
where the argument differs are:

1. the constraints and the sub-volume law see only the terms that cross a cut (2, 6);
2. the cutoff grows like the logarithm of the distance from the region, and does not know `L` (4, 5);
3. distant constraints, whose number is not bounded, are omitted (7);
4. the sites have different dimensions, and only those near the region enter the constants (8, 9, 10);
5. the entropy is defined for vectors on infinitely many configurations and is a limit of finite ones (14).

Points 2 and 5 replace a statement about one Hamiltonian by one about a different Hamiltonian at every scale. This is possible because
the later steps are statements about one unit vector.

## Relation to the literature

Searches of 2026-12-25 on the web and on arXiv; not exhaustive. "Read" means that the passage named was opened.

**Spins in two dimensions, from a gap alone.** OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026: a
unique ground state of a finite-range Hamiltonian on a finite induced part of the square lattice satisfies `S ≤ C |∂A|`, with `C` a
function of the local dimension, the range, the interaction strength and the gap. The manuscript was not opened for this note; the
statement is that of its formalization, `TNLean.PEPS.AreaLaw.uniformAreaLaw`, and agrees with the abstract as quoted at
thsis.org. A news page of October 2026 (postcutoff.com, read) reports a second formalization in Lean, by Axiom; the repository was not
opened. No refereed version was found. *Difference:* finite dimension of the sites, and a constant that depends on it.

**Infinite-dimensional sites or unbounded on-site energies.**

- **Closest in two dimensions:** Brandão and Cramer, arXiv:1409.5946v3, Proposition 1 (read). Any dimension, unbounded Hamiltonians, cubic
  regions, for a translation-invariant Hamiltonian with interactions of neighbours and a translation-invariant state: if the specific heat obeys `c(T) ≤ k (Δ/T)^γ e^(-Δ/T)` at all temperatures below a `T_c` that decreases with the size `l` of the
  region, then `S ≤ C₀ l^(d-1) log l`. For bounded couplings of neighbours the on-site terms do not enter through their norm. *Difference:* the
  hypothesis is on the specific heat and not on the gap, translation invariance is assumed, and there is a logarithm. The authors write that gapped models are
  *expected* to satisfy it. So an area law up to a logarithm for infinite-dimensional sites in two dimensions, under
  another hypothesis, is **not** new. Their part 2 gives `l^(d - 1 + 1/(γ + 1))` if the specific heat is at most `k (T/Δ)^γ`, so a sub-volume law
  for such sites under a hypothesis on the specific heat is known as well.
- Abrahamsen, Tong, Bao, Su and Wiebe, arXiv:2203.16012v2, main theorem (read): a gap implies an area law in **one** space dimension, for bosons and
  for `U(1)` and `SU(2)` gauge theories, with infinite-dimensional links.
- Kim and Kuwahara, arXiv:2411.02157v2 (read in part): a gap implies an area law for bosons in **one** dimension, with long-range interactions.
  **Their cutoff is of the kind of step 4**: the bound on the number of bosons at a site grows polylogarithmically with the distance from
  the cut, and the gap and the ground state are kept up to a controlled error, uniformly in the volume (main text and Supplementary
  Proposition 25). They say that this reduction applies in every dimension, that the area law in higher dimensions is
  open, and that they expect it given an adiabatic path to a model without interaction. So the idea of step 4 is **not** new. The version
  here is for the fluxes of a gauge theory, with a height that depends on a point and a scale `n`.
- Ali, arXiv:1904.03507v4, Theorem 4.18 (read): unbounded on-site operators, **one** dimension, under a further assumption on the approximation
  of the state.
- Lemm and Siebert, arXiv:2207.07760v3 (abstract read): bosons in any dimension, for the mutual information of **Gibbs states**.

No theorem was found that derives a strict area law in two dimensions from a gap for infinite-dimensional sites.

**Gauge theories in 2+1 dimensions in the Hamiltonian formulation.** No rigorous area law for the entropy was found, with or without a
cutoff, except in the strong-coupling regime of this library. Found were numerical work, for example arXiv:2401.15184v4 for `SU(2)` on plaquette
chains (abstract read), and the theorem in one space dimension above.

**The gap of compact QED in 2+1 dimensions.** *Not known to us as a theorem for the Hamiltonian `H` at every coupling.*

- Göpfert and Mack, Commun. Math. Phys. 82 (1982) 545, read in part in the preprint DESY 81-036. It treats the Euclidean theory in three dimensions with
  the *Villain* action. The string tension is positive at every coupling. A lower bound of the glueball mass is asserted for weak coupling only, with the
  details left to the reader, and the authors write that intermediate couplings are not under control. No Hamiltonian is treated.
- Later papers disagree on what is known. Nissim, arXiv:2510.22788v1, introduction (read), cites Göpfert and Mack for a mass gap of the three-dimensional `U(1)`
  theory at every `β`; the pages that we read do not support this. Tomar, arXiv:2611.38488v1, Section 1.2 (read), writes of the Wilson action, about the area law and
  such a mass gap, that "no proof for the Wilson action has been given", and proves the area law for Wilson loops at every coupling
  (Theorem 1.2), not a gap.
- On paper we have a gap for `g⁴ ≥ 19` in place of `21`, and a criterion for every coupling in terms of one two-point function; see
  `compact_qed_gap.md`, also for the estimates that are missing at weaker coupling.
- *Our remark, not from a source.* Such a result would not give the gap of `H` directly. `H` is the limit of actions with a Villain
  weight in time and a Wilson weight in space, with couplings that tend to infinity in time and to zero in space. One would need decay of
  correlations for these anisotropic actions, at a rate that is uniform per unit of continuous time, and uniform in `L` with the open boundary.
  A positive string tension alone is not a gap.

## Open questions, in order of interest

1. **A gap of `H` uniform in `L` at every `g ≠ 0`.** With it the area law would hold at every coupling. The missing
   estimates are listed in `compact_qed_gap.md`, section 3.
2. **A gap for nonabelian groups at weaker coupling.** The area law follows from it for every compact group; it is proved for `SU(N)` at
   `20 N ≤ g⁴ C_F` only (`compact_group_gap.md`).
3. **Interactions that change the on-site level by an unbounded amount**, as for bosons with hopping. The general theorem asks for a bounded change, and
   without it the logarithmic cutoff is not available (`area_law_2d.md`).
4. **The size of `C(g, Δ)`**: is it polynomial in `1/Δ`? The proof for spins, as formalized, is far from this.
5. **Rényi entropies.** The counterexamples below order one are spin models, not gauge theories. At `g⁴ ≥ 640 e` the
   order `1/2` satisfies an area law here. What happens for gapped gauge theories in between is open to us.
6. **The entropy of the gauge-invariant algebra**, and the share of the distribution of the boundary fluxes.
7. **Tensor networks**: approximation by PEPS with a bond dimension polynomial in `L`, without a cutoff.
8. **Matter, periodic boundaries, three space dimensions.** The geometry of the proof is planar, so the last needs new ideas.
