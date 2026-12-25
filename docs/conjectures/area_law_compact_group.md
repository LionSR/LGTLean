# A gap implies the area law, without a cutoff, for a compact gauge group in 2+1 dimensions

**Status, 2026-12-25: the target below is proved in Lean**, `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_physical_gap`
(`Examples/CompactGroupAreaLaw.lean`), for every compact matrix group. **The gap on the gauge-invariant states is a hypothesis.** At
strong coupling it is not needed: `LGT.YangMills.IsLinkBasis.exists_groundVector_configEntropy_le`, and for `SU(N)` with
`20 N ≤ g⁴ C_F` `LGT.YangMills.exists_configEntropy_le_specialUnitary`. The file was written before the proof, as a plan, and later
sections use the words of a plan. Nothing in it is proved in Lean unless a declaration is named. The arguments marked
*paper argument* are ours, short and unrefereed. No literature search on the statement itself was made, so nothing is said
about novelty.

## The statement

`G` is a compact group with a faithful continuous unitary matrix representation `D` of dimension `N`, and

`H = (g²/2) ∑_e E_e² + ∑_p (β Tr U_p + β̄ Tr U_p†)`, `g ≠ 0`,

the pure theory on the `L × L` square lattice with open boundary, on `L²(G^links)`, no truncation. `Ω` is the ground state among
the gauge-invariant states.

**Hypothesis: a gap `Δ > 0` above `Ω` among the gauge-invariant states, the same for all `L`.** Nothing is assumed about states
with static charges.

**Target.** The entropy of `Ω` on the outgoing links of a set `A` of vertices is at most `C |∂A|`, with `C` a function of `G`, `D`,
`g`, `β` and `Δ` only. The entropy is that of the tensor product of the link spaces, with the links assigned to vertices. For a
nonabelian group it contains the entropy of the representation labels on the cut and the logarithms of their dimensions. It is
not the entropy of the algebra of gauge-invariant operators in `A`.

The first case is `G = SU(2)`. A gap at all couplings is not known, and this plan does not address it. At strong coupling the
library has a gap with constants uniform in the lattice (`LGT.YangMills.hasMassGap_of_hasLinkGap`), so that the hypothesis is not
empty. On the square lattice this is `LGT.YangMills.IsLinkBasis.exists_groundVector_square`.

### The two statements in the terms of the library

**Both are proved**, in `Examples/CompactGroupAreaLaw.lean`.

*Notation.* `hb : IsLinkBasis μ hD hU T b ev o c` is an orthonormal eigenbasis `b` of the electric energy of a link, with eigenvalues
`ev`. A state `Ω : ConfigL2 (Link L) κ` is given by its coefficients in the product basis. `Ω` is a *gapped physical ground state* with the
energy `E₀` and the gap `Δ` if

- `‖Ω‖ = 1`, and `Θ_v(h) Ω = Ω` for all vertices `v` and `h ∈ G` (`vertexGaugeL2`);
- `H Ω = E₀ Ω`, with `H = ∑_e a_e ev(k_e) + ∑_p hb.magneticOperator (β p)`;
- `E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩` for all algebraic gauge-invariant states `y` (`GaugeSystem.physical`).

These are the hypotheses of `IsLinkBasis.exists_configEntropy_le_of_physical_gap`. `sitesOver linkPos A` is the set of the links that leave from the vertices in
`A`, and `|∂A| = (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card`.

1. **Every compact matrix group, given the gap** (`IsLinkBasis.exists_configEntropy_le_of_physical_gap`). For `0 < a₀ ≤ a₁`, `B ≥ 0` and `Δ > 0` there is `C ≥ 0` such that for every `L`, all
   `a₀ ≤ a_e ≤ a₁` and `|β_p| ≤ B`, every gapped physical ground state `Ω` with the gap `Δ` and every set `A` of vertices

   `configEntropy Ω (sitesOver linkPos A) ≤ C |∂A|`.

   `C` depends on `G`, `D`, the electric energy `E²`, `a₀`, `a₁`, `B` and `Δ` only.
2. **`SU(N)`, `N ≥ 2`, at strong coupling, without a hypothesis on the gap** (`exists_configEntropy_le_specialUnitary`). Let
   `a_e = g²/2`, `β_p = -1/(2 g²)` and `20 N ≤ g⁴ C_F`, `C_F = (N² - 1)/(2 N)`. There is `C ≥ 0`, independent of `L` and `A`, such that
   for every `L` there is a gapped physical ground state `Ω` with the gap `(g²/2) C_F - (18/5) N/g² ≥ (8/25) g² C_F`; its energy `E₀` is the lowest energy on all
   states, with or without static charges; every normalized eigenvector `Ω'` of `H` with the energy `E₀` is `z Ω` with `|z| = 1`; and
   `configEntropy Ω' (sitesOver linkPos A) ≤ C |∂A|` for every such vector `Ω'` and every `A`. The same holds for every compact matrix group with a
   gap `c > 0` of `E²` above the constant functions, if `160 e N B < a₀ c` (`IsLinkBasis.exists_groundVector_configEntropy_le`), and if `20 N B ≤ a₀ c` for a
   representation of dimension `N ≥ 2` with scalar commutant (`IsLinkBasis.exists_groundVector_configEntropy_le_of_scalar_commutant`).

*Uniqueness in 2.* At strong coupling the gap inequality holds for **all** algebraic states `y`, not only for the gauge-invariant ones
(`LGT.YangMills.IsLinkBasis.exists_groundVector_square`). So `Ω` is a gapped ground state of `H` on all states, and every square-summable
eigenvector with the energy `E₀` is a multiple of `Ω` (`LGT.FluxTail.IsGappedGroundState.eq_smul`); gauge invariance need not be assumed.

**The entropy does not depend on the eigenbasis (proved).** `configEntropy Ω A` is defined through the coefficients in a product basis. If
`Ω` and `Ω'` are the coefficients of one state for two link bases, then `configEntropy Ω' A = configEntropy Ω A` for every set `A` of links:
`LGT.YangMills.IsLinkBasis.configEntropy_eq` (`Models/YangMills/EntropyBasis.lean`), from the general `LGT.BoxEntropy.configEntropy_le_of_change`
(`Reduction/BoxEntropyBasis.lean`). So it is the entropy in the tensor product of the spaces `L²(G)` of the links. It does
depend on the tensor product structure: it is not the entropy of the algebra of gauge-invariant operators in `A`.

## What does not know the gauge group

- (Amp\*), `LGT.AreaLawInterface.exists_amplificationAt`: proved.
- (Scan\*), `LGT.AreaLawInterface.scanStatement`: proved, and so are its two uses (`States/ScanBounds.lean`). See `area_law_scan.md`. With
  them the area law for compact QED is proved (`area_law_result.md`); the general theorem behind it is
  proved as well (`area_law_general.md`).
- The reduction to these bounds, `LGT.AreaLawInterface.exists_regionEntropy_le_of_scan`, and `States/ScanEntropies.lean`.
- `Net/ProductTerms`: sub-volume law, entropy of a site, positive constraints with large on-site terms. They ask for on-site
  terms that are diagonal, and for other terms of bounded norm that are sums of few products. They do not ask for
  permutations.
- `Net/EntanglementEntropy`, `Net/SchmidtEntropy`: the entropy of a vector on two arbitrary index sets.
- `LGT.FluxTail.IsGappedGroundState`, `exists_isGapped_boxMatrix_of_crossing` (`Reduction/GroundStateBox.lean`): a diagonal term
  plus **any** bounded self-adjoint operator.
- **The frame for the cutoffs**, `LGT.LocalCutoff.IsLocalInteraction` (`Reduction/{LocalCutoff,LocalTail}.lean`): see the next
  section.

So the work was the part from the Hamiltonian to the constraints, the initial bound, and the passage from finite cutoffs to `Ω`.

## The cutoffs: one frame for abelian and nonabelian groups

Step 3 of the order below is proved in Lean, with the gap on all states as a hypothesis. Nothing in it fails for a nonabelian group.

The states are `ℓ²(𝔼 → κ)`, with a height `f : κ → ℕ`, and `H = Σ_e u_e(k_e) + Σ_p T_p`. The `u_e` grow without bound with the
height. `T_p` is an **arbitrary** self-adjoint operator in the local algebra of the links in `S_p`, with `‖T_p‖ ≤ τ`; at most `n` terms
act on a link, and a term raises the height of a link by at most one (`LGT.LocalCutoff.IsLocalInteraction`). That the plaquettes
of compact QED are permutations of the configurations is used in two places only, and in both a term may be replaced by any
operator that commutes with the operators on the other links.

| Statement | Declaration |
|---|---|
| **Tail.** If `H Ω = E₀ Ω` for a lower bound `E₀` of `H` on all states, then `‖1_{f(k_e) > M} Ω‖ ≤ e^{-A M}` for `M ≥ M₀`. `M₀` depends on `A`, `τ`, `n` and the growth of the `u_e` only | `LGT.LocalCutoff.exists_norm_cut_height_le` |
| **Gap of the cut Hamiltonian**, one height `M_e` for every link. The error is the sum `w` of the tails: gap `Δ/2`, distance `2 w + 4 n τ w / Δ` | `LGT.LocalCutoff.exists_isGapped_boxMatrix_of_tails` |
| **Cutoff `⌈log (n + d(e, c))⌉`** on the square lattice, for every `L`: gap `Δ/2`, distance `n^(-s)` | `LGT.PlanarLinks.exists_isGapped_boxMatrix_logHeight` |
| Compact QED, with the entropies near `c` | `LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le` |
| The plaquettes of a compact group as an instance: `τ = 2 N abs β`, height `⌈√(E²/C)⌉` | `LGT.YangMills.IsLinkBasis.isLocalInteraction_magneticOperator` |
| Tail and cutoff `⌈log (n + d(e, c))⌉` for a compact group | `LGT.YangMills.IsLinkBasis.exists_norm_cut_casimirHeight_le`, `…exists_isGapped_boxMatrix_logHeight` |

**What step 2 has to deliver for this.** (a) The least energy `E₀` on the gauge-invariant states is a lower bound on all states, and `Ω` is
an eigenvector. (b) A bounded self-adjoint `R` that commutes with the cutoffs of the height, such that `Ω` is a ground state of `H + R`
with the gap `Δ` on **all** states of `ℓ²(𝔼 → κ)`. If the penalty terms are counted among the `T_p`, (b) alone is enough, since the energy
of a gapped ground state is a lower bound (`LGT.PlanarLinks.exists_isGapped_boxMatrix_logHeight_of_gap`); they then have to be local and
to raise the heights by at most one. The gap on a subspace does not enter the frame. For compact QED the penalty is a
diagonal term, and the statement allows for this: the diagonal term in the gap need not be `Σ_e u_e`.

**The hypotheses of the general theory** (`LGT.LocalCutoff.IsPlanarHamiltonian`, `area_law_general.md`) are proved for the pure theory of
every compact matrix group on the square lattice, with bounds that do not depend on `L`:
`LGT.YangMills.exists_isPlanarHamiltonian` (`Examples/CompactGroupPlanar.lean`). The sites of the general theory are the single links, so
that no grouping of links into vertices is needed. The terms are the plaquettes and one operator `R_x` for every vertex. What the penalty
`R_x` has to satisfy is stated in `LGT.YangMills.IsVertexTerm`: it acts on the links at `x`, is self-adjoint and bounded, and does not
raise the electric energy of a link. Each term is a sum of a bounded number of products (`LGT.YangMills.hasSiteProducts_gaugeTerm`). **The penalty and the gap in this form** (`Examples/CompactGroupGap.lean`): a gap `Δ` on the gauge-invariant states is a gap on all
states for the family of the plaquettes and the penalties `R_x` (`LGT.YangMills.IsLinkBasis.exists_isGappedGroundState_gaugeTerm`). `R_x` satisfies
`IsVertexTerm` and is a sum of at most `3 abs s` products, because a gauge transformation at a vertex is one product over the links there
(`LGT.YangMills.IsLinkBasis.hasSiteProducts_vertexGaugeL2`). With the general theorem `LGT.LocalCutoff.exists_configEntropy_le`
this gives the area law. The gap on the gauge-invariant states is a hypothesis, proved at strong coupling only.

**Groups with several components are covered.** The instance uses `LGT.YangMills.IsLinkBasis … c`, where `c` is a lower bound of `E²` on
the states other than the constant function. The statements hold for every `c`, and for `c = 0` such a basis exists for every compact
matrix group (`LGT.YangMills.exists_isLinkBasis_zero`). The frame asks for one state of bounded energy only.

## What the library has already for every compact group

This changes the expected difficulty of two steps.

| Object | Where |
|---|---|
| An orthonormal basis `b` of the link functions with `E² b_k = ev_k b_k` | `LGT.YangMills.IsRepresentationBasis`, `exists_isRepresentationBasis` |
| Finitely many `k` with `ev_k ≤ r` | `LGT.RepFunctions.exists_finiteDimensional_casimir_le` |
| **The tail of the electric energy of one link, for eigenvectors, with constants independent of the volume**, faster than every exponential in `√(E²)` | `LGT.YangMills.infDist_link_le` (`Models/YangMills/FluxTail.lean`); for `SU(2)` in the spin basis also `LGT.SU2Lattice.Untruncated.tsum_spin_tail_le` |
| **The least energy on all states is that on the gauge-invariant states** | `LGT.YangMills.minMaxValue_physical_zero_eq_leastEnergy` |
| The Hamiltonian compressed to `ev_k ≤ r` as a matrix on configurations; the norm of a plaquette term is at most `2 N abs β` for every cutoff | `LGT.YangMills.cutoffHamiltonian`, `norm_cutoffInteraction_le` |
| The gauge transformations on the compressed links: a product over the links, commuting with the loops and with `E²` | `LGT.YangMills.cutoffGauge`, `commute_cutoffGauge_cutoffLoop`, `ev_eq_of_cutoffGauge_ne_zero` |
| Isotypic projections of a unitary representation of a compact group | `Realization/CompactIsotypic.lean` |

The values `j (j + 1)` for `SU(2)` are in `Realization/SU2ElectricValues.lean`.

## File by file: what uses `U(1)`

**Superseded:** from `CompactQEDSubvolumeLaw` on, the files of this table were replaced by the general ones of `area_law_general.md`
(`LGT.LocalCutoff.exists_configEntropy_le`), which have no gauge group. For a compact group its hypotheses remain to be supplied.

| File | What uses `U(1)` | Version for a compact group | New work |
|---|---|---|---|
| `Reduction/FluxTail`, `HopData` | the terms are weighted **permutations** of the configurations `E → ℤ` | `ℓ²(E → κ)`, diagonal term `(g²/2) ∑ ev(k_e)`, plaquettes a bounded operator | a small interface: a plaquette term commutes with the cutoffs of the links outside the plaquette |
| `Reduction/GroundStateSector`, `IsGappedGroundStateOn` | the sector without charges is a **set of configurations** | the gauge-invariant states are a closed subspace, not spanned by configurations | the definition of the gap on a subspace, and the passage to the whole space |
| `CompactQEDChargePenalty` | shift of a flux by one unit; the charge is an integer; phases `e^{2πi ρ/K}` | step 2 below | **yes, the main new argument** |
| `CompactQEDCutoff` | flux tail; one height | `LGT.LocalCutoff.exists_norm_cut_height_le`, directly on `ℓ²(E → κ)`, and `exists_isGapped_boxMatrix_of_tails` | none; **done** |
| `CompactQEDLocalCutoff` | heights `⌈log (n + d(e, c))⌉` for the flux | the same heights for `√(E²/C)`, `C` a bound of `E²` on the entries of `D` | none; **done** |
| `States/PEPS/SubvolumeGauge`, `CompactQEDSubvolumeLaw` | a plaquette is two products of partial permutations; `∑_l e^{-β g² l²/2} < ∞` | a plaquette is at most `2 N⁴` products of compressed matrix entries of norm at most one; `∑_k e^{-β ev_k} < ∞` | the decomposition into products; the convergence of the sum, step 1 |
| `CompactQEDConstraints` | `2 M + 1` states of a link; the relation of the plaquette shift | the number of `k` with `ev_k ≤ C M²` | the interaction on vertices; a bound of the number of states, step 1 |
| `CompactQEDCutoffEntropy` | `log (2 M + 3)` | `log` of the number of states up to a height | a version for arbitrary finite sets `K_M ⊆ κ`, increasing in `M`, with `log` of their size at most `C (1 + M)` |
| `CompactQEDEntropy`, `CompactQEDAreaLawReduction`, `CompactQEDAmplification` | the index set `ℤ` in the names only, apart from the items above | the index set `κ` | restatement |

## The two new arguments

### Step 1. How many states a link has below an energy

Needed: `#{k | ev_k ≤ r} ≤ K (1 + r)^a` for some `K`, `a`. It gives `∑_k e^{-β ev_k} < ∞` and at most `C log (1 + M)` for the logarithm
of the number of states with `√(E²)` at most of order `M`.

- `SU(2)`: `(J + 1)²` states with the value `J (J + 2) / 4`. **Proved** for every eigenbasis of `E²`, with
  `∑_k e^{-β ev_k} ≤ ∑_J (J + 1)² e^{-β J (J + 2) / 4}` for `β > 0`: `LGT.SU2Irreps.exists_spin_of_eigenbasis`,
  `LGT.SU2Irreps.sum_exp_neg_le`.
- General `G`: **proved** for every compact group with a continuous unitary representation `D` by `N × N` matrices, also with several
  components: `#{k | ev_k ≤ r} ≤ K (max r 1)^(2 N²)` for every orthonormal eigenbasis (`LGT.RepFunctions.exists_card_casimir_le`), and
  `∑_k e^{-β ev_k} ≤ Z` for every `β > 0` (`LGT.RepFunctions.exists_sum_exp_casimir_le`, `Realization/CasimirCounting.lean`). The exponent
  is not optimal. An element `h` near the identity moves `f` by at most `C ‖D(h) - 1‖ ⟨f, E² f⟩^{1/2}`
  (`LGT.RepFunctions.exists_haarInner_le_mul`); the ball `‖D(h) - 1‖ ≤ ρ` has the Haar measure at least `c ρ^(2 N²)`, by a grid in the matrix
  entries (`LGT.RepFunctions.exists_le_measureReal_ball`); Bessel's inequality then bounds the number of the eigenfunctions.

### Step 2. The states with static charges

This was expected to be the step most likely to fail. *Paper argument that it holds, with constants independent of `L`:*

**Few products.** For `h ∈ G` let `Θ_v(h)` be the gauge transformation by `h` at the vertex `v`. It is **one** product of unitary
operators on the links at `v`, it commutes with `H` and with every cutoff of `E²`. For `h_1, …, h_r ∈ G` the term

`λ ∑_v ∑_{i ≤ r} (1 - Re Θ_v(h_i))`

is nonnegative, vanishes on the gauge-invariant states, and has at most `2 r + 1` products at each vertex. For `U(1)`, `r = 1` and
`h_1 = e^{2πi/K}` it is the penalty of `CompactQEDChargePenalty`. The projection onto the invariant states of `v` is not used:
the number of its products grows with the cutoff.

**The choice of the `h_i`. Proved in Lean for every compact group**, `LGT.YangMills.exists_finset_vertexGauge`
(`Models/YangMills/VertexGauge.lean`): for every `Q` there is a finite set `s ⊆ G`, the same for all lattices, with
`‖y‖² ≤ 32 ∑_{h ∈ s} (‖y‖² - Re ⟨y, Θ_v(h) y⟩)` for all `y` that are orthogonal to the states invariant at `v` and have
`∑_c 𝒢_v(T_c)² y = q y`, `q ≤ Q`. The proof uses no irreducible representations: the size of the charge bounds the motion of `y`
under the elements near the identity, uniformly over all representations, and finitely many translates of such a
neighbourhood cover `G` (`Realization/FiniteDisplacement.lean`). The number of elements is finite and not computed.

*How many elements for `SU(2)`; not in Lean.* Two elements `h_1`, `h_2` of infinite order that do not commute generate a dense
subgroup: the closure of the powers of each is a circle, the two circles differ, and a proper closed infinite subgroup of
`SU(2)` lies in the normalizer of one circle, its identity component. So they have no common fixed vector in any spin `j > 0`,
and two elements suffice for every finite set of spins. An example is the diagonal matrix with the entries `(3 ± 4 i)/5` and the
rotation matrix with the rows `(3, 4)/5`, `(-4, 3)/5`. The constant is then a minimum over the finite set and has to be computed.

*An alternative without the bound for large charges; not in Lean.* For elements of `SU(2)` with algebraic entries that generate a
free subgroup, the average over the elements and their inverses has a spectral gap on `L²(SU(2))` (J. Bourgain and A. Gamburd,
Invent. Math. 171 (2008), 83–121; the statement is taken from a search summary of their announcement, C. R. Acad. Sci.
Paris 2006, doi:10.1016/j.crma.2006.02.032; neither text was opened). This would bound the penalty from below on all charges at once. Its proof is far
from Mathlib, and it is not needed here.

**Large charges cost electric energy. Proved in Lean for every compact group**, `LGT.YangMills.charge_cost`
(`Models/YangMills/ChargeCost.lean`). It replaces the shift of a flux. Let `E₀` be the least energy on all states,
`H = ∑_e a_e E_e² + …` with `a_e > 0` and arbitrary plaquette coefficients, `𝒢_v(T_c)` the colour charge at `v`, and `y` a state with
`∑_c 𝒢_v(T_c)² y = q y`. Let `d_v` be the number of link ends at `v` and `w_v` the sum of `1/a_e` over them. Then

`(2 √(K q) / (1 + 2 N K) - K d_v) ‖y‖² ≤ w_v (⟨y, H y⟩ - E₀ ‖y‖²)` for every `K > 0` with `∑_c T_c² ≤ K`.

For `SU(2)` and spin `j > 0` at `v`, `q = j (j + 1)`, the bound is `(j + 1 - 3 d_v / 4) ‖y‖² ≤ w_v (⟨y, H y⟩ - E₀ ‖y‖²)`
(`LGT.YangMills.spin_charge_cost`; with the least energy of the gauge-invariant states, `spin_charge_cost_physical`).

The idea: the matrix entries `U_{ab}` of the variable of a link at `v` commute with all plaquette terms, and `∑_b U_{ab}† U_{ab} = 1`.
The states `∑_a U_{ab} Y_a` have energy at least `E₀` for every family `Y_a`. Summed over `b` and over the link ends at `v` this is an
inequality for the form of `S = ∑_c T_cᵀ ⊗ 𝒢_v(T_c)` on the family; `U†` gives the same for `-∑_c T_c ⊗ 𝒢_v(T_c)`. The families are
the columns of `S + √(K q)`, applied to `y`. The sum over the columns is a trace of a polynomial in `S`, which is known from
`tr S² = q/2`. Neither highest weights nor the classification of the representations are used, and `y` can be any vector of its
isotypic component. For `SU(2)` one uses `S² = q/4 + S/2`.

So only the charges with `q` below a bound that depends on `g`, `Δ` and `D` are left to the penalty, a finite set `𝒥`.

**Conclusion. Proved in Lean for every compact group**, `LGT.YangMills.exists_finset_penalized_gap`
(`Models/YangMills/ChargePenalty.lean`), for min–max values on the algebraic states. Hypothesis: the second min–max value of `H`
on the gauge-invariant states is at least `E₀ + Δ`, with `E₀` the first one. Then for `λ ≥ 32 Δ` the first min–max value of the
Hamiltonian with the penalty on **all** states is `E₀`, and the second one is at least `E₀ + Δ`. The set `s` depends on `G`, `D`, `Δ`
and bounds for the number of link ends at a vertex and for the sum of `1/a_e` over them. The same holds for a ground vector
on `ℓ²(links → κ)` (`LGT.YangMills.IsLinkBasis.exists_finset_isGappedGroundState`, `Models/YangMills/PenaltyOperator.lean`): if `Ω` is a
normalized gauge-invariant vector with `H Ω = E₀ Ω` and `E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩` for the gauge-invariant algebraic
states, then `E₀` is a lower bound on all states and `Ω` is a ground state of `H + R` with the gap `Δ` on all states. The penalty `R`
is bounded, self-adjoint and commutes with every cutoff of the electric energies. With step 3 this gives the cut-off Hamiltonian on
the square lattice from the gap on the gauge-invariant states alone,
`LGT.YangMills.IsLinkBasis.exists_isGapped_boxMatrix_of_physical_gap` (`States/PEPS/CompactGroupCutoffGap.lean`). `Θ_v(h)` belongs to the
algebra of the links at `v` and is one product of contractions over them, so that the penalty at a vertex is a sum of at most `3 |s|`
products (`LGT.YangMills.IsLinkBasis.hasSiteProducts_vertexPenalty`, `Models/YangMills/VertexGaugeProducts.lean`).

**The hypothesis holds at strong coupling. Proved in Lean** (`Examples/CompactGroupStrongCouplingGap.lean`): for a compact group with a
gap `c > 0` of `E²` above the constants, `a_e ≥ a₀`, `|β_p| ≤ B` and `160 e N B < a₀ c`, the theory on the `L × L` square lattice has a
gauge-invariant ground vector with a gap of at least `(4/5) a₀ c` on all states, for every `L`
(`LGT.YangMills.IsLinkBasis.exists_groundVector_square`, `…exists_isGappedGroundState_square`). If the commutant of the
representation is the scalars and `N ≥ 2`, then `20 N B ≤ a₀ c` is enough, with the gap `a₀ c - (36/5) N B`
(`…exists_groundVector_square_of_scalar_commutant`, proof in `compact_group_gap.md`). For `SU(N)` with the Kogut–Susskind
couplings this is `20 N ≤ g⁴ C_F` (`LGT.YangMills.exists_isGappedGroundState_specialUnitary`). It is sufficient and not
sharp; for smaller `g` the gap stays a hypothesis.

## Order of the steps

`SU(2)` first in steps 1 and 2; steps 3 to 7 can be written for `G` at once, with the conclusions of steps 1 and 2 as hypotheses.

1. **The number of states** below an energy. `SU(2)`, then general `G`.
2. **The charges**: (i) the finite set of `h_i`, a statement on finite-dimensional representations; (ii) the cost of a large charge;
   (iii) the ground state with the penalty on all states, for a gap on a subspace. All three are proved.
3. **The cutoffs (proved, see above)**: one height for all links, then the heights `⌈log (n + d(e, c))⌉`. For a plaquette term `T_p`, which commutes with
   the cutoffs outside `p`, `‖1_B T_p 1_{Bᶜ} Ω‖ ≤ ‖T_p‖ ∑_{e ∈ p} ‖1_{|e| > M_e} Ω‖`. The penalty commutes with all cutoffs.
4. **The initial bound**: the plaquette as `2 N⁴` products (**proved**: `LGT.YangMills.IsLinkBasis.hasSiteProducts_magneticOperator`, and
   `…hasProductDecomposition_magneticOperator` for every cutoff and across every cut), the penalty as `3 abs s`. **Proved**
   for planar Hamiltonians, `LGT.LocalCutoff.exists_configEntropy_le_rpow`.
5. **The entropies**, 6. **the constraints** and 7. **the assembly** are done in the general frame `ℓ²(𝔼 → κ)` with heights, see the table
   in `area_law_general.md`. No step was repeated for the group.

## Where it can fail

| Step | Judgement |
|---|---|
| Penalty with few products | not an obstacle: proved, `LGT.YangMills.exists_finset_penalized_gap` |
| Tail of the electric energy | not an obstacle: proved for every compact group, `infDist_link_le`, uniformly in the volume |
| Charges do not lower the energy | not an obstacle: proved, `minMaxValue_physical_zero_eq_leastEnergy`. Pure theory only |
| Cost of a large charge, general `G` | not an obstacle: proved, `LGT.YangMills.charge_cost` |
| Number of states, general `G` | not an obstacle: proved, `LGT.RepFunctions.exists_card_casimir_le` |
| Amount of work | largest in the passage from `HopData` to a plaquette operator, steps 3, 5 and 6 |

**Limits of the statement.** The pure theory only: with matter `minMaxValue_physical_zero_eq_leastEnergy` is not available, since
charges at the vertices can lower the energy. The plan for matter is in `area_law_matter.md`. For a group with several components `E²` vanishes on more than the constants; steps 1
and 2 (i) do not need a gap of `E²`, but the vacuum of a link is not unique, and the on-site energy needs only one state of energy
zero. For a finite group `E²` as defined here is zero, and the link spaces are finite: the theorem of TNLean for a common finite dimension
is the relevant one.
